module

public import LeanQbe.T.Arm64.IselVec
public import LeanQbe.T.Arm64.IselLemmas1
public import LeanQbe.T.Arm64.IselCorePure
public import LeanQbe.T.Arm64.FrameLemmas
public import Kraken.AArch64.Neon

/-!
# AArch64 NEON Vector Target Verification — Part 1

* AAPCS64 NEON bank disjointness (`v8..v15` strictly disjoint from allocatable/scratch/arg/ret)
  and vector slot-width classification.
* Generic `maskOutsideHost` & `DirPreserves` lifting engine powering:
  1. `armNeonFallsTo_of_wp`: lifts `Program.wp` of real instruction streams to
     `armNeonMach.FallsTo`.
  2. `eventually_step1_of_armNeon_maskOutsideHost`: projects `armNeonMach` execution on any
     `abiClean` infix in an arbitrary `Host` directly to real Kraken `Eventually (step1 Host.exe)`
     while threading any per-directive invariant (`vregs` constancy or `v8..v15` + `x18`).
* Single-instruction NEON memory/move helpers, `array64`/`unpackSlotWords` bridges, and
  `VecTarget` non-op specifications (`armVmov_spec`, `armVmovi_spec`, `armVslotSt_spec`,
  `armVslotLd_spec`, `armVload_spec`, `armVstore_spec`) plus `NoLab` theorems.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Arm64

open Std Std.ExtHashMap
open LeanQbe.T

/-! ## 1. Bank Invariants & Slot-Width Classification -/

theorem armVec_disj : ∀ r ∈ armVecScratch,
    r ∉ armVecAllocatable ∧ r ∉ armVecArgRegs ∧ r ∉ armVecRetRegs := by
  intro r hr
  simp only [armVecScratch, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;>
    simp [armVecAllocatable, armVecArgRegs, armVecRetRegs]

theorem armVec_calleeSaved_disj : ∀ v ∈ armVecCalleeSaved,
    v ∉ armVecAllocatable ∧ v ∉ armVecScratch ∧ v ∉ armVecArgRegs ∧ v ∉ armVecRetRegs := by
  intro v hv
  simp only [armVecCalleeSaved, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [armVecAllocatable, armVecScratch, armVecArgRegs, armVecRetRegs]

theorem armVecArgRegs_nodup : armVecArgRegs.Nodup := by decide
theorem armVecRetRegs_nodup : armVecRetRegs.Nodup := by decide

theorem armAbiVec_slot : ∀ t, armIsAbiVec t = true → (armVecSlotWidth t).isSome = true := by
  intro t ht
  cases t with
  | pair a b =>
    dsimp only [armIsAbiVec, armIs128Vec] at ht
    simp only [Bool.and_eq_true, beq_iff_eq] at ht
    dsimp only [armVecSlotWidth]
    simp [ht.1, ht.2]
  | bool | bits _ | float _ =>
    dsimp only [armIsAbiVec, armIs128Vec] at ht; cases ht

theorem ne_of_not_mem_armVecScratch {r : VReg} (hr : r ∉ armVecScratch) :
    r ≠ .V30 ∧ r ≠ .V31 := by
  simp only [armVecScratch, List.mem_cons, List.not_mem_nil, or_false, not_or] at hr
  exact hr

theorem armVRegOfIdx?_armVRegIdx (v : VReg) : armVRegOfIdx? (armVRegIdx v) = some v := by
  cases v <;> rfl

theorem armVRegIdx_lt32 (v : VReg) : armVRegIdx v < 32 := by
  cases v <;> decide

private theorem armIsI32Vec_bits {n : Nat} : armIsI32Vec (.bits n) = (n == 32) := by
  by_cases hn : n = 32
  · subst hn; decide
  · rw [beq_false_of_ne hn]
    delta armIsI32Vec armIsI32Vec.match_1 armIsI32Vec._sparseCasesOn_1 armIsI32Vec._f
    dsimp only
    rw [dite_eq_right (fun h => absurd h hn)]

private theorem armIsI64Vec_bits {n : Nat} : armIsI64Vec (.bits n) = (n == 64) := by
  by_cases hn : n = 64
  · subst hn; decide
  · rw [beq_false_of_ne hn]
    delta armIsI64Vec armIsI64Vec.match_1 armIsI32Vec._sparseCasesOn_1 armIsI64Vec._f
    dsimp only
    rw [dite_eq_right (fun h => absurd h hn)]

private theorem vecPred_size_bytes (P : Ty → Bool)
    (hleaf : ∀ t, P t = true → (∀ a b, t ≠ .pair a b) → 8 * t.bytes = t.size)
    (hpair : ∀ a b, P (.pair a b) = true → a = b ∧ P a = true) :
    ∀ t, P t = true → 8 * t.bytes = t.size
  | .pair a b, h => by
    obtain ⟨rfl, ha⟩ := hpair a b h
    have := vecPred_size_bytes P hleaf hpair a ha
    simp only [Ty.size, Ty.bytes] at this ⊢; omega
  | .bool, h | .bits _, h | .float _, h => hleaf _ h (by simp)

theorem armIsI32Vec_size_bytes {t : Ty} (h : armIsI32Vec t = true) : 8 * t.bytes = t.size :=
  vecPred_size_bytes armIsI32Vec (fun u hu hnp => by
    cases u with
    | bool | float _ => dsimp only [armIsI32Vec] at hu; cases hu
    | pair a b => exact absurd rfl (hnp a b)
    | bits n =>
      by_cases hn : n = 32
      · subst hn; rfl
      · rw [armIsI32Vec_bits] at hu; simp [hn] at hu)
    (fun a b hab => by
      dsimp only [armIsI32Vec] at hab
      simp only [Bool.and_eq_true, beq_iff_eq] at hab
      exact hab)
    t h

theorem armIsI64Vec_size_bytes {t : Ty} (h : armIsI64Vec t = true) : 8 * t.bytes = t.size :=
  vecPred_size_bytes armIsI64Vec (fun u hu hnp => by
    cases u with
    | bool | float _ => dsimp only [armIsI64Vec] at hu; cases hu
    | pair a b => exact absurd rfl (hnp a b)
    | bits n =>
      by_cases hn : n = 64
      · subst hn; rfl
      · rw [armIsI64Vec_bits] at hu; simp [hn] at hu)
    (fun a b hab => by
      dsimp only [armIsI64Vec] at hab
      simp only [Bool.and_eq_true, beq_iff_eq] at hab
      exact hab)
    t h

theorem armIsVecBits_size_bytes {t : Ty} (h : armIsVecBits t = true) : 8 * t.bytes = t.size := by
  rcases Bool.or_eq_true_iff.mp h with h1 | h2
  · exact armIsI32Vec_size_bytes h1
  · exact armIsI64Vec_size_bytes h2

theorem armVecSlotWidth_bits_eq {t : Ty} {w : SlotWidth} (hw : armVecSlotWidth t = some w) :
    w.bits = t.size := by
  cases t with
  | pair a b =>
    dsimp only [armVecSlotWidth] at hw
    cases hb : armIsVecBits (.pair a b)
    · simp [hb] at hw
    · simp only [hb, ↓reduceIte] at hw
      split at hw <;> first | (cases hw; simp_all [SlotWidth.bits]) | cases hw
  | bool | bits _ | float _ => cases hw

theorem armVecSlotWidth_bytes {t : Ty} {w : SlotWidth} (hw : armVecSlotWidth t = some w) :
    t.bytes = 8 * w.slots := by
  cases t with
  | pair a b =>
    have hb : armIsVecBits (.pair a b) = true := by
      dsimp only [armVecSlotWidth] at hw
      cases h : armIsVecBits (.pair a b) <;> simp [h] at hw ⊢
    have hbs := armIsVecBits_size_bytes hb
    have hbits := armVecSlotWidth_bits_eq hw
    rw [SlotWidth.bits_eq_64_mul_slots] at hbits
    omega
  | bool | bits _ | float _ => cases hw

theorem armIs128Vec_size {t : Ty} (h : armIs128Vec t = true) : t.size = 128 := by
  cases t with
  | pair a b =>
    dsimp only [armIs128Vec] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    exact h.2
  | bool | bits _ | float _ => dsimp only [armIs128Vec] at h; cases h

theorem armIs128Vec_bytes {t : Ty} (h : armIs128Vec t = true) : t.bytes = 16 := by
  cases t with
  | pair a b =>
    dsimp only [armIs128Vec] at h
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    have hbs := armIsVecBits_size_bytes h.1
    omega
  | bool | bits _ | float _ => dsimp only [armIs128Vec] at h; cases h

theorem bytes8ToU64_u64ToBytes8 (x : BitVec 64) :
    match u64ToBytes8 x with
    | [b0, b1, b2, b3, b4, b5, b6, b7] => bytes8ToU64 b0 b1 b2 b3 b4 b5 b6 b7 = x
    | _ => False := by
  dsimp only [u64ToBytes8, bytes8ToU64]
  apply BitVec.eq_of_toNat_eq
  have hx : x.toNat < 2 ^ 64 := x.isLt
  have hu : ∀ n : Nat, (UInt8.ofNat n).toNat = n % 256 := fun n => by
    change (BitVec.ofNat 8 n).toNat = n % 256; simp
  simp only [BitVec.toNat_ofNat, hu]
  omega

theorem decodeArmWideSentinel_encode (ws : ArmWideSentinel) :
    decodeArmWideSentinel (encodeArmWideSentinel ws) = some ws := by
  cases ws with
  | vmov vd vs =>
    have hd : (UInt8.ofNat (armVRegIdx vd)).toNat = armVRegIdx vd := by
      have := armVRegIdx_lt32 vd
      change (BitVec.ofNat 8 (armVRegIdx vd)).toNat = _; simp; omega
    have hs : (UInt8.ofNat (armVRegIdx vs)).toNat = armVRegIdx vs := by
      have := armVRegIdx_lt32 vs
      change (BitVec.ofNat 8 (armVRegIdx vs)).toNat = _; simp; omega
    dsimp only [encodeArmWideSentinel, decodeArmWideSentinel]
    simp [hd, hs, armVRegOfIdx?_armVRegIdx]
  | vslotSt is512 off vr =>
    have hr : (UInt8.ofNat (armVRegIdx vr)).toNat = armVRegIdx vr := by
      have := armVRegIdx_lt32 vr
      change (BitVec.ofNat 8 (armVRegIdx vr)).toNat = _; simp; omega
    have hb := bytes8ToU64_u64ToBytes8 off
    dsimp only [u64ToBytes8] at hb
    cases is512 <;> (
      dsimp only [encodeArmWideSentinel, decodeArmWideSentinel, u64ToBytes8]
      simp [hr, armVRegOfIdx?_armVRegIdx, hb])
  | vslotLd is512 vd off =>
    have hd : (UInt8.ofNat (armVRegIdx vd)).toNat = armVRegIdx vd := by
      have := armVRegIdx_lt32 vd
      change (BitVec.ofNat 8 (armVRegIdx vd)).toNat = _; simp; omega
    have hb := bytes8ToU64_u64ToBytes8 off
    dsimp only [u64ToBytes8] at hb
    cases is512 <;> (
      dsimp only [encodeArmWideSentinel, decodeArmWideSentinel, u64ToBytes8]
      simp [hd, armVRegOfIdx?_armVRegIdx, hb])

theorem encodeArmWideSentinel_size_pos (ws : ArmWideSentinel) :
    0 < (encodeArmWideSentinel ws).size := by
  cases ws with
  | vmov _ _ => dsimp only [encodeArmWideSentinel, ByteArray.size]; simp
  | vslotSt is512 _ _ | vslotLd is512 _ _ =>
    cases is512 <;> (dsimp only [encodeArmWideSentinel, u64ToBytes8, ByteArray.size]; simp)

/-! ## 2. `maskOutsideHost` & `DirPreserves` Lifting Engine -/

/-- True iff `d` is NOT a `.NEON` instruction (so executing `d` leaves `s.vregs` unchanged). -/
@[expose] def isNonNeonDir : Directive → Bool
  | .instr ⟨_, .NEON _⟩ => false
  | _ => true

theorem isNonNeonDir_of_isPureDir {d : Directive} (h : isPureDir d = true) :
    isNonNeonDir d = true := by
  cases d with
  | instr i =>
    rcases i with ⟨w, op⟩
    cases op with
    | NEON _ => dsimp only [isPureDir, isPureInstr, isPureOp] at h; cases h
    | _ => rfl
  | label _ | byteArray _ | word _ _ => rfl

/-- Directive `d` preserves a state relation `Inv` across every `next` and `jmp` continuation. -/
@[expose] def DirPreserves (Inv : MachineData → MachineData → Prop) (d : Directive) : Prop :=
  ∀ [Labels] (s : MachineData) (p : Std.Rco Int64)
    (next1 next2 : MachineData → Effects) (jmp1 jmp2 : Int64 → MachineData → Effects)
    (P1 P2 : MachineState → Prop),
    (∀ s', Inv s s' → (next1 s').All P1 → (next2 s').All P2) →
    (∀ a s', Inv s s' → (jmp1 a s').All P1 → (jmp2 a s').All P2) →
    (d.interp s p next1 jmp1).All P1 → (d.interp s p next2 jmp2).All P2

theorem effects_all_mono {P1 P2 : MachineState → Prop} (h12 : ∀ st, P1 st → P2 st) :
    ∀ (e : Effects), e.All P1 → e.All P2
  | .done st, h => h12 st h
  | .unimplemented _, h => False.elim h
  | .unaligned_sp .., h => False.elim h
  | .nonmem_load .., h => False.elim h
  | .nonmem_store .., h => False.elim h
  | @Effects.undefined _ _ k, h => fun v => effects_all_mono h12 (k v) (h v)
  | .require_read_access _ _ k, h => effects_all_mono h12 (k ()) h
  | .require_write_access _ _ k, h => effects_all_mono h12 (k ()) h
  | .require_exec_access _ k, h => effects_all_mono h12 (k ()) h

theorem load_all_inv {s : MachineData} {addr : BitVec 64} {w : MemWidth}
    {r1 r2 : w.type → MachineData → Effects} {P1 P2 : MachineState → Prop}
    (h : (s.load addr w r1).All P1) (hr : ∀ v, (r1 v s).All P1 → (r2 v s).All P2) :
    (s.load addr w r2).All P2 := by
  simp only [MachineData.load, Effects.All] at h ⊢
  cases hl : Mem.loadInt s.dmem addr w.bytes with
  | none => rw [hl] at h; exact False.elim h
  | some i => rw [hl] at h; exact hr (.ofInt w.bits i) h

theorem store_all_inv {s : MachineData} {addr : BitVec 64} {w : MemWidth} {v : w.type}
    {r1 r2 : MachineData → Effects} {P1 P2 : MachineState → Prop}
    (h : (s.store addr v r1).All P1)
    (hr : (r1 { s with dmem := Mem.storeInt s.dmem addr w.bytes v.toInt }).All P1 →
          (r2 { s with dmem := Mem.storeInt s.dmem addr w.bytes v.toInt }).All P2) :
    (s.store addr v r2).All P2 := by
  simp only [MachineData.store, Effects.All] at h ⊢
  cases hl : Mem.loadInt s.dmem addr w.bytes with
  | none => rw [hl] at h; exact False.elim h
  | some _ => rw [hl] at h; exact hr h

theorem checkSP_all_inv {m : AddrExpr} {s : MachineData} {k1 k2 : Unit → Effects}
    {P1 P2 : MachineState → Prop}
    (h : (m.checkSPAlignment s k1).All P1) (hk : (k1 ()).All P1 → (k2 ()).All P2) :
    (m.checkSPAlignment s k2).All P2 := by
  rcases m with ⟨b, off⟩
  cases b with | low x =>
  cases x with
  | SP =>
    dsimp only [AddrExpr.checkSPAlignment] at h ⊢
    split at h
    · simp [Effects.All] at h
    · rename_i hsp; simp only [hsp]; exact hk h
  | reg _ => exact hk h

theorem unscaled_checkSP_all_inv {m : UnscaledAddrExpr} {s : MachineData}
    {k1 k2 : Unit → Effects} {P1 P2 : MachineState → Prop}
    (h : (m.checkSPAlignment s k1).All P1) (hk : (k1 ()).All P1 → (k2 ()).All P2) :
    (m.checkSPAlignment s k2).All P2 := by
  rcases m with ⟨b, imm⟩
  cases b with | low x =>
  cases x with
  | SP =>
    dsimp only [UnscaledAddrExpr.checkSPAlignment] at h ⊢
    split at h
    · simp [Effects.All] at h
    · rename_i hsp; simp only [hsp]; exact hk h
  | reg _ => exact hk h

private theorem addrExpr_eval_vregs [Labels] (m : AddrExpr) (s : MachineData) (p : Std.Rco Int64) :
    (m.eval s p).2.vregs = s.vregs := by
  rcases m with ⟨b, off⟩
  cases off with
  | reg _ => rfl
  | imm i =>
    rcases i with ⟨imm, idx⟩
    cases idx with
    | none => rfl
    | some ix => cases ix <;> rfl

theorem addrExpr_interpLoad_vregs [Labels] {w : MemWidth} (m : AddrExpr) (s : MachineData)
    (p : Std.Rco Int64) {r1 r2 : w.type → MachineData → Effects} {P1 P2 : MachineState → Prop}
    (h : (m.interpLoad (w := w) s p r1).All P1)
    (hr : ∀ v s', s'.vregs = s.vregs → (r1 v s').All P1 → (r2 v s').All P2) :
    (m.interpLoad (w := w) s p r2).All P2 := by
  dsimp only [AddrExpr.interpLoad] at h ⊢
  refine checkSP_all_inv h fun h1 => ?_
  exact load_all_inv h1 fun v h2 => hr v (m.eval s p).2 (addrExpr_eval_vregs m s p) h2

theorem addrExpr_interpStore_vregs [Labels] {w : MemWidth} (m : AddrExpr) (s : MachineData)
    (p : Std.Rco Int64) (v : w.type) {r1 r2 : MachineData → Effects} {P1 P2 : MachineState → Prop}
    (h : (m.interpStore (w := w) s p v r1).All P1)
    (hr : ∀ s', s'.vregs = s.vregs → (r1 s').All P1 → (r2 s').All P2) :
    (m.interpStore (w := w) s p v r2).All P2 := by
  dsimp only [AddrExpr.interpStore] at h ⊢
  refine checkSP_all_inv h fun h1 => ?_
  exact store_all_inv h1 fun h2 => hr _ (addrExpr_eval_vregs m s p) h2

theorem addrOrLit_interpLoad_vregs [Labels] {w : MemWidth} (m : AddrOrLit)
    (s : MachineData) (p : Std.Rco Int64) {r1 r2 : w.type → MachineData → Effects}
    {P1 P2 : MachineState → Prop}
    (h : (m.interpLoad (w := w) s p r1).All P1)
    (hr : ∀ v s', s'.vregs = s.vregs → (r1 v s').All P1 → (r2 v s').All P2) :
    (m.interpLoad (w := w) s p r2).All P2 := by
  cases m with
  | addr a => exact addrExpr_interpLoad_vregs a s p h hr
  | lit l =>
    cases l with
    | addr _ => exact load_all_inv h fun v h1 => hr v s rfl h1
    | pool _ => exact hr _ s rfl h

theorem unscaled_interpLoad_vregs [Labels] {w : MemWidth} (m : UnscaledAddrExpr)
    (s : MachineData) (p : Std.Rco Int64) {r1 r2 : w.type → MachineData → Effects}
    {P1 P2 : MachineState → Prop}
    (h : (m.interpLoad (w := w) s p r1).All P1)
    (hr : ∀ v s', s'.vregs = s.vregs → (r1 v s').All P1 → (r2 v s').All P2) :
    (m.interpLoad (w := w) s p r2).All P2 := by
  dsimp only [UnscaledAddrExpr.interpLoad] at h ⊢
  exact unscaled_checkSP_all_inv h fun h1 => load_all_inv h1 fun v h2 => hr v s rfl h2

theorem unscaled_interpStore_vregs [Labels] {w : MemWidth} (m : UnscaledAddrExpr)
    (s : MachineData) (p : Std.Rco Int64) (v : w.type) {r1 r2 : MachineData → Effects}
    {P1 P2 : MachineState → Prop}
    (h : (m.interpStore (w := w) s p v r1).All P1)
    (hr : ∀ s', s'.vregs = s.vregs → (r1 s').All P1 → (r2 s').All P2) :
    (m.interpStore (w := w) s p v r2).All P2 := by
  dsimp only [UnscaledAddrExpr.interpStore] at h ⊢
  exact unscaled_checkSP_all_inv h fun h1 => store_all_inv h1 fun h2 => hr _ rfl h2

/-- Every non-NEON directive preserves `s.vregs` identically across execution. -/
theorem nonNeonDir_preserves_vregs {d : Directive} (hd : isNonNeonDir d = true) :
    DirPreserves (fun s s' => s'.vregs = s.vregs) d := by
  intro _ s p next1 next2 jmp1 jmp2 P1 P2 hnext hjmp h
  cases d with
  | label _ => exact hnext s rfl h
  | byteArray bs =>
    dsimp only [Directive.interp] at h ⊢
    split at h
    · rename_i he; simp only [he, ↓reduceIte]; exact hnext s rfl h
    · exact False.elim h
  | word n e =>
    cases n with
    | zero => exact hnext s rfl h
    | succ _ => exact False.elim h
  | instr ins =>
    rcases ins with ⟨w, op⟩
    dsimp only [Directive.interp, Instr.interp, Effects.All] at h ⊢
    cases op with
    | NEON _ => dsimp only [isNonNeonDir] at hd; cases hd
    | LDR _ src | LDRSW _ src =>
      exact addrOrLit_interpLoad_vregs src s p h fun _ _ hv h1 => hnext _ hv h1
    | STR _ dst | STRB _ dst | STRH _ dst =>
      exact addrExpr_interpStore_vregs dst s p _ h fun _ hv h1 => hnext _ hv h1
    | LDUR _ src | LDURB _ src | LDURSB _ src | LDURH _ src | LDURSH _ src | LDURSW _ src =>
      exact unscaled_interpLoad_vregs src s p h fun _ _ hv h1 => hnext _ hv h1
    | STUR _ dst | STURB _ dst | STURH _ dst =>
      exact unscaled_interpStore_vregs dst s p _ h fun _ hv h1 => hnext _ hv h1
    | LDRB _ src | LDRSB _ src | LDRH _ src | LDRSH _ src =>
      exact addrExpr_interpLoad_vregs src s p h fun _ _ hv h1 => hnext _ hv h1
    | LDP _ _ src | LDPSW _ _ src =>
      dsimp only [Operation.interp] at h ⊢
      refine checkSP_all_inv h fun h1 =>
        load_all_inv h1 fun _ h2 => load_all_inv h2 fun _ h3 =>
          hnext _ (addrExpr_eval_vregs src s p) h3
    | STP _ _ dst =>
      dsimp only [Operation.interp] at h ⊢
      refine checkSP_all_inv h fun h1 =>
        store_all_inv h1 fun h2 => store_all_inv h2 fun h3 =>
          hnext _ (addrExpr_eval_vregs dst s p) h3
    | B _ | BL _ | BLR _ | BR _ | RET _ => exact hjmp _ _ rfl h
    | B_cond _ _ | CBZ _ _ | CBNZ _ _ | TBZ _ _ _ | TBNZ _ _ _ =>
      dsimp only [Operation.interp] at h ⊢
      split at h
      · rename_i hc; simp only [hc]; exact hjmp _ _ rfl h
      · rename_i hc; simp only [hc]; exact hnext _ rfl h
    | _ => exact hnext _ rfl h

/-- Mask directive `d` at index `i` outside `[k, k + len)` into a same-size trapping `.word`
(preserving `.label` directives verbatim). -/
@[expose] def maskDirOutside (l : LayoutSpec) (k len i : Nat) (d : Directive) : Directive :=
  if k ≤ i && i < k + len then d
  else match d with
    | .label lab => .label lab
    | _ => .word (l.size d i) (.int64 0)

/-- Replace every non-label directive outside `[k, k + len)` by a same-size trapping `.word`. -/
@[expose] def maskProgOutside (l : LayoutSpec) (p : Program) (k len : Nat) : Program :=
  p.mapIdx (maskDirOutside l k len)

theorem maskProgOutside_length (l : LayoutSpec) (p : Program) (k len : Nat) :
    (maskProgOutside l p k len).length = p.length := by
  simp [maskProgOutside]

theorem maskProgOutside_getElem? (l : LayoutSpec) (p : Program) (k len i : Nat) :
    (maskProgOutside l p k len)[i]? = p[i]?.map (maskDirOutside l k len i) := by
  simp [maskProgOutside]

theorem maskDirOutside_size (l : LayoutSpec) (k len i : Nat) (d : Directive) :
    l.size (maskDirOutside l k len i d) i = l.size d i := by
  dsimp only [maskDirOutside]
  by_cases h : k ≤ i && i < k + len
  · simp [h]
  · simp only [h, Bool.false_eq_true, ↓reduceIte]
    cases d <;> rfl

private theorem maskProgOutside_sizes_eq (l : LayoutSpec) (p : Program) (k len : Nat) :
    (l.apply (maskProgOutside l p k len)).program.map (·.size) =
      (l.apply p).program.map (·.size) := by
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map, Kraken.LayoutSpec.apply_getElem?, maskProgOutside_getElem?,
    Option.map_map]
  cases hp : p[i]? with
  | none => rfl
  | some d =>
    simp only [Option.map_some, Function.comp_apply, maskDirOutside_size]

private theorem maskProgOutside_sizeBefore (l : LayoutSpec) (p : Program) (k len n : Nat) :
    (l.apply (maskProgOutside l p k len)).sizeBefore n = (l.apply p).sizeBefore n := by
  simp only [Kraken.Executable.sizeBefore, List.map_take, maskProgOutside_sizes_eq]

private theorem maskProgOutside_addrOf (l : LayoutSpec) (p : Program) (k len n : Nat) :
    (l.apply (maskProgOutside l p k len)).addrOf n = (l.apply p).addrOf n := by
  change l.start + Int64.ofNat ((l.apply (maskProgOutside l p k len)).sizeBefore n) =
    l.start + Int64.ofNat ((l.apply p).sizeBefore n)
  rw [maskProgOutside_sizeBefore]

/-- Same-address, same-label `Host` trapping outside `[k, k + len)`. -/
@[expose, instance_reducible] def maskOutsideHost (h : Host) (k len : Nat) : Host where
  prog := maskProgOutside h.layout.toSpec h.prog k len
  layout := h.layout.toSpec.toLayout _
  addr_determines_offset m n heq := by
    change (h.layout.toSpec.apply (maskProgOutside h.layout.toSpec h.prog k len)).addrOf m =
      (h.layout.toSpec.apply (maskProgOutside h.layout.toSpec h.prog k len)).addrOf n at heq
    rw [maskProgOutside_addrOf, maskProgOutside_addrOf] at heq
    change (h.layout.toSpec.apply (maskProgOutside h.layout.toSpec h.prog k len)).sizeBefore m =
      (h.layout.toSpec.apply (maskProgOutside h.layout.toSpec h.prog k len)).sizeBefore n
    rw [maskProgOutside_sizeBefore, maskProgOutside_sizeBefore]
    exact h.addr_determines_offset m n heq

theorem maskOutsideHost_addrOf (h : Host) (k len n : Nat) :
    @Host.addrOf (maskOutsideHost h k len) n = @Host.addrOf h n :=
  maskProgOutside_addrOf h.layout.toSpec h.prog k len n

theorem maskOutsideHost_exe_getElem? (h : Host) (k len i : Nat) :
    (@Host.exe (maskOutsideHost h k len)).program[i]? =
      h.prog[i]?.map (fun d =>
        ⟨maskDirOutside h.layout.toSpec k len i d, h.layout.toSpec.size d i⟩) := by
  change (h.layout.toSpec.apply (maskProgOutside h.layout.toSpec h.prog k len)).program[i]? = _
  rw [Kraken.LayoutSpec.apply_getElem?, maskProgOutside_getElem?, Option.map_map]
  cases hp : h.prog[i]? with
  | none => rfl
  | some d =>
    simp only [Option.map_some, Function.comp_apply]
    congr 1; congr 1
    exact maskDirOutside_size h.layout.toSpec k len i d

theorem maskOutsideHost_infix (h : Host) {k : Nat} {c : List Directive}
    (hc : c.IsInfixAt h.prog k) :
    c.IsInfixAt (maskOutsideHost h k c.length).prog k := by
  rw [List.isInfixAt_iff_getElem?] at hc ⊢
  intro i hi
  change (maskProgOutside h.layout.toSpec h.prog k c.length)[k + i]? = some c[i]
  rw [maskProgOutside_getElem?, hc i hi]
  have hcond : (k ≤ k + i && k + i < k + c.length) = true := by
    simp only [Bool.and_eq_true, decide_eq_true_eq]; omega
  simp only [Option.map_some, maskDirOutside, hcond, ↓reduceIte]

theorem maskOutsideHost_labels (h : Host) (k len : Nat) :
    Executable.labels (@Host.exe (maskOutsideHost h k len)) = Executable.labels (@Host.exe h) := by
  dsimp only [Executable.labels]
  congr 1; funext lab
  let f : Kraken.Addressable Directive → Option Int64 :=
    fun x => if x.directive = .label lab then some x.addr else none
  have hmap : (@Host.exe (maskOutsideHost h k len)).withAddresses.map f =
      (@Host.exe h).withAddresses.map f := by
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_map, Kraken.Executable.getElem?_withAddresses_eq,
      maskOutsideHost_exe_getElem?, @Host.exe_getElem? h i, Option.map_map]
    have had : (@Host.exe (maskOutsideHost h k len)).addrOf i = (@Host.exe h).addrOf i :=
      maskOutsideHost_addrOf h k len i
    rw [had]
    cases hd : h.prog[i]? with
    | none => rfl
    | some d =>
      dsimp only [f, maskDirOutside]
      by_cases hkr : k ≤ i && i < k + len
      · simp [hkr]
      · simp only [hkr, Bool.false_eq_true, ↓reduceIte]
        cases d <;> simp
  have findSome_eq_map : ∀ (xs : List (Kraken.Addressable Directive)),
      xs.findSome? f = (xs.map f).findSome? id := by
    intro xs; induction xs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.findSome?_cons, List.map_cons]
      cases f x <;> simp [ih]
  change (@Host.exe (maskOutsideHost h k len)).withAddresses.findSome? f =
    (@Host.exe h).withAddresses.findSome? f
  rw [findSome_eq_map, findSome_eq_map, hmap]

theorem maskOutsideHost_labelAddr (h : Host) (k len : Nat) (l : Sym) :
    hostLabel (maskOutsideHost h k len) l = hostLabel h l := by
  dsimp only [hostLabel]
  change (Executable.labels (@Host.exe (maskOutsideHost h k len))).label l =
    (Executable.labels (@Host.exe h)).label l
  rw [maskOutsideHost_labels h k len]

private theorem dropWhile_eq_drop_sub {α : Type} (p : α → Bool) (l : List α) :
    l.dropWhile p = l.drop (l.length - (l.dropWhile p).length) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.dropWhile_cons, List.length_cons]
    split
    · have hle := List.Sublist.length_le (List.dropWhile_sublist (p := p) (l := xs))
      rw [show xs.length + 1 - (xs.dropWhile p).length =
        (xs.length - (xs.dropWhile p).length) + 1 by omega]
      simpa using ih
    · simp

private theorem takeWhile_eq_take_len {α : Type} (q : α → Bool) (l : List α) :
    l.takeWhile q = l.take (l.takeWhile q).length := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.takeWhile_cons]
    split
    · simp only [List.length_cons, List.take_succ_cons]; exact congrArg (x :: ·) ih
    · simp

private theorem range_filterMap_slice {α : Type} (l : List α) (start cnt : Nat)
    (hle : start + cnt ≤ l.length) :
    ((List.range cnt).map (start + ·)).filterMap (fun i => l[i]?) = (l.drop start).take cnt := by
  induction cnt with
  | zero => simp
  | succ c ih =>
    rw [List.range_succ, List.map_append, List.filterMap_append, ih (by omega)]
    simp only [List.map_cons, List.map_nil, List.filterMap_cons, List.filterMap_nil,
      List.getElem?_eq_getElem (by omega : start + c < l.length)]
    rw [List.take_add_one, List.getElem?_drop,
      List.getElem?_eq_getElem (by omega : start + c < l.length)]
    rfl

private theorem same_addr_drop_take_len {p q : Kraken.Addressable Directive → Bool}
    (hp : ∀ a b, a.addr = b.addr → p a = p b)
    (hq : ∀ a b, a.addr = b.addr → q a = q b) :
    ∀ (l1 l2 : List (Kraken.Addressable Directive)),
      l1.length = l2.length →
      (∀ i (h1 : i < l1.length) (h2 : i < l2.length), l1[i].addr = l2[i].addr) →
      (l1.dropWhile p).length = (l2.dropWhile p).length ∧
      ((l1.dropWhile p).takeWhile q).length = ((l2.dropWhile p).takeWhile q).length := by
  have htake : ∀ (a b : List (Kraken.Addressable Directive)),
      a.length = b.length →
      (∀ i (h1 : i < a.length) (h2 : i < b.length), a[i].addr = b[i].addr) →
      (a.takeWhile q).length = (b.takeWhile q).length := by
    intro a; induction a with
    | nil => intro b hl _; rw [List.eq_nil_of_length_eq_zero hl.symm]
    | cons x xs ih =>
      intro b hl ha
      cases b with
      | nil => simp at hl
      | cons y ys =>
        have hxy := hq x y (ha 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
        simp only [List.takeWhile_cons, hxy]
        split
        · simp only [List.length_cons]
          exact congrArg Nat.succ (ih ys (by simpa using hl)
            fun i h1 h2 => ha (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2))
        · rfl
  intro l1; induction l1 with
  | nil => intro l2 hl _; rw [List.eq_nil_of_length_eq_zero hl.symm]; exact ⟨rfl, rfl⟩
  | cons x xs ih =>
    intro l2 hl ha
    cases l2 with
    | nil => simp at hl
    | cons y ys =>
      have hxy := hp x y (ha 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
      simp only [List.dropWhile_cons, hxy]
      split
      · exact ih ys (by simpa using hl)
          fun i h1 h2 => ha (i + 1) (Nat.succ_lt_succ h1) (Nat.succ_lt_succ h2)
      · exact ⟨hl, htake (x :: xs) (y :: ys) hl ha⟩

private theorem maskOutsideHost_directivesAtAddress (h : Host) (k len : Nat) (pc : Int64) :
    let e1 := @Host.exe (maskOutsideHost h k len)
    let e2 := @Host.exe h
    ∃ idxs : List Nat,
      e1.directivesAtAddress pc = idxs.filterMap (fun i => e1.program[i]?) ∧
      e2.directivesAtAddress pc = idxs.filterMap (fun i => e2.program[i]?) := by
  let e1 := @Host.exe (maskOutsideHost h k len)
  let e2 := @Host.exe h
  have hp1_len : e1.program.length = h.prog.length := by
    change (h.layout.toSpec.apply (maskProgOutside h.layout.toSpec h.prog k len)).program.length =
      h.prog.length
    rw [Kraken.LayoutSpec.apply_eq, List.length_mapIdx]
    exact maskProgOutside_length h.layout.toSpec h.prog k len
  have hp2_len : e2.program.length = h.prog.length := by
    simp only [e2, Host.exe, Kraken.Layout.apply, List.length_mapIdx]
  have hlen1 : e1.withAddresses.length = h.prog.length := by
    have := congrArg List.length (Kraken.Executable.withAddresses_map_snd e1.program e1.startAddr)
    simpa [hp1_len] using this
  have hlen2 : e2.withAddresses.length = h.prog.length := by
    have := congrArg List.length (Kraken.Executable.withAddresses_map_snd e2.program e2.startAddr)
    simpa [hp2_len] using this
  have haddr : ∀ i (h1 : i < e1.withAddresses.length) (h2 : i < e2.withAddresses.length),
      e1.withAddresses[i].addr = e2.withAddresses[i].addr := by
    intro i h1 h2
    have ha1 := Kraken.Executable.getElem?_withAddresses_eq e1 i
    have ha2 := Kraken.Executable.getElem?_withAddresses_eq e2 i
    rw [List.getElem?_eq_getElem h1, maskOutsideHost_exe_getElem?] at ha1
    rw [List.getElem?_eq_getElem h2, @Host.exe_getElem? h i] at ha2
    cases hp : h.prog[i]? with
    | none => exact absurd (List.getElem?_eq_none_iff.mp hp) (by omega)
    | some d =>
      rw [hp] at ha1 ha2
      simp only [Option.map_some, Option.some.injEq] at ha1 ha2
      have h1e := congrArg (·.addr) ha1
      have h2e := congrArg (·.addr) ha2
      rw [h1e, h2e]
      exact maskOutsideHost_addrOf h k len i
  let p1 : Kraken.Addressable Directive → Bool := fun x => decide (x.addr ≠ pc)
  let q1 : Kraken.Addressable Directive → Bool := fun x => decide (x.addr = pc)
  have ⟨hdrop, htake⟩ := same_addr_drop_take_len (p := p1) (q := q1)
    (fun a b hab => by simp [p1, hab]) (fun a b hab => by simp [q1, hab])
    e1.withAddresses e2.withAddresses (hlen1.trans hlen2.symm) haddr
  let start := h.prog.length - (e1.withAddresses.dropWhile p1).length
  let cnt := ((e1.withAddresses.dropWhile p1).takeWhile q1).length
  have h1le : (e1.withAddresses.dropWhile p1).length ≤ h.prog.length := by
    rw [← hlen1]; exact List.Sublist.length_le (List.dropWhile_sublist _)
  have h2le : cnt ≤ (e1.withAddresses.dropWhile p1).length :=
    List.Sublist.length_le (List.takeWhile_sublist _)
  refine ⟨(List.range cnt).map (start + ·), ?_, ?_⟩
  · rw [range_filterMap_slice e1.program start cnt (by omega)]
    dsimp only [Kraken.Executable.directivesAtAddress]
    change ((e1.withAddresses.dropWhile p1).takeWhile q1).map (·.toSized) = _
    have h1a : (e1.withAddresses.dropWhile p1).takeWhile q1 =
        (e1.withAddresses.dropWhile p1).take cnt := takeWhile_eq_take_len q1 _
    have h1b : e1.withAddresses.dropWhile p1 = e1.withAddresses.drop start := by
      rw [dropWhile_eq_drop_sub p1, hlen1]
    rw [h1a, h1b, List.map_take, List.map_drop,
      Kraken.Executable.withAddresses_map_snd e1.program e1.startAddr]
  · rw [range_filterMap_slice e2.program start cnt (by omega)]
    dsimp only [Kraken.Executable.directivesAtAddress]
    change ((e2.withAddresses.dropWhile p1).takeWhile q1).map (·.toSized) = _
    have h2a : (e2.withAddresses.dropWhile p1).takeWhile q1 =
        (e2.withAddresses.dropWhile p1).take cnt := by
      dsimp only [cnt]; rw [htake]; exact takeWhile_eq_take_len q1 _
    have h2b : e2.withAddresses.dropWhile p1 = e2.withAddresses.drop start := by
      rw [dropWhile_eq_drop_sub p1, hlen2, ← hdrop]
    rw [h2a, h2b, List.map_take, List.map_drop,
      Kraken.Executable.withAddresses_map_snd e2.program e2.startAddr]

private theorem directives_interp_mask_lift {h : Host} {k len : Nat}
    {Inv : MachineData → MachineData → Prop}
    (hrefl : ∀ s, Inv s s) (htrans : ∀ a b c, Inv a b → Inv b c → Inv a c)
    (hinv : ∀ i, k ≤ i → i < k + len → ∀ d, h.prog[i]? = some d → DirPreserves Inv d)
    (hnsent : ∀ i, k ≤ i → i < k + len → ∀ d, h.prog[i]? = some d →
      isArmWideSentinelDir d = false) :
    ∀ (idxs : List Nat) (s : MachineData) (pc : Int64) (Q : MachineState → Prop),
      letI : Labels := Executable.labels (@Host.exe h)
      (Directives.interp (idxs.filterMap fun i => (@Host.exe (maskOutsideHost h k len)).program[i]?)
        s pc (fun a s' => .done ⟨s', a⟩)).All Q →
      armWideSentinelAt (idxs.filterMap fun i => (@Host.exe h).program[i]?) = none ∧
      (Directives.interp (idxs.filterMap fun i => (@Host.exe h).program[i]?)
        s pc (fun a s' => .done ⟨s', a⟩)).All (fun st => Q st ∧ Inv s st.data)
  | [], s, pc, Q, hq => ⟨rfl, ⟨hq, hrefl s⟩⟩
  | i :: rest, s, pc, Q, hq => by
    letI : Labels := Executable.labels (@Host.exe h)
    simp only [List.filterMap_cons] at hq ⊢
    cases hd : h.prog[i]? with
    | none =>
      have h1 : (@Host.exe (maskOutsideHost h k len)).program[i]? = none := by
        rw [maskOutsideHost_exe_getElem?, hd]; rfl
      have h2 : (@Host.exe h).program[i]? = none := by
        rw [Host.exe_getElem?, hd]; rfl
      rw [h1] at hq; rw [h2]
      exact directives_interp_mask_lift hrefl htrans hinv hnsent rest s pc Q hq
    | some d =>
      let d1 := maskDirOutside h.layout.toSpec k len i d
      have hsz : h.layout.toSpec.size d i = h.layout.size i :=
        (Kraken.LayoutSpec.toLayout_size h.layout.toSpec hd).symm
      have hd1_get : (maskOutsideHost h k len).prog[i]? = some d1 := by
        change (maskProgOutside h.layout.toSpec h.prog k len)[i]? = some d1
        rw [maskProgOutside_getElem?, hd]; rfl
      have hsz1 : (maskOutsideHost h k len).layout.size i = h.layout.size i := by
        rw [Kraken.LayoutSpec.toLayout_size h.layout.toSpec hd1_get,
          maskDirOutside_size h.layout.toSpec k len i d, hsz]
      have h1 : (@Host.exe (maskOutsideHost h k len)).program[i]? =
          some ⟨d1, h.layout.size i⟩ := by
        rw [maskOutsideHost_exe_getElem?, hd]; simp only [Option.map_some, hsz]; rfl
      have h2 : (@Host.exe h).program[i]? = some ⟨d, h.layout.size i⟩ := by
        rw [@Host.exe_getElem? h i, hd]; rfl
      rw [h1] at hq; rw [h2]
      dsimp only [Directives.interp] at hq ⊢
      by_cases hz : h.layout.size i = 0
      · have hi1 := @inert_of_size_zero _ (maskOutsideHost h k len).layout _ i d1 hd1_get
          (hsz1.trans hz)
        have hi2 := @inert_of_size_zero _ h.layout _ i d hd hz
        rw [hi1] at hq; rw [hi2]
        have ih := directives_interp_mask_lift hrefl htrans hinv hnsent rest s
          (pc + Int64.ofNat (h.layout.size i)) Q hq
        refine ⟨?_, ih.2⟩
        dsimp only [armWideSentinelAt]; simp [hz, ih.1]
      · by_cases hkr : k ≤ i && i < k + len
        · have hd1 : d1 = d := by dsimp only [d1, maskDirOutside]; simp [hkr]
          rw [hd1] at hq
          have hkr' : k ≤ i ∧ i < k + len := by simpa [Bool.and_eq_true] using hkr
          have hpr := hinv i hkr'.1 hkr'.2 d hd
          have hns := hnsent i hkr'.1 hkr'.2 d hd
          have hsent_none : armWideSentinelAt
              ({ directive := d, size := h.layout.size i } ::
                rest.filterMap fun j => (@Host.exe h).program[j]?) = none := by
            dsimp only [armWideSentinelAt]
            have hzb : (h.layout.size i == 0) = false := beq_eq_false_iff_ne.mpr hz
            rw [hzb]; simp only [Bool.false_eq_true, ↓reduceIte]
            cases hrf : rest.filterMap fun j => (@Host.exe h).program[j]? with
            | cons _ _ => rfl
            | nil =>
              cases d with
              | byteArray arr =>
                dsimp only [isArmWideSentinelDir] at hns
                cases hdec : decodeArmWideSentinel arr with
                | none => simp [hdec]
                | some _ => rw [hdec] at hns; cases hns
              | instr _ | label _ | word _ _ => rfl
          refine ⟨hsent_none, ?_⟩
          refine hpr s ⟨pc, pc + Int64.ofNat (h.layout.size i)⟩ _ _ _ _ Q
            (fun st => Q st ∧ Inv s st.data)
            (fun s' hInv hrest => ?_)
            (fun a s' hInv hdone => by dsimp only [Effects.All] at hdone ⊢; exact ⟨hdone, hInv⟩) hq
          have ih := directives_interp_mask_lift hrefl htrans hinv hnsent rest s'
            (pc + Int64.ofNat (h.layout.size i)) Q hrest
          exact effects_all_mono (fun st ⟨hqst, hInv2⟩ => ⟨hqst, htrans s s' st.data hInv hInv2⟩)
            _ ih.2
        · have hd1_word : d1 = .word (h.layout.size i) (.int64 0) := by
            simp only [d1, maskDirOutside, hkr, Bool.false_eq_true, ↓reduceIte]
            cases d with
            | label _ =>
              have hlab0 : h.layout.size i = 0 := by unfold Kraken.Layout.size; rw [hd]
              exact absurd hlab0 hz
            | instr _ | byteArray _ | word _ _ => simp [hsz]
          rw [hd1_word] at hq
          obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hz
          rw [hm] at hq
          exact False.elim hq

theorem step1_maskOutsideHost_inv {h : Host} {k len : Nat}
    {Inv : MachineData → MachineData → Prop}
    (hrefl : ∀ s, Inv s s) (htrans : ∀ a b c, Inv a b → Inv b c → Inv a c)
    (hinv : ∀ i, k ≤ i → i < k + len → ∀ d, h.prog[i]? = some d → DirPreserves Inv d)
    (hnsent : ∀ i, k ≤ i → i < k + len → ∀ d, h.prog[i]? = some d →
      isArmWideSentinelDir d = false)
    {st : MachineState} {mid : MachineState → Prop}
    (hs : step1 (@Host.exe (maskOutsideHost h k len)) st mid) :
    armWideSentinelAt ((@Host.exe h).directivesAtAddress st.pc) = none ∧
    step1 (@Host.exe h) st (fun st' => mid st' ∧ Inv st.data st'.data) := by
  obtain ⟨idxs, h1, h2⟩ := maskOutsideHost_directivesAtAddress h k len st.pc
  dsimp only [step1, Executable.step] at hs ⊢
  rw [maskOutsideHost_labels h k len, h1] at hs
  rw [h2]
  exact directives_interp_mask_lift hrefl htrans hinv hnsent idxs st.data st.pc mid hs

theorem eventually_step1_maskOutsideHost_inv {h : Host} {k len : Nat}
    {Inv : MachineData → MachineData → Prop}
    (hrefl : ∀ s, Inv s s) (htrans : ∀ a b c, Inv a b → Inv b c → Inv a c)
    (hinv : ∀ i, k ≤ i → i < k + len → ∀ d, h.prog[i]? = some d → DirPreserves Inv d)
    (hnsent : ∀ i, k ≤ i → i < k + len → ∀ d, h.prog[i]? = some d →
      isArmWideSentinelDir d = false)
    {st : MachineState} {P : MachineState → Prop}
    (hev : Eventually (step1 (@Host.exe (maskOutsideHost h k len))) P st) :
    Eventually (step1 (@Host.exe h)) (fun st' => P st' ∧ Inv st.data st'.data) st := by
  induction hev with
  | done s hp => exact Eventually.done _ ⟨hp, hrefl s.data⟩
  | step s mid hs _ ih =>
    have ⟨_, hs'⟩ := step1_maskOutsideHost_inv hrefl htrans hinv hnsent hs
    refine Eventually.step s _ hs' ?_
    rintro st1 ⟨hmid, hInv1⟩
    refine eventually_weaken _ _ _ _ ?_ (ih st1 hmid)
    rintro st2 ⟨hp2, hInv2⟩
    exact ⟨hp2, htrans s.data st1.data st2.data hInv1 hInv2⟩

theorem eventually_armNeon_maskOutsideHost_inv {h : Host} {k len : Nat}
    {Inv : MachineData → MachineData → Prop}
    (hrefl : ∀ s, Inv s s) (htrans : ∀ a b c, Inv a b → Inv b c → Inv a c)
    (hinv : ∀ i, k ≤ i → i < k + len → ∀ d, h.prog[i]? = some d → DirPreserves Inv d)
    (hnsent : ∀ i, k ≤ i → i < k + len → ∀ d, h.prog[i]? = some d →
      isArmWideSentinelDir d = false)
    {st : MachineState} {hi : VReg → BitVec 384} {P : MachineState → Prop}
    (hev : Eventually (step1 (@Host.exe (maskOutsideHost h k len))) P st) :
    Eventually (armNeonStep h)
      (fun st' => P ⟨st'.data.base, st'.pc⟩ ∧ st'.data.hi = hi ∧ Inv st.data st'.data.base)
      ⟨⟨st.data, hi⟩, st.pc⟩ := by
  induction hev with
  | done s hp => exact Eventually.done _ ⟨hp, rfl, hrefl s.data⟩
  | step s mid hs _ ih =>
    have ⟨hsent, hs'⟩ := step1_maskOutsideHost_inv hrefl htrans hinv hnsent hs
    refine Eventually.step ({ data := ⟨s.data, hi⟩, pc := s.pc } : ArmNeonState)
      (fun st1 => mid ⟨st1.data.base, st1.pc⟩ ∧ st1.data.hi = hi ∧ Inv s.data st1.data.base)
      ?_ ?_
    · dsimp only [armNeonStep]
      rw [hsent]
      dsimp only
      exact effects_all_mono (fun st' ⟨hm, hi'⟩ => ⟨hm, rfl, hi'⟩) _ hs'
    · rintro ⟨⟨b1, hi1⟩, pc1⟩ ⟨hmid, rfl, hInv1⟩
      refine eventually_weaken _ _ _ _ ?_ (ih ⟨b1, pc1⟩ hmid)
      rintro st2 ⟨hp2, hhi2, hInv2⟩
      exact ⟨hp2, hhi2, htrans s.data b1 st2.data.base hInv1 hInv2⟩

theorem armWideSentinelAt_none_of_maskOutsideHost {h : Host} {k len : Nat}
    (hnsent : ∀ i, k ≤ i → i < k + len → ∀ d, h.prog[i]? = some d →
      isArmWideSentinelDir d = false)
    (pc : Int64) :
    armWideSentinelAt ((@Host.exe (maskOutsideHost h k len)).directivesAtAddress pc) = none := by
  have hall : ∀ sd ∈ (@Host.exe (maskOutsideHost h k len)).directivesAtAddress pc,
      isArmWideSentinelDir sd.directive = false := by
    intro sd hsd
    obtain ⟨i, hsd_eq, -⟩ := @Kraken.Program.mem_directivesAtAddress _ _
      (maskOutsideHost h k len).prog (maskOutsideHost h k len).layout pc sd hsd
    have hdir : sd.directive = (maskOutsideHost h k len).prog[i] := congrArg (·.directive) hsd_eq
    have hprog : (maskOutsideHost h k len).prog[(i : Nat)]? = some sd.directive := by
      rw [hdir, List.getElem?_eq_getElem i.isLt]; rfl
    change (maskProgOutside h.layout.toSpec h.prog k len)[(i : Nat)]? = some sd.directive at hprog
    rw [maskProgOutside_getElem?] at hprog
    cases hp : h.prog[(i : Nat)]? with
    | none => simp [hp] at hprog
    | some d =>
      simp only [hp, Option.map_some, Option.some.injEq] at hprog
      rw [← hprog]
      dsimp only [maskDirOutside]
      by_cases hkr : k ≤ (i : Nat) && (i : Nat) < k + len
      · have hkr' : k ≤ (i : Nat) ∧ (i : Nat) < k + len := by simpa [Bool.and_eq_true] using hkr
        simpa [hkr] using hnsent (i : Nat) hkr'.1 hkr'.2 d hp
      · simp only [hkr, Bool.false_eq_true, ↓reduceIte]
        cases d <;> rfl
  generalize (@Host.exe (maskOutsideHost h k len)).directivesAtAddress pc = ds at hall ⊢
  induction ds with
  | nil => rfl
  | cons sd rest ih =>
    dsimp only [armWideSentinelAt]
    split
    · exact ih fun x hx => hall x (List.mem_cons_of_mem _ hx)
    · cases rest with
      | cons _ _ => rfl
      | nil =>
        have hns := hall sd List.mem_cons_self
        cases hd : sd.directive with
        | byteArray arr =>
          rw [hd] at hns
          dsimp only [isArmWideSentinelDir] at hns
          cases hdec : decodeArmWideSentinel arr with
          | none => simp [hdec]
          | some _ => rw [hdec] at hns; cases hns
        | instr _ | label _ | word _ _ => rfl

/-- Project `Eventually (armNeonStep (maskOutsideHost h k len))` to real `Eventually (step1 h.exe)`
while threading any invariant `Inv` preserved by every directive in `[k, k + len)`. -/
theorem eventually_step1_of_armNeon_maskOutsideHost {h : Host} {k len : Nat}
    {Inv : MachineData → MachineData → Prop}
    (hrefl : ∀ s, Inv s s) (htrans : ∀ a b c, Inv a b → Inv b c → Inv a c)
    (hinv : ∀ i, k ≤ i → i < k + len → ∀ d, h.prog[i]? = some d → DirPreserves Inv d)
    (hnsent : ∀ i, k ≤ i → i < k + len → ∀ d, h.prog[i]? = some d →
      isArmWideSentinelDir d = false)
    {s : MachineData} {hi : VReg → BitVec 384} {pc : Int64} {P : ArmNeonState → Prop}
    (hev : Eventually (armNeonStep (maskOutsideHost h k len)) P ⟨⟨s, hi⟩, pc⟩) :
    Eventually (step1 (@Host.exe h))
      (fun st' => P ⟨⟨st'.data, hi⟩, st'.pc⟩ ∧ Inv s st'.data) ⟨s, pc⟩ := by
  have h1 : ∀ (st : ArmNeonState),
      Eventually (armNeonStep (maskOutsideHost h k len)) P st →
      Eventually (step1 (@Host.exe (maskOutsideHost h k len)))
        (fun st' => P ⟨⟨st'.data, st.data.hi⟩, st'.pc⟩) ⟨st.data.base, st.pc⟩ := by
    intro st he
    induction he with
    | done st' hp => exact Eventually.done _ hp
    | step st' mid hs _ ih =>
      dsimp only [armNeonStep] at hs
      rw [armWideSentinelAt_none_of_maskOutsideHost hnsent st'.pc] at hs
      refine Eventually.step ({ data := st'.data.base, pc := st'.pc } : MachineState)
        (fun ms => mid ⟨⟨ms.data, st'.data.hi⟩, ms.pc⟩) hs ?_
      intro ms hmid
      exact ih ⟨⟨ms.data, st'.data.hi⟩, ms.pc⟩ hmid
  exact eventually_step1_maskOutsideHost_inv hrefl htrans hinv hnsent (h1 ⟨⟨s, hi⟩, pc⟩ hev)

theorem dirPreserves_true (d : Directive) : DirPreserves (fun _ _ => True) d := by
  intro _ s p next1 next2 jmp1 jmp2 P1 P2 hnext hjmp h
  cases d with
  | label _ => exact hnext s trivial h
  | byteArray bs =>
    dsimp only [Directive.interp] at h ⊢
    split at h
    · rename_i he; simp only [he, ↓reduceIte]; exact hnext s trivial h
    · exact False.elim h
  | word n e =>
    cases n with
    | zero => exact hnext s trivial h
    | succ _ => exact False.elim h
  | instr ins =>
    rcases ins with ⟨w, op⟩
    dsimp only [Directive.interp, Instr.interp, Effects.All] at h ⊢
    cases op with
    | NEON nop =>
      cases nop with
      | VLDR ww vt src =>
        cases ww <;> exact addrExpr_interpLoad_vregs src s p h fun _ _ _ h1 => hnext _ trivial h1
      | VSTR ww vt dst =>
        cases ww <;> exact addrExpr_interpStore_vregs dst s p _ h fun _ _ h1 => hnext _ trivial h1
      | VLDUR ww vt src =>
        cases ww <;> exact unscaled_interpLoad_vregs src s p h fun _ _ _ h1 => hnext _ trivial h1
      | VSTUR ww vt dst =>
        cases ww <;> exact unscaled_interpStore_vregs dst s p _ h fun _ _ h1 => hnext _ trivial h1
      | SHL_I arr vd vn sh | USHR_I arr vd vn sh =>
        dsimp only [Operation.interp, NeonOp.interp] at h ⊢
        split at h
        · rename_i hc; simp only [hc, ↓reduceIte]; exact hnext _ trivial h
        · exact False.elim h
      | UMOV_W_S xd vn idx | EXT_16B xd vn _ idx =>
        dsimp only [Operation.interp, NeonOp.interp] at h ⊢
        split at h
        · rename_i hc; simp only [hc, ↓reduceIte]; exact hnext _ trivial h
        · exact False.elim h
      | _ => exact hnext _ trivial h
    | LDR _ src | LDRSW _ src =>
      exact addrOrLit_interpLoad_vregs src s p h fun _ _ _ h1 => hnext _ trivial h1
    | STR _ dst | STRB _ dst | STRH _ dst =>
      exact addrExpr_interpStore_vregs dst s p _ h fun _ _ h1 => hnext _ trivial h1
    | LDUR _ src | LDURB _ src | LDURSB _ src | LDURH _ src | LDURSH _ src | LDURSW _ src =>
      exact unscaled_interpLoad_vregs src s p h fun _ _ _ h1 => hnext _ trivial h1
    | STUR _ dst | STURB _ dst | STURH _ dst =>
      exact unscaled_interpStore_vregs dst s p _ h fun _ _ h1 => hnext _ trivial h1
    | LDRB _ src | LDRSB _ src | LDRH _ src | LDRSH _ src =>
      exact addrExpr_interpLoad_vregs src s p h fun _ _ _ h1 => hnext _ trivial h1
    | LDP _ _ src | LDPSW _ _ src =>
      dsimp only [Operation.interp] at h ⊢
      refine checkSP_all_inv h fun h1 =>
        load_all_inv h1 fun _ h2 => load_all_inv h2 fun _ h3 => hnext _ trivial h3
    | STP _ _ dst =>
      dsimp only [Operation.interp] at h ⊢
      refine checkSP_all_inv h fun h1 =>
        store_all_inv h1 fun h2 => store_all_inv h2 fun h3 => hnext _ trivial h3
    | B _ | BL _ | BLR _ | BR _ | RET _ => exact hjmp _ _ trivial h
    | B_cond _ _ | CBZ _ _ | CBNZ _ _ | TBZ _ _ _ | TBNZ _ _ _ =>
      dsimp only [Operation.interp] at h ⊢
      split at h
      · rename_i hc; simp only [hc]; exact hjmp _ _ trivial h
      · rename_i hc; simp only [hc]; exact hnext _ trivial h
    | _ => exact hnext _ trivial h

private theorem mem_infix_of_range {p c : List Directive} {k i : Nat} {d : Directive}
    (hc : c.IsInfixAt p k) (hi1 : k ≤ i) (hi2 : i < k + c.length) (hd : p[i]? = some d) :
    d ∈ c := by
  have hget := List.isInfixAt_iff_getElem?.mp hc (i - k) (by omega)
  rw [show k + (i - k) = i from by omega, hd] at hget
  cases hget
  exact List.getElem_mem (by omega)

/-- Lift any host-polymorphic `Program.wp` over non-sentinel directives (e.g. `emitClean is`)
into `armNeonMach.FallsTo`. -/
theorem armNeonFallsTo_of_wp {h : Host} {k : Nat} {c : List Directive}
    {gClob : List Reg} {vClob : List VReg} {fClob : FlagMask}
    {s : ArmNeonMData} {Q : ArmNeonMData → Prop} {post : ArmNeonState → Prop}
    (hnsent : ∀ d ∈ c, isArmWideSentinelDir d = false)
    (hwp : ∀ [Host], Program.wp c
      (fun b' => Q ⟨b', s.hi⟩ ∧ armNeonMach.Frame armCondReads s ⟨b', s.hi⟩ gClob vClob fClob)
      (fun _ _ => False) s.base) :
    armNeonMach.FallsTo armCondReads h k c gClob vClob fClob s Q post := by
  rcases s with ⟨sb, shi⟩
  intro hc hk
  let hm := maskOutsideHost h k c.length
  have hcm : c.IsInfixAt hm.prog k := maskOutsideHost_infix h hc
  have hev := @hwp hm k hcm
  have hns : ∀ i, k ≤ i → i < k + c.length → ∀ d, h.prog[i]? = some d →
      isArmWideSentinelDir d = false :=
    fun _ hi1 hi2 _ hd => hnsent _ (mem_infix_of_range hc hi1 hi2 hd)
  have hl := eventually_armNeon_maskOutsideHost_inv (h := h) (k := k) (len := c.length)
    (Inv := fun _ _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
    (fun _ _ _ d _ => dirPreserves_true d) hns (hi := shi) hev
  simp only [maskOutsideHost_addrOf] at hl
  dsimp only [armNeonMach, Machine.Run]
  refine eventually_trans _ _ _ _ hl ?_
  rintro ⟨⟨b', hi'⟩, pc'⟩ ⟨(⟨hpc, hq, hfr⟩ | hf), hhi, _⟩
  · dsimp only at hpc hhi
    cases hpc; cases hhi
    exact hk ⟨b', shi⟩ hq hfr
  · exact False.elim hf

theorem emitClean_noWideSentinel (is : List Instr) :
    ∀ d ∈ emitClean (D := ConstExpr) is, isArmWideSentinelDir d = false := by
  intro d hd
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp hd
  rfl

/-- Lift any host-polymorphic `armMach.FallsTo` over non-NEON non-sentinel directives into
`armNeonMach.FallsTo` (threading `s'.vregs = s.vregs` and `hi` unchanged). -/
theorem armNeonFallsTo_of_scalar {h : Host} {k : Nat} {c : List Directive}
    {gClob : List Reg} {fClob : FlagMask}
    {s : ArmNeonMData} {Q : MachineData → Prop} {post : ArmNeonState → Prop}
    (hnon : ∀ d ∈ c, isNonNeonDir d = true)
    (hnsent : ∀ d ∈ c, isArmWideSentinelDir d = false)
    (harm : ∀ {h' : Host} {k' : Nat} {post' : MachineState → Prop},
      armMach.FallsTo armCondReads h' k' c gClob [] fClob s.base Q post') :
    armNeonMach.FallsTo armCondReads h k c gClob [] fClob s (fun s' => Q s'.base) post := by
  rcases s with ⟨sb, shi⟩
  intro hc hk
  let hm := maskOutsideHost h k c.length
  have hcm : c.IsInfixAt hm.prog k := maskOutsideHost_infix h hc
  let post' : MachineState → Prop := fun st =>
    st.pc = @Host.addrOf hm (k + c.length) ∧ Q st.data ∧
      armMach.Frame armCondReads sb st.data gClob [] fClob
  have hev : Eventually (step1 (@Host.exe hm)) post' ⟨sb, @Host.addrOf hm k⟩ :=
    harm hcm fun s' hq hfr => Eventually.done _ ⟨rfl, hq, hfr⟩
  have hinv : ∀ i, k ≤ i → i < k + c.length → ∀ d, h.prog[i]? = some d →
      DirPreserves (fun a b => b.vregs = a.vregs) d :=
    fun _ hi1 hi2 _ hd => nonNeonDir_preserves_vregs (hnon _ (mem_infix_of_range hc hi1 hi2 hd))
  have hns : ∀ i, k ≤ i → i < k + c.length → ∀ d, h.prog[i]? = some d →
      isArmWideSentinelDir d = false :=
    fun _ hi1 hi2 _ hd => hnsent _ (mem_infix_of_range hc hi1 hi2 hd)
  have hl := eventually_armNeon_maskOutsideHost_inv (h := h) (k := k) (len := c.length)
    (Inv := fun a b => b.vregs = a.vregs) (fun _ => rfl) (fun _ _ _ h1 h2 => h2.trans h1)
    hinv hns (hi := shi) hev
  dsimp only [post'] at hl
  simp only [maskOutsideHost_addrOf] at hl
  dsimp only [armNeonMach, Machine.Run]
  refine eventually_trans _ _ _ _ hl ?_
  rintro ⟨⟨b', hi'⟩, pc'⟩ ⟨⟨hpc, hq, hfr⟩, hhi, hv⟩
  dsimp only at hpc hhi hv hq hfr
  cases hpc; cases hhi
  exact hk ⟨b', shi⟩ hq ⟨hfr.1, fun v _ => by simp only [hv], hfr.2.2⟩

/-- Lift any scalar control-flow/branch execution from `armMach` to `armNeonMach`. -/
theorem armNeonRun_of_scalar {h : Host} {k len : Nat} {c : List Directive}
    {s : ArmNeonMData} {P : MachineState → Prop} {post : ArmNeonState → Prop}
    (hc : c.IsInfixAt h.prog k) (hlen : len = c.length)
    (hnon : ∀ d ∈ c, isNonNeonDir d = true)
    (hnsent : ∀ d ∈ c, isArmWideSentinelDir d = false)
    (hev : Eventually (step1 (@Host.exe (maskOutsideHost h k len))) P
      ⟨s.base, @Host.addrOf (maskOutsideHost h k len) k⟩)
    (hdone : ∀ st : MachineState, P st → st.data.vregs = s.base.vregs →
      Eventually (armNeonStep h) post ⟨⟨st.data, s.hi⟩, st.pc⟩) :
    armNeonMach.Run h k s post := by
  rcases s with ⟨sb, shi⟩
  subst hlen
  have hinv : ∀ i, k ≤ i → i < k + c.length → ∀ d, h.prog[i]? = some d →
      DirPreserves (fun a b => b.vregs = a.vregs) d :=
    fun _ hi1 hi2 _ hd => nonNeonDir_preserves_vregs (hnon _ (mem_infix_of_range hc hi1 hi2 hd))
  have hns : ∀ i, k ≤ i → i < k + c.length → ∀ d, h.prog[i]? = some d →
      isArmWideSentinelDir d = false :=
    fun _ hi1 hi2 _ hd => hnsent _ (mem_infix_of_range hc hi1 hi2 hd)
  have hl := eventually_armNeon_maskOutsideHost_inv (h := h) (k := k) (len := c.length)
    (Inv := fun a b => b.vregs = a.vregs) (fun _ => rfl) (fun _ _ _ h1 h2 => h2.trans h1)
    hinv hns (hi := shi) hev
  rw [maskOutsideHost_addrOf] at hl
  refine eventually_trans _ _ _ _ hl ?_
  rintro ⟨⟨b', hi'⟩, pc'⟩ ⟨hp, rfl, hv⟩
  exact hdone ⟨b', pc'⟩ hp hv

/-! ## 3. Wide-Sentinel Single-Step Helper & Framing Helpers -/

private theorem armWideSentinelAt_append_zero (pre : List (Kraken.Sized Directive))
    (sd : Kraken.Sized Directive) (hpre : ∀ c ∈ pre, c.size = 0) :
    armWideSentinelAt (pre ++ [sd]) = armWideSentinelAt [sd] := by
  induction pre with
  | nil => rfl
  | cons c rest ih =>
    have hc0 : c.size = 0 := hpre c List.mem_cons_self
    simp only [List.cons_append, armWideSentinelAt, hc0, beq_self_eq_true, ↓reduceIte]
    exact ih fun x hx => hpre x (List.mem_cons_of_mem _ hx)

theorem armWideSentinel_run {h : Host} {k : Nat} (ws : ArmWideSentinel)
    {s : ArmNeonMData} {post : ArmNeonState → Prop}
    (hc : [.byteArray (encodeArmWideSentinel ws)].IsInfixAt h.prog k)
    (hstep : armWideStep ws s (@Host.addrOf h (k + 1)) (Eventually (armNeonStep h) post)) :
    armNeonMach.Run h k s post := by
  letI := h
  have hget : Host.prog[k]? = some (.byteArray (encodeArmWideSentinel ws)) := by
    simpa using List.isInfixAt_iff_getElem?.mp hc 0 (Nat.zero_lt_one)
  have hpos : 0 < (encodeArmWideSentinel ws).size := encodeArmWideSentinel_size_pos ws
  have hk_sz : Host.layout.size k = (encodeArmWideSentinel ws).size := by
    unfold Kraken.Layout.size; rw [hget]
  have hsd : Host.exe.program[k]? =
      some ⟨.byteArray (encodeArmWideSentinel ws), (encodeArmWideSentinel ws).size⟩ := by
    rw [Host.exe_getElem?, hget, hk_sz]; rfl
  obtain ⟨pre, hat, hpre⟩ := Host.directivesAtAddress_addrOf hsd hpos
  have hsent : armWideSentinelAt (Host.exe.directivesAtAddress (Host.addrOf k)) =
      some (ws, (encodeArmWideSentinel ws).size) := by
    rw [hat, armWideSentinelAt_append_zero pre _ hpre]
    dsimp only [armWideSentinelAt]
    have hnz : ((encodeArmWideSentinel ws).size == 0) = false :=
      beq_eq_false_iff_ne.mpr (Nat.ne_of_gt hpos)
    rw [hnz]; simp only [Bool.false_eq_true, ↓reduceIte, decodeArmWideSentinel_encode,
      Option.map_some]
  refine Eventually.step ({ data := s, pc := Host.addrOf k } : ArmNeonState)
    (Eventually (armNeonStep h) post) ?_ (fun _ hev => hev)
  dsimp only [armNeonStep]
  rw [hsent]
  dsimp only
  have hsucc :
      Host.addrOf k + Int64.ofNat (encodeArmWideSentinel ws).size = Host.addrOf (k + 1) := by
    rw [← hk_sz]; exact (Host.addrOf_succ hget).symm
  rwa [hsucc]

/-- Vector register write helper preserving `regs`, `status`, and `dmem`. -/
abbrev wrV (s : MachineData) (d : VReg) (v : BitVec 128) : MachineData :=
  { s with vregs := s.vregs.set128 d v }

theorem bv_append_setWidth_le {m n k : Nat} (hk : k ≤ n) (hi : BitVec m) (lo : BitVec n) :
    (hi ++ lo).setWidth k = lo.setWidth k := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi'
  simp [BitVec.getLsbD_append, show (i : Nat) < n by omega, show (i : Nat) < k from hi']

theorem armNeonFrame_upd_base {s : ArmNeonMData} {b' : MachineData}
    {gClob : List Reg} {vClob : List VReg} {fClob : FlagMask}
    (hg : ∀ r, r ∉ gClob → get b' r = get s.base r)
    (hv : ∀ vr, vr ∉ vClob → b'.vregs.get128 vr = s.base.vregs.get128 vr)
    (hst : b'.status = s.base.status) :
    armNeonMach.Frame armCondReads s ⟨b', s.hi⟩ gClob vClob fClob :=
  ⟨hg, fun vr hvr => by simp [hv vr hvr], fun _ _ => by simp [hst]⟩

/-- Shared single-step frame invariant for NEON ops writing only `armScratch`, `vd`, and
`armVecScratch` while preserving `dmem` and `status`. -/
def ArmVecStepFrame (vd : VReg) (s s' : MachineData) : Prop :=
  s'.dmem = s.dmem ∧ s'.status = s.status ∧
  (∀ r, r ∉ armScratch → get s' r = get s r) ∧
  (∀ vr, vr ≠ vd → vr ∉ armVecScratch → s'.vregs.get128 vr = s.vregs.get128 vr)

theorem ArmVecStepFrame.refl (vd : VReg) (s : MachineData) : ArmVecStepFrame vd s s :=
  ⟨rfl, rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

theorem ArmVecStepFrame.trans {vd : VReg} {s₁ s₂ s₃ : MachineData}
    (h1 : ArmVecStepFrame vd s₁ s₂) (h2 : ArmVecStepFrame vd s₂ s₃) :
    ArmVecStepFrame vd s₁ s₃ :=
  ⟨h2.1.trans h1.1, h2.2.1.trans h1.2.1,
   fun r hr => (h2.2.2.1 r hr).trans (h1.2.2.1 r hr),
   fun vr h1d h2s => (h2.2.2.2 vr h1d h2s).trans (h1.2.2.2 vr h1d h2s)⟩

theorem ArmVecStepFrame.of_wr_x16 (vd : VReg) (s : MachineData) (v : BitVec 64) :
    ArmVecStepFrame vd s (wr s .X16 v) :=
  ⟨rfl, rfl,
   fun r hr => get_wr_of_ne s .X16 v r (ne_of_not_mem_armScratch hr).1,
   fun _ _ _ => rfl⟩

theorem ArmVecStepFrame.of_wrV (vd d : VReg) (s : MachineData) (v : BitVec 128)
    (hd : d = vd ∨ d ∈ armVecScratch) :
    ArmVecStepFrame vd s (wrV s d v) :=
  ⟨rfl, rfl, fun _ _ => rfl, fun vr h1 h2 => by
    have hne : d ≠ vr := by rcases hd with rfl | hm <;> intro e <;> subst e <;> contradiction
    exact RegVs.get128_set128_of_ne _ _ _ _ hne⟩

theorem ArmVecStepFrame.toFrame {vd : VReg} {s : ArmNeonMData} {b' : MachineData}
    (h : ArmVecStepFrame vd s.base b') :
    armNeonMach.Frame armCondReads s ⟨b', s.hi⟩ armScratch (vd :: armVecScratch) FlagMask.none :=
  armNeonFrame_upd_base h.2.2.1
    (fun vr hvr => by
      rw [List.mem_cons, not_or] at hvr
      exact h.2.2.2 vr hvr.1 hvr.2)
    h.2.1

/-! ## 4. `array64` / `bytes64` / `Int.toBytes` Bridges -/

theorem array64_eq_bytes64 (a : BitVec 64) (xs : List (BitVec 64)) (h : 8 * xs.length ≤ 2 ^ 64) :
    array64 a xs = Eq ((bytes64 xs).At a) := by
  induction xs generalizing a with
  | nil => rw [array64_nil, bytes64, List.flatMap_nil]; exact eq_nil_At a
  | cons x xs ih =>
    have hl : (Int.toBytes 8 x.toInt).length + (bytes64 xs).length ≤ 2 ^ 64 := by
      simp only [Int.toBytes_length, bytes64_length] at *; simp at h; omega
    rw [array64_cons, ih (a + 8) (by simp at h; omega),
      show bytes64 (x :: xs) = Int.toBytes 8 x.toInt ++ bytes64 xs from rfl]
    show (Eq ((Int.toBytes 8 x.toInt).At a) ⋆ Eq ((bytes64 xs).At (a + BitVec.ofNat 64 8))) = _
    rw [Mem.At_append_sep _ _ a hl, Int.toBytes_length]

private theorem toBytes_append_nat (a b n : Nat) :
    Int.toBytes (a + b) (n : Int) =
      Int.toBytes a (n : Int) ++ Int.toBytes b ((n / 256 ^ a : Nat) : Int) := by
  induction a generalizing n with
  | zero => simp [Int.toBytes]
  | succ a ih =>
    rw [Nat.succ_add, Int.toBytes, Int.toBytes, List.cons_append]
    congr 1
    rw [show (n : Int) / 256 = ((n / 256 : Nat) : Int) by omega, ih (n / 256), Nat.pow_succ,
      Nat.mul_comm (256 ^ a) 256, ← Nat.div_div_eq_div_mul]

private theorem toBytes_bitvec_eq_toNat {m n : Nat} (h : m = 8 * n) (x : BitVec m) :
    Int.toBytes n x.toInt = Int.toBytes n (x.toNat : Int) := by
  rw [← Int.toBytes_emod, ← Int.toBytes_emod (x := (x.toNat : Int)), Int.take, Int.take, ← h]
  congr 1
  rw [BitVec.toInt_eq_msb_cond]
  have hlt : (x.toNat : Int) < 2 ^ m := by exact_mod_cast x.isLt
  have hnn : (0 : Int) ≤ x.toNat := Int.natCast_nonneg _
  cases x.msb
  · simp [Int.emod_eq_of_lt hnn hlt]
  · simp only [↓reduceIte, Int.natCast_pow, Int.cast_ofNat_Int]
    rw [Int.sub_emod_right, Int.emod_eq_of_lt hnn hlt]

private theorem toBytes_extract_step {m : Nat} (k : Nat) (hk : 64 + 8 * k = m) (v : BitVec m) :
    Int.toBytes (8 + k) (v.toNat : Int) =
      Int.toBytes 8 (v.extractLsb' 0 64).toInt ++
        Int.toBytes k ((v.extractLsb' 64 (8 * k)).toNat : Int) := by
  rw [toBytes_append_nat 8 k v.toNat, toBytes_bitvec_eq_toNat (n := 8) rfl]
  have hlo : Int.toBytes 8 ((v.extractLsb' 0 64).toNat : Int) = Int.toBytes 8 (v.toNat : Int) := by
    rw [← Int.toBytes_emod, ← Int.toBytes_emod (x := (v.toNat : Int)), Int.take, Int.take]
    congr 1
    simp only [BitVec.extractLsb', BitVec.toNat_ofNat, Nat.shiftRight_zero,
      show (8 * 8 : Nat) = 64 from rfl]
    exact_mod_cast Nat.mod_eq_of_lt (Nat.mod_lt v.toNat (by decide : 0 < 2 ^ 64))
  have hhi : v.toNat / 256 ^ 8 = (v.extractLsb' 64 (8 * k)).toNat := by
    rw [show (256 : Nat) ^ 8 = 2 ^ 64 by decide, BitVec.extractLsb', BitVec.toNat_ofNat,
      Nat.shiftRight_eq_div_pow]
    symm; apply Nat.mod_eq_of_lt
    have hv : v.toNat < 2 ^ m := v.isLt
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← Nat.pow_add, Nat.add_comm (8 * k) 64, hk]
    exact hv
  rw [hlo, hhi]

private theorem toBytes_bitvec64_split {m k : Nat} (h : 64 + 8 * k = m) (v : BitVec m) :
    Int.toBytes (8 + k) v.toInt =
      Int.toBytes 8 (v.extractLsb' 0 64).toInt ++
        Int.toBytes k (v.extractLsb' 64 (8 * k)).toInt := by
  rw [toBytes_bitvec_eq_toNat (m := m) (n := 8 + k) (by omega) v,
    toBytes_extract_step k h v, toBytes_bitvec_eq_toNat (m := 8 * k) (n := k) rfl]

private def extract64List (bv : BitVec 512) (off : Nat) : Nat → List (BitVec 64)
  | 0 => []
  | k + 1 => bv.extractLsb' off 64 :: extract64List bv (off + 64) k

private theorem extract64_zero {w : Nat} (bv : BitVec w) (off len : Nat) (hlen : 64 ≤ len) :
    (bv.extractLsb' off len).extractLsb' 0 64 = bv.extractLsb' off 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [show (i : Nat) < 64 from hi, show (i : Nat) < len by omega]

private theorem extract64_step_toInt {w : Nat} (bv : BitVec w) (off lo m1 m2 m3 : Nat)
    (hm1 : m1 = m2) (hm3 : m3 = lo + m2) :
    ((bv.extractLsb' off m3).extractLsb' lo m1).toInt =
      (bv.extractLsb' (off + lo) m2).toInt := by
  subst m1; subst m3
  congr 1; apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [show (i : Nat) < m2 from hi, Nat.add_assoc]

private theorem bytes64_extract64List (bv : BitVec 512) :
    ∀ (k off : Nat), off + 64 * k ≤ 512 →
      bytes64 (extract64List bv off k) = Int.toBytes (8 * k) (bv.extractLsb' off (64 * k)).toInt
  | 0, _, _ => rfl
  | k + 1, off, _ => by
    dsimp only [extract64List]
    rw [show bytes64 (bv.extractLsb' off 64 :: extract64List bv (off + 64) k) =
        Int.toBytes 8 (bv.extractLsb' off 64).toInt ++ bytes64 (extract64List bv (off + 64) k)
        from rfl,
      bytes64_extract64List bv k (off + 64) (by omega),
      show 8 * (k + 1) = 8 + 8 * k from by omega,
      toBytes_bitvec64_split (m := 64 * (k + 1)) (k := 8 * k) (by omega)
        (bv.extractLsb' off (64 * (k + 1))),
      extract64_zero bv off (64 * (k + 1)) (by omega),
      extract64_step_toInt bv off 64 (8 * (8 * k)) (64 * k) (64 * (k + 1)) (by omega) (by omega)]

theorem bytes64_unpackSlotWords (w : SlotWidth) (bv : BitVec 512) :
    bytes64 (unpackSlotWords w bv) =
      Int.toBytes (8 * w.slots) (bv.setWidth (64 * w.slots)).toInt := by
  have hlist : unpackSlotWords w bv = extract64List bv 0 w.slots := by cases w <;> rfl
  have hex : bv.extractLsb' 0 (64 * w.slots) = bv.setWidth (64 * w.slots) := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [show (i : Nat) < 64 * w.slots from hi]
  rw [hlist, bytes64_extract64List bv w.slots 0 (by have := w.slots_le_eight; omega), hex]

/-! ## 5. Single-Instruction NEON Helpers & Non-Op `VecTarget` Specifications -/

theorem armNeon_orr_fallsTo (vd vn vm : VReg) (s : MachineData) :
    armDirFallsTo (armNeonD (.VBIT2 .orr vd vn vm)) s
      (· = wrV s vd (s.vregs.get128 vn ||| s.vregs.get128 vm)) := by
  intro _ p next jmp P hk
  dsimp only [armDirFallsTo, armNeonD, armNeonI, Directive.interp, Instr.interp, Effects.All,
    Operation.interp, NeonOp.interp]
  exact hk _ rfl

theorem armNeon_fmovDX_fallsTo (vd : VReg) (x : XReg) (s : MachineData) :
    armDirFallsTo (armNeonD (.FMOV_D_X vd (zr x .W64))) s
      (· = wrV s vd ((s.regs.getXReg x).toBitVec.setWidth 128)) := by
  intro _ p next jmp P hk
  dsimp only [armDirFallsTo, armNeonD, armNeonI, Directive.interp, Instr.interp, Effects.All,
    Operation.interp, NeonOp.interp]
  simp only [Reg64s.getRegOrZr_reg64]
  exact hk _ rfl

theorem armNeon_insD1X_fallsTo (vd : VReg) (x : XReg) (s : MachineData) :
    armDirFallsTo (armNeonD (.INS_D1_X vd (zr x .W64))) s
      (· = wrV s vd ((s.regs.getXReg x).toBitVec ++ (s.vregs.get128 vd).extractLsb' 0 64)) := by
  intro _ p next jmp P hk
  dsimp only [armDirFallsTo, armNeonD, armNeonI, Directive.interp, Instr.interp, Effects.All,
    Operation.interp, NeonOp.interp]
  simp only [Reg64s.getRegOrZr_reg64, BitVec.take]
  exact hk _ rfl

theorem armVmovi64_wp [Host] (vd : VReg) (lo : BitVec 64) (s : MachineData) :
    _root_.Program.wp (emitClean (armVmovi64Ins vd lo))
      (fun s' => ArmVecStepFrame vd s s' ∧
        (s'.vregs.get128 vd) = lo.setWidth 128)
      (fun _ _ => False) s := by
  dsimp only [armVmovi64Ins]
  rw [emitClean_append, emitClean_cons, emitClean_nil]
  refine armWp_append (armMovImm_wp .X16 lo s) ?_
  rintro s1 rfl
  refine armWp_mono (armDirFallsTo_wp (armNeon_fmovDX_fallsTo vd .X16 _)) ?_
  rintro s2 rfl
  refine ⟨(ArmVecStepFrame.of_wr_x16 vd s lo).trans
    (ArmVecStepFrame.of_wrV vd vd _ _ (Or.inl rfl)), ?_⟩
  simp [RegVs.get128_set128_same]

theorem armVmovi128_wp [Host] (vd : VReg) (c : BitVec 128) (s : MachineData) :
    _root_.Program.wp (emitClean (armVmovi128Ins vd c))
      (fun s' => ArmVecStepFrame vd s s' ∧ s'.vregs.get128 vd = c)
      (fun _ _ => False) s := by
  have hsplit : c.extractLsb' 64 64 ++ c.extractLsb' 0 64 = c := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
    by_cases h64 : i < 64
    · simp [h64, show i < 128 from hi]
    · simp [h64, show i - 64 < 64 by omega, show 64 + (i - 64) = i by omega]
  have hzero : c.extractLsb' 64 64 = 0#64 → (c.extractLsb' 0 64).setWidth 128 = c := by
    intro hz
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_setWidth, show i < 128 from hi, decide_true, Bool.true_and,
      BitVec.getLsbD_extractLsb', Nat.zero_add]
    by_cases h64 : i < 64
    · simp only [h64, decide_true, Bool.true_and]
    · simp only [h64, decide_false, Bool.false_and]
      have hbit := congrArg (fun bv => bv.getLsbD (i - 64)) hz
      simp only [BitVec.getLsbD_extractLsb', show i - 64 < 64 by omega, decide_true, Bool.true_and,
        show 64 + (i - 64) = i by omega, BitVec.getLsbD_zero] at hbit
      exact hbit.symm
  have hlo64 : ((c.extractLsb' 0 64).setWidth 128).extractLsb' 0 64 = c.extractLsb' 0 64 := by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp [show (i : Nat) < 64 from hi, show (i : Nat) < 128 by omega]
  dsimp only [armVmovi128Ins]
  by_cases hz : (c.extractLsb' 64 64 == 0#64) = true
  · simp only [hz, ↓reduceIte, emitClean_append, emitClean_cons, emitClean_nil]
    refine armWp_append (armMovImm_wp .X16 (c.extractLsb' 0 64) s) ?_
    rintro s1 rfl
    refine armWp_mono (armDirFallsTo_wp (armNeon_fmovDX_fallsTo vd .X16 _)) ?_
    rintro s2 rfl
    refine ⟨(ArmVecStepFrame.of_wr_x16 vd s _).trans
      (ArmVecStepFrame.of_wrV vd vd _ _ (Or.inl rfl)), ?_⟩
    simp [RegVs.get128_set128_same, hzero (beq_iff_eq.mp hz)]
  · have hzf : (c.extractLsb' 64 64 == 0#64) = false := Bool.eq_false_iff.mpr hz
    simp only [hzf, Bool.false_eq_true, ↓reduceIte]
    by_cases heq : (c.extractLsb' 64 64 == c.extractLsb' 0 64) = true
    · simp only [heq, ↓reduceIte, emitClean_append, emitClean_cons, emitClean_nil]
      refine armWp_append (armMovImm_wp .X16 (c.extractLsb' 0 64) s) ?_
      rintro s1 rfl
      refine arm_wp_step_dir (armNeon_fmovDX_fallsTo vd .X16 _) ?_
      rintro s2 rfl
      refine armWp_mono (armDirFallsTo_wp (armNeon_insD1X_fallsTo vd .X16 _)) ?_
      rintro s3 rfl
      refine ⟨((ArmVecStepFrame.of_wr_x16 vd s _).trans
        (ArmVecStepFrame.of_wrV vd vd _ _ (Or.inl rfl))).trans
        (ArmVecStepFrame.of_wrV vd vd _ _ (Or.inl rfl)), ?_⟩
      simp only [RegVs.get128_set128_same, Reg64s.getXReg_setXReg_same,
        UInt64.toBitVec_ofBitVec, hlo64]
      rw [show c.extractLsb' 0 64 ++ c.extractLsb' 0 64 =
        c.extractLsb' 64 64 ++ c.extractLsb' 0 64 by rw [beq_iff_eq.mp heq], hsplit]
    · have heqf : (c.extractLsb' 64 64 == c.extractLsb' 0 64) = false := Bool.eq_false_iff.mpr heq
      simp only [heqf, Bool.false_eq_true, ↓reduceIte, emitClean_append, emitClean_cons,
        emitClean_nil, List.append_assoc, List.singleton_append]
      refine armWp_append (armMovImm_wp .X16 (c.extractLsb' 0 64) s) ?_
      rintro s1 rfl
      refine arm_wp_step_dir (armNeon_fmovDX_fallsTo vd .X16 _) ?_
      rintro s2 rfl
      refine armWp_append (armMovImm_wp .X16 (c.extractLsb' 64 64) _) ?_
      rintro s3 rfl
      refine armWp_mono (armDirFallsTo_wp (armNeon_insD1X_fallsTo vd .X16 _)) ?_
      rintro s4 rfl
      refine ⟨(((ArmVecStepFrame.of_wr_x16 vd s _).trans
        (ArmVecStepFrame.of_wrV vd vd _ _ (Or.inl rfl))).trans
        (ArmVecStepFrame.of_wr_x16 vd _ _)).trans
        (ArmVecStepFrame.of_wrV vd vd _ _ (Or.inl rfl)), ?_⟩
      simp only [RegVs.get128_set128_same, Reg64s.getXReg_setXReg_same,
        UInt64.toBitVec_ofBitVec, hlo64, hsplit]

theorem armVmov_spec {h : Host} {k : Nat} {w : SlotWidth} {vd vs : VReg} {s : ArmNeonMData}
    {post : ArmNeonState → Prop} :
    armNeonMach.FallsTo armCondReads h k (armVmov w vd vs) [] [vd] FlagMask.none s
      (fun s' => (armNeonMach.getVec s' vd).setWidth w.bits =
          (armNeonMach.getVec s vs).setWidth w.bits ∧
        armNeonMach.mem s' = armNeonMach.mem s) post := by
  cases w with
  | w64 | w128 =>
    refine armNeonFallsTo_of_wp (emitClean_noWideSentinel _) (by
      intro _
      refine armWp_mono (armDirFallsTo_wp (armNeon_orr_fallsTo vd vs vs s.base)) ?_
      rintro s' rfl
      refine ⟨⟨?_, rfl⟩, armNeonFrame_upd_base (fun _ _ => rfl)
        (fun vr hvr => RegVs.get128_set128_of_ne _ _ _ _ fun e => hvr (e ▸ List.mem_cons_self))
        rfl⟩
      dsimp only [armNeonMach]
      rw [bv_append_setWidth_le (by decide), bv_append_setWidth_le (by decide)]
      simp [RegVs.get128_set128_same, BitVec.or_self])
  | w256 | w512 =>
    intro hc hk
    refine armWideSentinel_run (.vmov vd vs) hc ?_
    dsimp only [armWideStep]
    refine hk _ ⟨?_, rfl⟩ ⟨fun _ _ => rfl, fun vr hvr => ?_, fun _ _ => rfl⟩
    · simp [RegVs.get128_set128_same]
    · have hne : vd ≠ vr := fun e => hvr (e ▸ List.mem_cons_self)
      simp [Ne.symm hne, RegVs.get128_set128_of_ne _ _ _ _ hne]

theorem armVmovi_spec {h : Host} {k : Nat} {w : SlotWidth} {vd : VReg} {c : BitVec 512}
    {code : List Directive} {s : ArmNeonMData} {post : ArmNeonState → Prop}
    (hcode : armVmovi w vd c = some code) (_hvd : vd ∉ armVecScratch) :
    armNeonMach.FallsTo armCondReads h k code armScratch (vd :: armVecScratch) FlagMask.none s
      (fun s' => (armNeonMach.getVec s' vd).setWidth w.bits = c.setWidth w.bits ∧
        armNeonMach.mem s' = armNeonMach.mem s) post := by
  obtain ⟨ci, hci, rfl⟩ := emitCleanOpt_eq_some.mp hcode
  cases w with
  | w64 =>
    simp only [armVmoviIns, Option.some.injEq] at hci; subst hci
    refine armNeonFallsTo_of_wp (emitClean_noWideSentinel _) (by
      intro _
      refine armWp_mono (armVmovi64_wp vd (c.extractLsb' 0 64) s.base) ?_
      rintro s' ⟨hfr, hvd⟩
      refine ⟨⟨?_, hfr.1⟩, hfr.toFrame⟩
      dsimp only [armNeonMach]; rw [bv_append_setWidth_le (by decide), hvd]
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [show (i : Nat) < 64 from hi])
  | w128 =>
    simp only [armVmoviIns, Option.some.injEq] at hci; subst hci
    refine armNeonFallsTo_of_wp (emitClean_noWideSentinel _) (by
      intro _
      refine armWp_mono (armVmovi128_wp vd (c.extractLsb' 0 128) s.base) ?_
      rintro s' ⟨hfr, hvd⟩
      refine ⟨⟨?_, hfr.1⟩, hfr.toFrame⟩
      dsimp only [armNeonMach]; rw [bv_append_setWidth_le (by decide), hvd]
      apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [show (i : Nat) < 128 from hi])
  | w256 | w512 => simp [armVmoviIns] at hci

private theorem sp_mod16_eq_zero {s : MachineData} (hsp : s.regs.SP.toNat % 16 = 0) :
    s.regs.SP.toBitVec % 16#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, show (16#64 : BitVec 64).toNat = 16 from rfl,
    show (0#64 : BitVec 64).toNat = 0 from rfl]
  exact hsp

private theorem addr_checkSP_ok {addr : AddrExpr} {s : MachineData} {k : Unit → Effects}
    {P : MachineState → Prop} (hsp : addr.base = .low .SP .W64 → s.regs.SP.toNat % 16 = 0) :
    (addr.checkSPAlignment s k).All P ↔ (k ()).All P := by
  rcases addr with ⟨b, off⟩
  cases b with | low x =>
  cases x with
  | reg _ => rfl
  | SP =>
    have h0 := sp_mod16_eq_zero (hsp rfl)
    simp [AddrExpr.checkSPAlignment, Reg64s.getRegOrSp_sp64, h0]

private theorem unscaled_checkSP_ok {u : UnscaledAddrExpr} {s : MachineData} {k : Unit → Effects}
    {P : MachineState → Prop} (hsp : u.base = .low .SP .W64 → s.regs.SP.toNat % 16 = 0) :
    (u.checkSPAlignment s k).All P ↔ (k ()).All P := by
  rcases u with ⟨b, imm⟩
  cases b with | low x =>
  cases x with
  | reg _ => rfl
  | SP =>
    have h0 := sp_mod16_eq_zero (hsp rfl)
    simp [UnscaledAddrExpr.checkSPAlignment, Reg64s.getRegOrSp_sp64, h0]

private theorem armVstr_fallsTo (w : VecMemW) (vs : VReg) (addr : AddrExpr) (a : BitVec 64)
    (s : MachineData)
    (hsp : addr.base = .low .SP .W64 → s.regs.SP.toNat % 16 = 0)
    (haddr : ∀ [Labels] p, addr.eval s p = (a, s))
    (hload : ∃ iv, Mem.loadInt s.dmem a (match w with | .w64 => 8 | .w128 => 16) = some iv) :
    armDirFallsTo (armNeonD (.VSTR w vs addr)) s
      (fun s' => s' = { s with
        dmem := Mem.storeInt s.dmem a (match w with | .w64 => 8 | .w128 => 16)
          (match w with
           | .w64 => ((s.vregs.get128 vs).take 64).toInt
           | .w128 => (s.vregs.get128 vs).toInt) }) := by
  obtain ⟨iv, hiv⟩ := hload
  intro _ p next jmp P hk
  cases w <;> (
    dsimp only [Directive.interp, Instr.interp, Effects.All, Operation.interp, NeonOp.interp,
      AddrExpr.interpStore]
    rw [addr_checkSP_ok hsp, haddr p]
    simp only [MachineData.store, Effects.All, MemWidth.bytes, hiv]
    exact hk _ rfl)

private theorem armVstur_fallsTo (w : VecMemW) (vs : VReg) (u : UnscaledAddrExpr) (a : BitVec 64)
    (s : MachineData)
    (hsp : u.base = .low .SP .W64 → s.regs.SP.toNat % 16 = 0)
    (haddr : ∀ [Labels] p, u.eval s p = a)
    (hload : ∃ iv, Mem.loadInt s.dmem a (match w with | .w64 => 8 | .w128 => 16) = some iv) :
    armDirFallsTo (armNeonD (.VSTUR w vs u)) s
      (fun s' => s' = { s with
        dmem := Mem.storeInt s.dmem a (match w with | .w64 => 8 | .w128 => 16)
          (match w with
           | .w64 => ((s.vregs.get128 vs).take 64).toInt
           | .w128 => (s.vregs.get128 vs).toInt) }) := by
  obtain ⟨iv, hiv⟩ := hload
  intro _ p next jmp P hk
  cases w <;> (
    dsimp only [Directive.interp, Instr.interp, Effects.All, Operation.interp, NeonOp.interp,
      UnscaledAddrExpr.interpStore]
    rw [unscaled_checkSP_ok hsp, haddr p]
    simp only [MachineData.store, Effects.All, MemWidth.bytes, hiv]
    exact hk _ rfl)

private theorem armVldr_fallsTo (w : VecMemW) (vd : VReg) (addr : AddrExpr) (a : BitVec 64)
    (iv : Int) (s : MachineData)
    (hsp : addr.base = .low .SP .W64 → s.regs.SP.toNat % 16 = 0)
    (haddr : ∀ [Labels] p, addr.eval s p = (a, s))
    (hload : Mem.loadInt s.dmem a (match w with | .w64 => 8 | .w128 => 16) = some iv) :
    armDirFallsTo (armNeonD (.VLDR w vd addr)) s
      (fun s' => s' = wrV s vd
        (match w with
         | .w64 => (BitVec.ofInt 64 iv).setWidth 128
         | .w128 => BitVec.ofInt 128 iv)) := by
  intro _ p next jmp P hk
  cases w <;> (
    dsimp only [Directive.interp, Instr.interp, Effects.All, Operation.interp, NeonOp.interp,
      AddrExpr.interpLoad]
    rw [addr_checkSP_ok hsp, haddr p]
    simp only [MachineData.load, Effects.All, MemWidth.bytes, hload]
    exact hk _ rfl)

private theorem armVldur_fallsTo (w : VecMemW) (vd : VReg) (u : UnscaledAddrExpr) (a : BitVec 64)
    (iv : Int) (s : MachineData)
    (hsp : u.base = .low .SP .W64 → s.regs.SP.toNat % 16 = 0)
    (haddr : ∀ [Labels] p, u.eval s p = a)
    (hload : Mem.loadInt s.dmem a (match w with | .w64 => 8 | .w128 => 16) = some iv) :
    armDirFallsTo (armNeonD (.VLDUR w vd u)) s
      (fun s' => s' = wrV s vd
        (match w with
         | .w64 => (BitVec.ofInt 64 iv).setWidth 128
         | .w128 => BitVec.ofInt 128 iv)) := by
  intro _ p next jmp P hk
  cases w <;> (
    dsimp only [Directive.interp, Instr.interp, Effects.All, Operation.interp, NeonOp.interp,
      UnscaledAddrExpr.interpLoad]
    rw [unscaled_checkSP_ok hsp, haddr p]
    simp only [MachineData.load, Effects.All, MemWidth.bytes, hload]
    exact hk _ rfl)

private theorem atOff_sp_eval [Labels] (s : MachineData) (o : Nat) (ho : o < 2 ^ 63)
    (p : Std.Rco Int64) :
    (atOff .SP o).eval s p = (s.regs.SP.toBitVec + BitVec.ofNat 64 o, s) := by
  simp only [AddrExpr.eval, ConstExpr.interp!, Reg64s.getRegOrSp_sp64, BitVec.signed,
    BitVec.ofInt_add, BitVec.ofInt_toInt, Int64.toInt_ofNat_of_lt ho, BitVec.ofInt_natCast]

private theorem unscaled_sp_eval [Labels] (s : MachineData) (o : Nat) (ho : o < 2 ^ 63)
    (p : Std.Rco Int64) :
    ({ base := .low .SP .W64, imm := .int64 (Int64.ofNat o) } : UnscaledAddrExpr).eval s p =
      s.regs.SP.toBitVec + BitVec.ofNat 64 o := by
  simp only [UnscaledAddrExpr.eval, ConstExpr.interp!, Reg64s.getRegOrSp_sp64, BitVec.signed,
    BitVec.ofInt_add, BitVec.ofInt_toInt, Int64.toInt_ofNat_of_lt ho, BitVec.ofInt_natCast]

private theorem armUnscaledAddr_base {scale : Nat} {addr : AddrExpr}
    {u : UnscaledAddrExpr} (hu : armUnscaledAddr? scale addr = some u) :
    u.base = addr.base := by
  rcases addr with ⟨base, off⟩
  cases off with
  | reg _ => simp [armUnscaledAddr?] at hu
  | imm ia =>
    rcases ia with ⟨imm, idx⟩
    cases imm with
    | int64 disp =>
      cases idx with
      | some _ => simp [armUnscaledAddr?] at hu
      | none =>
        dsimp only [armUnscaledAddr?] at hu
        split at hu
        · injection hu with hu; subst hu; rfl
        · cases hu
    | _ => simp [armUnscaledAddr?] at hu

private theorem armUnscaledAddr_eval [Labels] {scale : Nat} {addr : AddrExpr}
    {u : UnscaledAddrExpr} (hu : armUnscaledAddr? scale addr = some u) (s : MachineData)
    (p : Std.Rco Int64) :
    u.eval s p = (addr.eval s p).1 := by
  rcases addr with ⟨base, off⟩
  cases off with
  | reg _ => simp [armUnscaledAddr?] at hu
  | imm ia =>
    rcases ia with ⟨imm, idx⟩
    cases imm with
    | int64 disp =>
      cases idx with
      | some _ => simp [armUnscaledAddr?] at hu
      | none =>
        dsimp only [armUnscaledAddr?] at hu
        split at hu
        · injection hu with hu; subst hu; rfl
        · cases hu
    | _ => simp [armUnscaledAddr?] at hu

private theorem take64_eq_setWidth (x : BitVec 128) : x.take 64 = x.setWidth 64 := by
  apply BitVec.eq_of_getLsbD_eq; intro i hi; simp [BitVec.take, show (i : Nat) < 64 from hi]

theorem armVslotSt_spec {h : Host} {k : Nat} {w : SlotWidth} {i : Nat} {vr : VReg}
    {s : ArmNeonMData} {G : Mem 64 → Prop} {post : ArmNeonState → Prop}
    (_hvr : vr ∉ armVecScratch) (hsp : armNeonFramePreds.spOk (armNeonMach.getGpr s armFrame.sp))
    (hmem : armNeonMach.mem s =⋆
      region (armNeonMach.getGpr s armFrame.sp + BitVec.ofNat 64 (8 * i)) (8 * w.slots) ⋆ G) :
    armNeonMach.FallsTo armCondReads h k (armVslotSt w i vr) armScratch armVecScratch
      FlagMask.none s
      (fun s' => armNeonMach.mem s' =⋆
        array64 (armNeonMach.getGpr s armFrame.sp + BitVec.ofNat 64 (8 * i))
          (unpackSlotWords w (armNeonMach.getVec s vr)) ⋆ G) post := by
  let a := s.base.regs.SP.toBitVec + BitVec.ofNat 64 (8 * i)
  have hsp' : s.base.regs.SP.toNat % 16 = 0 := hsp
  obtain ⟨bs, hbs_len, hbs_mem⟩ := region_sep_elim hmem
  have hslots_le : 8 * w.slots ≤ 2 ^ 64 := by have := w.slots_le_eight; omega
  have hload : Mem.loadInt s.base.dmem a (8 * w.slots) = some (Int.ofBytes bs) :=
    Mem.loadInt_sep bs a (8 * w.slots) G s.base.dmem hbs_mem hbs_len hslots_le
  have harr : array64 a (unpackSlotWords w (armNeonMach.getVec s vr)) =
      Eq ((Int.toBytes (8 * w.slots)
        ((armNeonMach.getVec s vr).setWidth (64 * w.slots)).toInt).At a) := by
    rw [array64_eq_bytes64 a _ (by rw [unpackSlotWords_length]; exact hslots_le),
      bytes64_unpackSlotWords]
  have hstoreSep : ∀ v : BitVec (64 * w.slots),
      v = (armNeonMach.getVec s vr).setWidth (64 * w.slots) →
      (array64 a (unpackSlotWords w (armNeonMach.getVec s vr)) ⋆ G)
        (Mem.storeInt s.base.dmem a (8 * w.slots) v.toInt) := by
    intro v hv; rw [harr, hv]
    exact Mem.storeInt_sep a (8 * w.slots) bs G s.base.dmem ⟨hbs_mem, hbs_len⟩ _
  cases w with
  | w64 =>
    have hv64 : (s.base.vregs.get128 vr).take 64 = (armNeonMach.getVec s vr).setWidth 64 := by
      rw [take64_eq_setWidth]; exact (bv_append_setWidth_le (by decide) _ _).symm
    refine armNeonFallsTo_of_wp (emitClean_noWideSentinel _) (by
      intro _
      dsimp only [armVslotSt, armVslotSt128Ins]
      split
      · rename_i hlt
        have hlt' : 8 * i < 32768 := Nat.blt_eq.mp hlt
        simp only [emitClean_cons, emitClean_nil]
        refine armWp_mono (armDirFallsTo_wp (armVstr_fallsTo .w64 vr (atOff .SP (8 * i)) a s.base
          (fun _ => hsp') (fun {_} p => atOff_sp_eval s.base (8 * i) (by omega) p) ⟨_, hload⟩)) ?_
        rintro s' rfl
        exact ⟨hstoreSep _ hv64, armNeonFrame_upd_base (fun _ _ => rfl) (fun _ _ => rfl) rfl⟩
      · simp only [emitClean_append, emitClean_cons, emitClean_nil]
        refine armWp_append (armMovImm_wp .X16 (BitVec.ofNat 64 (8 * i)) s.base) ?_
        rintro s1 rfl
        refine armWp_mono (armDirFallsTo_wp (armVstr_fallsTo .w64 vr (armAtSpIdx .X16) a
          (wr s.base .X16 (BitVec.ofNat 64 (8 * i)))
          (fun _ => by simpa [Reg64s.SP_setXReg] using hsp')
          (fun {_} p => by
            rw [armAtSpIdx_eval, Reg64s.SP_setXReg, Reg64s.getXReg_setXReg_same,
              UInt64.toBitVec_ofBitVec])
          ⟨_, hload⟩)) ?_
        rintro s2 rfl
        exact ⟨hstoreSep _ hv64,
          armNeonFrame_upd_base
            (fun r hr => get_wr_of_ne s.base .X16 _ r (ne_of_not_mem_armScratch hr).1)
            (fun _ _ => rfl) rfl⟩)
  | w128 =>
    have hv128 : s.base.vregs.get128 vr = (armNeonMach.getVec s vr).setWidth 128 := by
      dsimp only [armNeonMach]
      rw [bv_append_setWidth_le (by decide), BitVec.setWidth_eq]
    refine armNeonFallsTo_of_wp (emitClean_noWideSentinel _) (by
      intro _
      dsimp only [armVslotSt, armVslotSt128Ins]
      split
      · rename_i hlt
        have hlt' : 8 * i < 65536 := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp hlt).2
        simp only [emitClean_cons, emitClean_nil]
        refine armWp_mono (armDirFallsTo_wp (armVstr_fallsTo .w128 vr (atOff .SP (8 * i)) a s.base
          (fun _ => hsp') (fun {_} p => atOff_sp_eval s.base (8 * i) (by omega) p) ⟨_, hload⟩)) ?_
        rintro s' rfl
        exact ⟨hstoreSep _ hv128, armNeonFrame_upd_base (fun _ _ => rfl) (fun _ _ => rfl) rfl⟩
      · split
        · rename_i hle
          have hle' : 8 * i ≤ 255 := Nat.ble_eq.mp hle
          simp only [emitClean_cons, emitClean_nil]
          refine armWp_mono (armDirFallsTo_wp (armVstur_fallsTo .w128 vr _ a s.base
            (fun _ => hsp') (fun {_} p => unscaled_sp_eval s.base (8 * i) (by omega) p)
            ⟨_, hload⟩)) ?_
          rintro s' rfl
          exact ⟨hstoreSep _ hv128, armNeonFrame_upd_base (fun _ _ => rfl) (fun _ _ => rfl) rfl⟩
        · simp only [emitClean_append, emitClean_cons, emitClean_nil]
          refine armWp_append (armMovImm_wp .X16 (BitVec.ofNat 64 (8 * i)) s.base) ?_
          rintro s1 rfl
          refine armWp_mono (armDirFallsTo_wp (armVstr_fallsTo .w128 vr (armAtSpIdx .X16) a
            (wr s.base .X16 (BitVec.ofNat 64 (8 * i)))
            (fun _ => by simpa [Reg64s.SP_setXReg] using hsp')
            (fun {_} p => by
              rw [armAtSpIdx_eval, Reg64s.SP_setXReg, Reg64s.getXReg_setXReg_same,
                UInt64.toBitVec_ofBitVec])
            ⟨_, hload⟩)) ?_
          rintro s2 rfl
          exact ⟨hstoreSep _ hv128,
            armNeonFrame_upd_base
              (fun r hr => get_wr_of_ne s.base .X16 _ r (ne_of_not_mem_armScratch hr).1)
              (fun _ _ => rfl) rfl⟩)
  | w256 =>
    intro hc hk
    refine armWideSentinel_run (.vslotSt false (BitVec.ofNat 64 (8 * i)) vr) hc ?_
    dsimp only [armWideStep, Bool.false_eq_true, ↓reduceIte]
    refine ⟨hsp', by simp [a] at hload; simp [hload], ?_⟩
    exact hk _ (hstoreSep ((armNeonMach.getVec s vr).setWidth 256) rfl)
      (armNeonFrame_upd_base (fun _ _ => rfl) (fun _ _ => rfl) rfl)
  | w512 =>
    intro hc hk
    refine armWideSentinel_run (.vslotSt true (BitVec.ofNat 64 (8 * i)) vr) hc ?_
    dsimp only [armWideStep, ↓reduceIte]
    refine ⟨hsp', by simp [a] at hload; simp [hload], ?_⟩
    exact hk _ (hstoreSep ((armNeonMach.getVec s vr).setWidth 512) rfl)
      (armNeonFrame_upd_base (fun _ _ => rfl) (fun _ _ => rfl) rfl)

private theorem bv512_split (x : BitVec 512) :
    x.extractLsb' 128 384 ++ x.extractLsb' 0 128 = x := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.getLsbD_append, BitVec.getLsbD_extractLsb']
  by_cases h128 : j < 128
  · simp [h128, show j < 512 from hj]
  · simp [h128, show j - 128 < 384 by omega, show 128 + (j - 128) = j by omega]

theorem armVslotLd_spec {h : Host} {k : Nat} {w : SlotWidth} {i : Nat} {vd : VReg}
    {bv : BitVec 512} {s : ArmNeonMData} {G : Mem 64 → Prop} {post : ArmNeonState → Prop}
    (_hvd : vd ∉ armVecScratch) (hsp : armNeonFramePreds.spOk (armNeonMach.getGpr s armFrame.sp))
    (hmem : armNeonMach.mem s =⋆
      array64 (armNeonMach.getGpr s armFrame.sp + BitVec.ofNat 64 (8 * i))
        (unpackSlotWords w bv) ⋆ G) :
    armNeonMach.FallsTo armCondReads h k (armVslotLd w vd i) armScratch (vd :: armVecScratch)
      FlagMask.none s
      (fun s' => (armNeonMach.getVec s' vd).setWidth w.bits = bv.setWidth w.bits ∧
        armNeonMach.mem s' = armNeonMach.mem s) post := by
  let a := s.base.regs.SP.toBitVec + BitVec.ofNat 64 (8 * i)
  have hsp' : s.base.regs.SP.toNat % 16 = 0 := hsp
  have hslots_le : 8 * w.slots ≤ 2 ^ 64 := by have := w.slots_le_eight; omega
  have harr : array64 a (unpackSlotWords w bv) =
      Eq ((Int.toBytes (8 * w.slots) (bv.setWidth (64 * w.slots)).toInt).At a) := by
    rw [array64_eq_bytes64 a _ (by rw [unpackSlotWords_length]; exact hslots_le),
      bytes64_unpackSlotWords]
  have hmem_bs : (Eq ((Int.toBytes (8 * w.slots) (bv.setWidth (64 * w.slots)).toInt).At a) ⋆ G)
      s.base.dmem := by rwa [← harr]
  have hload : Mem.loadInt s.base.dmem a (8 * w.slots) =
      some (Int.ofBytes (Int.toBytes (8 * w.slots) (bv.setWidth (64 * w.slots)).toInt)) :=
    Mem.loadInt_sep _ a (8 * w.slots) G s.base.dmem hmem_bs (Int.toBytes_length _ _) hslots_le
  have hrt : BitVec.ofInt w.bits
      (Int.ofBytes (Int.toBytes (8 * w.slots) (bv.setWidth (64 * w.slots)).toInt)) =
      bv.setWidth w.bits := by
    rw [show w.bits = 64 * w.slots from SlotWidth.bits_eq_64_mul_slots w,
      BitVec.ofInt_ofBytes_toBytes (64 * w.slots) (8 * w.slots) (by omega)]
  cases w with
  | w64 =>
    refine armNeonFallsTo_of_wp (emitClean_noWideSentinel _) (by
      intro _
      dsimp only [armVslotLd, armVslotLd128Ins]
      split
      · rename_i hlt
        have hlt' : 8 * i < 32768 := Nat.blt_eq.mp hlt
        simp only [emitClean_cons, emitClean_nil]
        refine armWp_mono (armDirFallsTo_wp (armVldr_fallsTo .w64 vd (atOff .SP (8 * i)) a _ s.base
          (fun _ => hsp') (fun {_} p => atOff_sp_eval s.base (8 * i) (by omega) p) hload)) ?_
        rintro s' rfl
        refine ⟨⟨?_, rfl⟩, (ArmVecStepFrame.of_wrV vd vd _ _ (Or.inl rfl)).toFrame⟩
        dsimp only [armNeonMach, SlotWidth.bits]
        rw [bv_append_setWidth_le (by decide)]
        simp only [RegVs.get128_set128_same,
          BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128)]
        exact hrt
      · simp only [emitClean_append, emitClean_cons, emitClean_nil]
        refine armWp_append (armMovImm_wp .X16 (BitVec.ofNat 64 (8 * i)) s.base) ?_
        rintro s1 rfl
        refine armWp_mono (armDirFallsTo_wp (armVldr_fallsTo .w64 vd (armAtSpIdx .X16) a _
          (wr s.base .X16 (BitVec.ofNat 64 (8 * i)))
          (fun _ => by simpa [Reg64s.SP_setXReg] using hsp')
          (fun {_} p => by
            rw [armAtSpIdx_eval, Reg64s.SP_setXReg, Reg64s.getXReg_setXReg_same,
              UInt64.toBitVec_ofBitVec])
          hload)) ?_
        rintro s2 rfl
        refine ⟨⟨?_, rfl⟩, ((ArmVecStepFrame.of_wr_x16 vd s.base _).trans
          (ArmVecStepFrame.of_wrV vd vd _ _ (Or.inl rfl))).toFrame⟩
        dsimp only [armNeonMach, SlotWidth.bits]
        rw [bv_append_setWidth_le (by decide)]
        simp only [RegVs.get128_set128_same,
          BitVec.setWidth_setWidth_of_le _ (by decide : 64 ≤ 128)]
        exact hrt)
  | w128 =>
    refine armNeonFallsTo_of_wp (emitClean_noWideSentinel _) (by
      intro _
      dsimp only [armVslotLd, armVslotLd128Ins]
      split
      · rename_i hlt
        have hlt' : 8 * i < 65536 := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp hlt).2
        simp only [emitClean_cons, emitClean_nil]
        refine armWp_mono (armDirFallsTo_wp (armVldr_fallsTo .w128 vd (atOff .SP (8 * i)) a _
          s.base (fun _ => hsp') (fun {_} p => atOff_sp_eval s.base (8 * i) (by omega) p) hload)) ?_
        rintro s' rfl
        refine ⟨⟨?_, rfl⟩, (ArmVecStepFrame.of_wrV vd vd _ _ (Or.inl rfl)).toFrame⟩
        dsimp only [armNeonMach, SlotWidth.bits]
        rw [bv_append_setWidth_le (by decide)]
        simp only [RegVs.get128_set128_same, BitVec.setWidth_eq]
        exact hrt
      · split
        · rename_i hle
          have hle' : 8 * i ≤ 255 := Nat.ble_eq.mp hle
          simp only [emitClean_cons, emitClean_nil]
          refine armWp_mono (armDirFallsTo_wp (armVldur_fallsTo .w128 vd _ a _ s.base
            (fun _ => hsp') (fun {_} p => unscaled_sp_eval s.base (8 * i) (by omega) p) hload)) ?_
          rintro s' rfl
          refine ⟨⟨?_, rfl⟩, (ArmVecStepFrame.of_wrV vd vd _ _ (Or.inl rfl)).toFrame⟩
          dsimp only [armNeonMach, SlotWidth.bits]
          rw [bv_append_setWidth_le (by decide)]
          simp only [RegVs.get128_set128_same, BitVec.setWidth_eq]
          exact hrt
        · simp only [emitClean_append, emitClean_cons, emitClean_nil]
          refine armWp_append (armMovImm_wp .X16 (BitVec.ofNat 64 (8 * i)) s.base) ?_
          rintro s1 rfl
          refine armWp_mono (armDirFallsTo_wp (armVldr_fallsTo .w128 vd (armAtSpIdx .X16) a _
            (wr s.base .X16 (BitVec.ofNat 64 (8 * i)))
            (fun _ => by simpa [Reg64s.SP_setXReg] using hsp')
            (fun {_} p => by
              rw [armAtSpIdx_eval, Reg64s.SP_setXReg, Reg64s.getXReg_setXReg_same,
                UInt64.toBitVec_ofBitVec])
            hload)) ?_
          rintro s2 rfl
          refine ⟨⟨?_, rfl⟩, ((ArmVecStepFrame.of_wr_x16 vd s.base _).trans
            (ArmVecStepFrame.of_wrV vd vd _ _ (Or.inl rfl))).toFrame⟩
          dsimp only [armNeonMach, SlotWidth.bits]
          rw [bv_append_setWidth_le (by decide)]
          simp only [RegVs.get128_set128_same, BitVec.setWidth_eq]
          exact hrt)
  | w256 =>
    intro hc hk
    refine armWideSentinel_run (.vslotLd false vd (BitVec.ofNat 64 (8 * i))) hc ?_
    dsimp only [armWideStep, Bool.false_eq_true, ↓reduceIte]
    change match Mem.loadInt s.base.dmem a (8 * SlotWidth.w256.slots) with
      | none => False | some _ => _
    rw [hload]; dsimp only
    refine hk _ ⟨?_, rfl⟩ ⟨fun _ _ => rfl, fun vr hvr => ?_, fun _ _ => rfl⟩
    · simp only [↓reduceIte, RegVs.get128_set128_same, bv512_split]
      rw [BitVec.setWidth_setWidth_of_le _ (by decide : 256 ≤ 512)]
      exact hrt
    · rw [List.mem_cons, not_or] at hvr
      have hne : vd ≠ vr := Ne.symm hvr.1
      simp [hvr.1, RegVs.get128_set128_of_ne _ _ _ _ hne]
  | w512 =>
    intro hc hk
    refine armWideSentinel_run (.vslotLd true vd (BitVec.ofNat 64 (8 * i))) hc ?_
    dsimp only [armWideStep, ↓reduceIte]
    change match Mem.loadInt s.base.dmem a (8 * SlotWidth.w512.slots) with
      | none => False | some _ => _
    rw [hload]; dsimp only
    refine hk _ ⟨?_, rfl⟩ ⟨fun _ _ => rfl, fun vr hvr => ?_, fun _ _ => rfl⟩
    · simp only [↓reduceIte, RegVs.get128_set128_same, bv512_split]
      change ((BitVec.ofInt SlotWidth.w512.bits _).setWidth 512).setWidth 512 = _
      rw [BitVec.setWidth_eq, BitVec.setWidth_eq]
      exact hrt
    · rw [List.mem_cons, not_or] at hvr
      have hne : vd ≠ vr := Ne.symm hvr.1
      simp [hvr.1, RegVs.get128_set128_of_ne _ _ _ _ hne]

private theorem armSetupAddr_vregs_wp [hh : Host] (scale : Nat) (a : AddrArg Reg) (s : MachineData)
    (haregs : ∀ r ∈ a.regs, r ∉ armScratch) (hva : armAddrValid scale a = true) :
    (∃ rx, (armSetupAddrIns scale a).2.base = .low (.reg rx) .W64) ∧
    _root_.Program.wp (emitClean (armSetupAddrIns scale a).1) (fun s' =>
      (∀ [Labels] p, (armSetupAddrIns scale a).2.eval s' p = (a.eval (get s), s')) ∧
      s'.vregs = s.vregs ∧ s'.dmem = s.dmem ∧ s'.status = s.status ∧
      (∀ r, r ∉ armScratch → get s' r = get s r)) (fun _ _ => False) s := by
  have hbase := armSetupAddr_wp scale a s haregs hva
  have hpure := (armSetupAddrScr2_pure [] none scale a).1
  refine ⟨hbase.1, ?_⟩
  intro k hk
  let hm := maskOutsideHost hh k (emitClean (D := ConstExpr) (armSetupAddrIns scale a).1).length
  have hcm : (emitClean (D := ConstExpr) (armSetupAddrIns scale a).1).IsInfixAt hm.prog k :=
    maskOutsideHost_infix hh hk
  have hev := (@armSetupAddr_wp hm scale a s haregs hva).2 k hcm
  have hinv : ∀ i, k ≤ i →
      i < k + (emitClean (D := ConstExpr) (armSetupAddrIns scale a).1).length →
      ∀ d, hh.prog[i]? = some d → DirPreserves (fun a b => b.vregs = a.vregs) d := by
    intro i hi1 hi2 d hd
    have hmem := mem_infix_of_range hk hi1 hi2 hd
    obtain ⟨ins, hins, rfl⟩ := List.mem_map.mp hmem
    exact fun {_} => nonNeonDir_preserves_vregs
      (isNonNeonDir_of_isPureDir (d := .instr ins) (hpure.2 ins hins))
  have hns : ∀ i, k ≤ i →
      i < k + (emitClean (D := ConstExpr) (armSetupAddrIns scale a).1).length →
      ∀ d, hh.prog[i]? = some d → isArmWideSentinelDir d = false :=
    fun _ hi1 hi2 _ hd => emitClean_noWideSentinel _ _ (mem_infix_of_range hk hi1 hi2 hd)
  have hl := eventually_step1_maskOutsideHost_inv (h := hh) (k := k)
    (len := (emitClean (D := ConstExpr) (armSetupAddrIns scale a).1).length)
    (Inv := fun a b => b.vregs = a.vregs) (fun _ => rfl) (fun _ _ _ h1 h2 => h2.trans h1)
    hinv hns hev
  simp only [maskOutsideHost_addrOf] at hl
  refine eventually_weaken _ _ _ _ ?_ hl
  rintro st ⟨(⟨hpc, hevA, _, _, hdmem, hst, hfr⟩ | hf), hv⟩
  · left
    exact ⟨hpc, hevA, hv, hdmem, hst, fun r hr => hfr.1 r (fun e => hr (by simp_all [armScratch]))⟩
  · exact False.elim hf

private theorem setWidth_ofInt_of_eq {m n : Nat} (h : n = m) (i : Int) :
    (BitVec.ofInt m i).setWidth n = BitVec.ofInt n i := by
  subst h; exact BitVec.setWidth_eq _

private theorem toInt_eq_of_cast {m n : Nat} (h : m = n) (u : BitVec m) (v : BitVec n)
    (heq : u.cast h = v) : u.toInt = v.toInt := by
  subst h; cases heq; rfl

theorem armVload_spec {h : Host} {k : Nat} {t : Ty} {vd : VReg} {a : AddrArg Reg}
    {c : List Directive} {clob : FlagMask} {val : Val t} {s : ArmNeonMData}
    {post : ArmNeonState → Prop}
    (hv : armVload t vd a = some (c, clob)) (_hvd : vd ∉ armVecScratch)
    (ha : ∀ r ∈ a.regs, r ∉ armScratch)
    (hload : loadVal (armNeonMach.mem s) t (a.eval (armNeonMach.getGpr s)) = some val) :
    armNeonMach.FallsTo armCondReads h k c armScratch (vd :: armVecScratch) clob s
      (fun s' => VecHolds (armNeonMach.getVec s' vd) t val ∧
        armNeonMach.mem s' = armNeonMach.mem s) post := by
  obtain ⟨ci, hci, rfl⟩ := emitCleanPair_eq_some.mp hv
  dsimp only [armVloadIns] at hci
  cases hw : armVecSlotWidth t with
  | none => rw [hw] at hci; cases hci
  | some sw =>
    rw [hw] at hci
    have hbytes := armVecSlotWidth_bytes hw
    have hbits := armVecSlotWidth_bits_eq hw
    have hpair : ∃ x y, t = .pair x y := by
      cases t with
      | pair x y => exact ⟨x, y, rfl⟩
      | bool | bits _ | float _ => cases hw
    obtain ⟨x, y, rfl⟩ := hpair
    simp only [loadVal, Option.bind_eq_some_iff, Option.some.injEq] at hload
    obtain ⟨iv, hiv, rfl⟩ := hload
    cases sw with
    | w64 =>
      dsimp only [SlotWidth.bits, SlotWidth.slots] at hbits hbytes
      dsimp only at hci
      by_cases hva : armAddrValid 8 a = true
      · simp only [hva, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq] at hci
        obtain ⟨rfl, rfl⟩ := hci
        refine armNeonFallsTo_of_wp (emitClean_noWideSentinel _) (by
          intro _
          rw [emitClean_append, emitClean_cons, emitClean_nil]
          have ⟨⟨rx, hbase⟩, hsetup⟩ := armSetupAddr_vregs_wp 8 a s.base ha hva
          refine armWp_append hsetup ?_
          rintro s1 ⟨hevA, hv1, hd1, hst1, hg1⟩
          have hmem1 : Mem.loadInt s1.dmem (a.eval (get s.base)) 8 = some iv := by
            rw [hd1, ← show (Ty.pair x y).bytes = 8 from hbytes]; exact hiv
          dsimp only [armVloadDirI]
          cases hu : armUnscaledAddr? 8 (armSetupAddrIns 8 a).2 with
          | some u =>
            have hub := armUnscaledAddr_base hu
            refine armWp_mono (armDirFallsTo_wp (armVldur_fallsTo .w64 vd u _ iv s1
              (fun hsp => by rw [hub, hbase] at hsp; cases hsp)
              (fun {_} p => by rw [armUnscaledAddr_eval hu s1 p, hevA p]) hmem1)) ?_
            rintro s2 rfl
            refine ⟨⟨⟨by omega, ?_⟩, hd1⟩, armNeonFrame_upd_base hg1
              (fun vr hvr => by
                rw [List.mem_cons, not_or] at hvr
                rw [RegVs.get128_set128_of_ne _ _ _ _ (Ne.symm hvr.1), hv1]) hst1⟩
            dsimp only [armNeonMach]
            rw [bv_append_setWidth_le (by omega)]
            simp only [RegVs.get128_set128_same, toBits_ofBits]
            rw [BitVec.setWidth_setWidth_of_le _ (by omega), setWidth_ofInt_of_eq hbits.symm]
          | none =>
            refine armWp_mono (armDirFallsTo_wp (armVldr_fallsTo .w64 vd _ _ iv s1
              (fun hsp => by rw [hbase] at hsp; cases hsp) hevA hmem1)) ?_
            rintro s2 rfl
            refine ⟨⟨⟨by omega, ?_⟩, hd1⟩, armNeonFrame_upd_base hg1
              (fun vr hvr => by
                rw [List.mem_cons, not_or] at hvr
                rw [RegVs.get128_set128_of_ne _ _ _ _ (Ne.symm hvr.1), hv1]) hst1⟩
            dsimp only [armNeonMach]
            rw [bv_append_setWidth_le (by omega)]
            simp only [RegVs.get128_set128_same, toBits_ofBits]
            rw [BitVec.setWidth_setWidth_of_le _ (by omega), setWidth_ofInt_of_eq hbits.symm])
      · simp [hva] at hci
    | w128 =>
      dsimp only [SlotWidth.bits, SlotWidth.slots] at hbits hbytes
      dsimp only at hci
      by_cases hva : armAddrValid 16 a = true
      · simp only [hva, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq] at hci
        obtain ⟨rfl, rfl⟩ := hci
        refine armNeonFallsTo_of_wp (emitClean_noWideSentinel _) (by
          intro _
          rw [emitClean_append, emitClean_cons, emitClean_nil]
          have ⟨⟨rx, hbase⟩, hsetup⟩ := armSetupAddr_vregs_wp 16 a s.base ha hva
          refine armWp_append hsetup ?_
          rintro s1 ⟨hevA, hv1, hd1, hst1, hg1⟩
          have hmem1 : Mem.loadInt s1.dmem (a.eval (get s.base)) 16 = some iv := by
            rw [hd1, ← show (Ty.pair x y).bytes = 16 from hbytes]; exact hiv
          dsimp only [armVloadDirI]
          cases hu : armUnscaledAddr? 16 (armSetupAddrIns 16 a).2 with
          | some u =>
            have hub := armUnscaledAddr_base hu
            refine armWp_mono (armDirFallsTo_wp (armVldur_fallsTo .w128 vd u _ iv s1
              (fun hsp => by rw [hub, hbase] at hsp; cases hsp)
              (fun {_} p => by rw [armUnscaledAddr_eval hu s1 p, hevA p]) hmem1)) ?_
            rintro s2 rfl
            refine ⟨⟨⟨by omega, ?_⟩, hd1⟩, armNeonFrame_upd_base hg1
              (fun vr hvr => by
                rw [List.mem_cons, not_or] at hvr
                rw [RegVs.get128_set128_of_ne _ _ _ _ (Ne.symm hvr.1), hv1]) hst1⟩
            dsimp only [armNeonMach]
            rw [bv_append_setWidth_le (by omega)]
            simp only [RegVs.get128_set128_same, toBits_ofBits]
            rw [setWidth_ofInt_of_eq hbits.symm]
          | none =>
            refine armWp_mono (armDirFallsTo_wp (armVldr_fallsTo .w128 vd _ _ iv s1
              (fun hsp => by rw [hbase] at hsp; cases hsp) hevA hmem1)) ?_
            rintro s2 rfl
            refine ⟨⟨⟨by omega, ?_⟩, hd1⟩, armNeonFrame_upd_base hg1
              (fun vr hvr => by
                rw [List.mem_cons, not_or] at hvr
                rw [RegVs.get128_set128_of_ne _ _ _ _ (Ne.symm hvr.1), hv1]) hst1⟩
            dsimp only [armNeonMach]
            rw [bv_append_setWidth_le (by omega)]
            simp only [RegVs.get128_set128_same, toBits_ofBits]
            rw [setWidth_ofInt_of_eq hbits.symm])
      · simp [hva] at hci
    | w256 | w512 => cases hci

theorem armVstore_spec {h : Host} {k : Nat} {t : Ty} {vs : VReg} {a : AddrArg Reg}
    {c : List Directive} {clob : FlagMask} {val : Val t} {s : ArmNeonMData}
    {post : ArmNeonState → Prop}
    (hv : armVstore t vs a = some (c, clob)) (ha : ∀ r ∈ a.regs, r ∉ armScratch)
    (_hvs : vs ∉ armVecScratch) (hhold : VecHolds (armNeonMach.getVec s vs) t val)
    (hsok : storeOk (armNeonMach.mem s) t (a.eval (armNeonMach.getGpr s))) :
    armNeonMach.FallsTo armCondReads h k c armScratch armVecScratch clob s
      (fun s' => armNeonMach.mem s' =
        storeMem (armNeonMach.mem s) t (a.eval (armNeonMach.getGpr s)) val) post := by
  obtain ⟨ci, hci, rfl⟩ := emitCleanPair_eq_some.mp hv
  dsimp only [armVstoreIns] at hci
  cases hw : armVecSlotWidth t with
  | none => rw [hw] at hci; cases hci
  | some sw =>
    rw [hw] at hci
    have hbytes := armVecSlotWidth_bytes hw
    have hbits := armVecSlotWidth_bits_eq hw
    obtain ⟨iv, hiv⟩ := hsok
    cases sw with
    | w64 =>
      dsimp only [SlotWidth.bits, SlotWidth.slots] at hbits hbytes
      dsimp only at hci
      by_cases hva : armAddrValid 8 a = true
      · simp only [hva, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq] at hci
        obtain ⟨rfl, rfl⟩ := hci
        have hvalEq : ((s.base.vregs.get128 vs).take 64).toInt =
            ((toBits t val).setWidth (8 * t.bytes)).toInt := by
          rw [take64_eq_setWidth]
          refine toInt_eq_of_cast (show 64 = 8 * t.bytes by omega) _ _ ?_
          apply BitVec.eq_of_getLsbD_eq; intro j hj
          have h2 := congrArg (fun bv => bv.getLsbD j) hhold.2
          have h128 := congrArg (fun bv => bv.getLsbD j)
            (bv_append_setWidth_le (k := t.size) (by omega) (s.hi vs) (s.base.vregs.get128 vs))
          have hj64 : j < 64 := by omega
          have hjt : j < t.size := by omega
          simp [hjt, show j < 8 * t.bytes from hj] at h2 h128 ⊢
          exact h128.symm.trans h2
        refine armNeonFallsTo_of_wp (emitClean_noWideSentinel _) (by
          intro _
          rw [emitClean_append, emitClean_cons, emitClean_nil]
          have ⟨⟨rx, hbase⟩, hsetup⟩ := armSetupAddr_vregs_wp 8 a s.base ha hva
          refine armWp_append hsetup ?_
          rintro s1 ⟨hevA, hv1, hd1, hst1, hg1⟩
          have hmem1 : Mem.loadInt s1.dmem (a.eval (get s.base)) 8 = some iv := by
            rw [hd1, ← show t.bytes = 8 from hbytes]; exact hiv
          dsimp only [armVstoreDirI]
          cases hu : armUnscaledAddr? 8 (armSetupAddrIns 8 a).2 with
          | some u =>
            have hub := armUnscaledAddr_base hu
            refine armWp_mono (armDirFallsTo_wp (armVstur_fallsTo .w64 vs u _ s1
              (fun hsp => by rw [hub, hbase] at hsp; cases hsp)
              (fun {_} p => by rw [armUnscaledAddr_eval hu s1 p, hevA p]) ⟨_, hmem1⟩)) ?_
            rintro s2 rfl
            refine ⟨?_, armNeonFrame_upd_base hg1 (fun _ _ => by rw [hv1]) hst1⟩
            change Mem.storeInt s1.dmem _ 8 ((s1.vregs.get128 vs).take 64).toInt =
              storeMem s.base.dmem t (a.eval (get s.base)) val
            rw [hd1, hv1, hvalEq]; simp [storeMem, show t.bytes = 8 from hbytes]
          | none =>
            refine armWp_mono (armDirFallsTo_wp (armVstr_fallsTo .w64 vs _ _ s1
              (fun hsp => by rw [hbase] at hsp; cases hsp) hevA ⟨_, hmem1⟩)) ?_
            rintro s2 rfl
            refine ⟨?_, armNeonFrame_upd_base hg1 (fun _ _ => by rw [hv1]) hst1⟩
            change Mem.storeInt s1.dmem _ 8 ((s1.vregs.get128 vs).take 64).toInt =
              storeMem s.base.dmem t (a.eval (get s.base)) val
            rw [hd1, hv1, hvalEq]; simp [storeMem, show t.bytes = 8 from hbytes])
      · simp [hva] at hci
    | w128 =>
      dsimp only [SlotWidth.bits, SlotWidth.slots] at hbits hbytes
      dsimp only at hci
      by_cases hva : armAddrValid 16 a = true
      · simp only [hva, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
          Option.some.injEq, Prod.mk.injEq] at hci
        obtain ⟨rfl, rfl⟩ := hci
        have hvalEq : (s.base.vregs.get128 vs).toInt =
            ((toBits t val).setWidth (8 * t.bytes)).toInt := by
          refine toInt_eq_of_cast (show 128 = 8 * t.bytes by omega) _ _ ?_
          apply BitVec.eq_of_getLsbD_eq; intro j hj
          have h2 := congrArg (fun bv => bv.getLsbD j) hhold.2
          have h128 := congrArg (fun bv => bv.getLsbD j)
            (bv_append_setWidth_le (k := t.size) (by omega) (s.hi vs) (s.base.vregs.get128 vs))
          have hj128 : j < 128 := by omega
          have hjt : j < t.size := by omega
          simp [hj128, hjt, show j < 8 * t.bytes from hj] at h2 h128 ⊢
          exact h128.symm.trans h2
        refine armNeonFallsTo_of_wp (emitClean_noWideSentinel _) (by
          intro _
          rw [emitClean_append, emitClean_cons, emitClean_nil]
          have ⟨⟨rx, hbase⟩, hsetup⟩ := armSetupAddr_vregs_wp 16 a s.base ha hva
          refine armWp_append hsetup ?_
          rintro s1 ⟨hevA, hv1, hd1, hst1, hg1⟩
          have hmem1 : Mem.loadInt s1.dmem (a.eval (get s.base)) 16 = some iv := by
            rw [hd1, ← show t.bytes = 16 from hbytes]; exact hiv
          dsimp only [armVstoreDirI]
          cases hu : armUnscaledAddr? 16 (armSetupAddrIns 16 a).2 with
          | some u =>
            have hub := armUnscaledAddr_base hu
            refine armWp_mono (armDirFallsTo_wp (armVstur_fallsTo .w128 vs u _ s1
              (fun hsp => by rw [hub, hbase] at hsp; cases hsp)
              (fun {_} p => by rw [armUnscaledAddr_eval hu s1 p, hevA p]) ⟨_, hmem1⟩)) ?_
            rintro s2 rfl
            refine ⟨?_, armNeonFrame_upd_base hg1 (fun _ _ => by rw [hv1]) hst1⟩
            change Mem.storeInt s1.dmem _ 16 (s1.vregs.get128 vs).toInt =
              storeMem s.base.dmem t (a.eval (get s.base)) val
            rw [hd1, hv1, hvalEq]; simp [storeMem, show t.bytes = 16 from hbytes]
          | none =>
            refine armWp_mono (armDirFallsTo_wp (armVstr_fallsTo .w128 vs _ _ s1
              (fun hsp => by rw [hbase] at hsp; cases hsp) hevA ⟨_, hmem1⟩)) ?_
            rintro s2 rfl
            refine ⟨?_, armNeonFrame_upd_base hg1 (fun _ _ => by rw [hv1]) hst1⟩
            change Mem.storeInt s1.dmem _ 16 (s1.vregs.get128 vs).toInt =
              storeMem s.base.dmem t (a.eval (get s.base)) val
            rw [hd1, hv1, hvalEq]; simp [storeMem, show t.bytes = 16 from hbytes])
      · simp [hva] at hci
    | w256 | w512 => cases hci

/-! ## 6. `NoLab` Theorems (Part 1) -/

theorem armVmov_noLab (w : SlotWidth) (vd vs : VReg) (l : Sym) :
    Kraken.Directive.label l ∉ armVmov w vd vs := by
  cases w with
  | w64 | w128 => exact emitClean_noLab _ l
  | w256 | w512 =>
    dsimp only [armVmov]; intro hm; cases List.mem_singleton.mp hm

theorem armVmovi_noLab {w : SlotWidth} {vd : VReg} {c : BitVec 512} {code : List Directive}
    (h : armVmovi w vd c = some code) (l : Sym) : Kraken.Directive.label l ∉ code :=
  emitCleanOpt_noLab h l

theorem armVslotSt_noLab (w : SlotWidth) (i : Nat) (vs : VReg) (l : Sym) :
    Kraken.Directive.label l ∉ armVslotSt w i vs := by
  cases w with
  | w64 | w128 => exact emitClean_noLab _ l
  | w256 | w512 =>
    dsimp only [armVslotSt]; intro hm; cases List.mem_singleton.mp hm

theorem armVslotLd_noLab (w : SlotWidth) (vd : VReg) (i : Nat) (l : Sym) :
    Kraken.Directive.label l ∉ armVslotLd w vd i := by
  cases w with
  | w64 | w128 => exact emitClean_noLab _ l
  | w256 | w512 =>
    dsimp only [armVslotLd]; intro hm; cases List.mem_singleton.mp hm

theorem armVload_noLab {t : Ty} {vd : VReg} {a : AddrArg Reg} {c : List Directive}
    {clob : FlagMask} (h : armVload t vd a = some (c, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ c :=
  emitCleanPair_noLab h l

theorem armVstore_noLab {t : Ty} {vs : VReg} {a : AddrArg Reg} {c : List Directive}
    {clob : FlagMask} (h : armVstore t vs a = some (c, clob)) (l : Sym) :
    Kraken.Directive.label l ∉ c :=
  emitCleanPair_noLab h l

end LeanQbe.T.Arm64
