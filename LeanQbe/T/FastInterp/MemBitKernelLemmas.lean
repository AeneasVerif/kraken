/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.MemBitKernel
public import LeanQbe.T.FastInterp.MemKernelLemmas
public import LeanQbe.T.FastInterp.KernelProofBase
public import LeanQbe.T.FastInterp.Pack64VMStep
public import LeanQbe.T.FastInterp.CallBankLiveLemmas
public import LeanQbe.T.FastInterp.FuseLiveLemmas
import LeanQbe.T.FastInterp.MemBitKernelBase
import LeanQbe.T.FastInterp.MemBitKernelStepLemmas

/-!
# End-to-End Soundness Proofs for `MemBitKernel`

Shard 3 of the `MemBitKernel` soundness proof: multi-step body execution, factored header/latch
execution, validator unpacking, unified loop-core induction (covering `memcpy`, `bitUnary`,
`bitBinary`, and early-exit `bitScan`), and Wave-2 public soundness theorems.
-/

namespace LeanQbe.T.FastInterp

open LeanQbe.T LeanQbe.T.Native
set_option autoImplicit false
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false

/-! ## 1. Public Slot-Bounds Predicate & Small Pure Helpers -/

/-- All frame slots read by an `InvExpr` are `< ns`. -/
private def invExprSlotsInBounds (ns : Nat) : InvExpr → Prop
  | .slot s => s.toNat < ns
  | .const _ => True
  | .mulI e _ _ | .subI e _ _ | .addI e _ _ => invExprSlotsInBounds ns e
  | .load8 sPtr _ => sPtr.toNat < ns

/-- All frame slots read by a `BitAddrSpec` are `< ns`. -/
private def bitAddrSlotsInBounds (ns : Nat) (a : BitAddrSpec) : Prop :=
  invExprSlotsInBounds ns a.base ∧ ∀ e, a.off? = some e → invExprSlotsInBounds ns e

/-- Slot-bounds predicate for `MemBitKernelDesc` (matching `MemDescSlotsInBounds`). -/
public def MemBitDescSlotsInBounds (ns : Nat) (d : MemBitKernelDesc) : Prop :=
  d.sIdx.toNat < ns ∧
  (∀ sL, d.lim = .slot sL → sL.toNat < ns) ∧
  (∀ dst, d.dst? = some dst → bitAddrSlotsInBounds ns dst) ∧
  match d.op with
  | .memcpy src => bitAddrSlotsInBounds ns src
  | .bitUnary _ src mask => bitAddrSlotsInBounds ns src ∧ invExprSlotsInBounds ns mask
  | .bitBinary _ srcA srcB => bitAddrSlotsInBounds ns srcA ∧ bitAddrSlotsInBounds ns srcB
  | .bitScan _ arr arg _ => bitAddrSlotsInBounds ns arr ∧ invExprSlotsInBounds ns arg

private theorem bit_ba2 {a b : Bool} {P : Prop}
    (h : (a && b) = true) (k : a = true → b = true → P) : P := by
  cases a with | false => cases h | true => exact k rfl h

private theorem bit_ba3 {a b c : Bool} {P : Prop}
    (h : (a && b && c) = true) (k : a = true → b = true → c = true → P) : P :=
  bit_ba2 h fun hab hc => bit_ba2 hab fun ha hb => k ha hb hc

private theorem bit_ba4 {a b c d : Bool} {P : Prop}
    (h : (a && b && c && d) = true) (k : a = true → b = true → c = true → d = true → P) : P :=
  bit_ba2 h fun habc hd => bit_ba3 habc fun ha hb hc => k ha hb hc hd

private theorem bit_not_eq_false {b : Bool} (h : (!b) = true) : b = false := by
  cases b with | false => rfl | true => cases h

private theorem bit_getElem?_some_lt {α : Type} {a : Array α} {i : Nat} {x : α}
    (h : a[i]? = some x) : i < a.size :=
  Nat.lt_of_not_ge fun hge => by rw [Array.getElem?_eq_none hge] at h; cases h

private theorem bit_dite_prop {P : Prop} [Decidable P] {α : Type} (Q : Option α → Prop)
    {t : P → Option α} (hN : Q none) (hT : ∀ hp, Q (t hp)) :
    Q (if hp : P then t hp else none) := by
  by_cases hp : P
  · rw [dite_eq_left hp]; exact hT hp
  · rw [dite_eq_right hp]; exact hN

private theorem bit_ite_prop {c : Bool} {α : Type} (Q : Option α → Prop) {t e : Option α}
    (hT : c = true → Q t) (hF : c = false → Q e) : Q (if c then t else e) := by
  cases c with | true => exact hT rfl | false => exact hF rfl

private theorem withTrip_prop {α : Type} (Q : Option α → Prop) {i0 limVal : UInt64}
    {incl idx32 isRot : Bool} {f : UInt64 → UInt64 → Option α} (hN : Q none)
    (hS : ∀ nU64 iEnd, computeTripCount? i0 limVal incl idx32 isRot = some (nU64, iEnd) →
      Q (f nU64 iEnd)) :
    Q (withComputeTripCount i0 limVal incl idx32 isRot (fun _ => none) f) := by
  rw [withComputeTripCount_eq]
  cases htc : computeTripCount? i0 limVal incl idx32 isRot with
  | none => exact hN
  | some p => exact hS p.1 p.2 htc

private theorem withCheck_prop {α : Type} (Q : Option α → Prop) {sz : UInt64} {w : MemWidth}
    {i0 n b o d : UInt64} {ho o32 : Bool}
    {f : (s : UInt64) → checkAddrRangeU64 sz w i0 n b o d ho o32 = some s → Option α}
    (hN : Q none) (hS : ∀ s hs, Q (f s hs)) :
    Q (withCheckAddrRangeU64 sz w i0 n b o d ho o32 (fun _ => none) f) := by
  rw [withCheckAddrRangeU64_dite_eq]
  revert f hS; generalize checkAddrRangeU64 sz w i0 n b o d ho o32 = r
  cases r with | none => intros; exact hN | some s => intro _ hS; exact hS s rfl

private theorem withCheck_congr {α : Type} {sz : UInt64} {w : MemWidth}
    {i0 n b o d : UInt64} {ho o32 : Bool} {onFail : Unit → α}
    {f1 f2 : (s : UInt64) → checkAddrRangeU64 sz w i0 n b o d ho o32 = some s → α}
    (hf : ∀ s hs, f1 s hs = f2 s hs) :
    withCheckAddrRangeU64 sz w i0 n b o d ho o32 onFail f1 =
    withCheckAddrRangeU64 sz w i0 n b o d ho o32 onFail f2 :=
  congrArg (withCheckAddrRangeU64 sz w i0 n b o d ho o32 onFail)
    (funext fun s => funext fun hs => hf s hs)

private theorem memBitCore_hdr_prop {α : Type} (Q : Option α → Prop) {l : MemLim}
    {g : Slot → Option UInt64} {sIdx : Slot} {onIdxLim : UInt64 → UInt64 → Option α}
    (hN : Q none)
    (hS : ∀ i0 limVal, g sIdx = some i0 →
      (match (generalizing := false) l with | .imm v => some v | .slot s => g s) = some limVal →
      Q (onIdxLim i0 limVal)) :
    Q (match (generalizing := false) g sIdx with
      | none => none
      | some i0 => match (generalizing := false) l with
        | .imm v => onIdxLim i0 v
        | .slot s => match g s with | none => none | some v => onIdxLim i0 v) := by
  cases hg : g sIdx with
  | none => exact hN
  | some i0 =>
    cases hl : l with
    | imm v => exact hS i0 v hg (by rw [hl])
    | slot s =>
      dsimp only
      cases hs : g s with | none => exact hN | some v => exact hS i0 v hg (by rw [hl]; exact hs)

private theorem memLim_core_congr {α : Type} {l : MemLim} {g1 g2 : Slot → Option UInt64}
    (h : ∀ s, l = .slot s → g1 s = g2 s) {f1 f2 : UInt64 → Option α}
    (hf : ∀ v, f1 v = f2 v) :
    (match (generalizing := false) l with
      | .imm v => f1 v | .slot s => match g1 s with | none => none | some v => f1 v) =
    (match (generalizing := false) l with
      | .imm v => f2 v | .slot s => match g2 s with | none => none | some v => f2 v) := by
  cases l with
  | imm v => exact hf v
  | slot s => dsimp only; rw [h s rfl]; cases g2 s with | none => rfl | some v => exact hf v

private theorem bit_setBang_size {α : Type} (a : Array α) (i : Nat) (v : α) :
    (a.set! i v).size = a.size := by
  unfold Array.set! Array.setIfInBounds
  by_cases h : i < a.size
  · rw [dite_eq_left h, Array.size_set]
  · rw [dite_eq_right h]

private theorem initBitSymState_sz (ns : Nat) (hCmp? : Option Slot) :
    let st := initBitSymState ns hCmp?
    st.slots.size = ns ∧ st.written.size = ns ∧ st.writtenPreScan.size = ns := by
  unfold initBitSymState; dsimp only
  cases hCmp? with
  | none => exact ⟨Array.size_ofFn, Array.size_replicate, Array.size_replicate⟩
  | some hc =>
    dsimp only
    by_cases hlt : hc.toNat < ns
    · rw [ite_eq_left hlt]; dsimp only
      exact ⟨(bit_setBang_size ..).trans Array.size_ofFn,
        (bit_setBang_size ..).trans Array.size_replicate,
        (bit_setBang_size ..).trans Array.size_replicate⟩
    · rw [ite_eq_right hlt]; dsimp only
      exact ⟨Array.size_ofFn, Array.size_replicate, Array.size_replicate⟩

private theorem initBitSymState_written_hCmp {ns : Nat} {hc : Slot} (hlt : hc.toNat < ns) :
    (initBitSymState ns (some hc)).written.getD hc.toNat false = true := by
  unfold initBitSymState; dsimp only; rw [ite_eq_left hlt]; dsimp only
  unfold Array.set! Array.setIfInBounds
  have hlt' : hc.toNat < (Array.replicate ns false).size := by rw [Array.size_replicate]; exact hlt
  rw [dite_eq_left hlt', Array.getD]
  have hlt2 : hc.toNat < ((Array.replicate ns false).set hc.toNat true hlt').size := by
    rw [Array.size_set]; exact hlt'
  rw [dite_eq_left hlt2]
  exact Array.getElem_set_self (xs := Array.replicate ns false) (i := hc.toNat) (v := true) hlt'

private theorem u64_ne_add_one (x : UInt64) : x ≠ x + 1 := fun h => by
  have h4 := congrArg UInt64.toNat h
  rw [UInt64.toNat_add] at h4
  change x.toNat = (x.toNat + 1) % 2 ^ 64 at h4
  by_cases htop : x.toNat + 1 < 2 ^ 64
  · rw [Nat.mod_eq_of_lt htop] at h4; exact Nat.ne_of_lt (Nat.lt_succ_self _) h4
  · have heq : x.toNat + 1 = 2 ^ 64 := Nat.le_antisymm x.toNat_lt (Nat.le_of_not_lt htop)
    rw [heq, Nat.mod_self] at h4; rw [h4] at heq; cases heq

private theorem bit_shl_width_nat {w : MemWidth} {mem : ByteArray} {dS nU64 : UInt64}
    (hmem : mem.size < USize.size) (h : dS.toNat + nU64.toNat * w.bytes ≤ mem.size) :
    (nU64 <<< w.shift.toUInt64).toNat = nU64.toNat * w.bytes := by
  have hmul : nU64.toNat * w.bytes < 2 ^ 64 := Nat.lt_of_le_of_lt
    (Nat.le_trans (Nat.le_add_left _ _) h) (Nat.lt_of_lt_of_le hmem USize.size_le)
  rw [u64_shl_width_eq w nU64 hmul]
  change (nU64.toNat * w.bytes) % 2 ^ 64 = nU64.toNat * w.bytes; exact Nat.mod_eq_of_lt hmul

private theorem bit_shl_ofNat {w : MemWidth} {mem : ByteArray} {dS nU64 : UInt64}
    (hmem : mem.size < USize.size) (h : dS.toNat + nU64.toNat * w.bytes ≤ mem.size) :
    nU64 <<< w.shift.toUInt64 = UInt64.ofNat (nU64.toNat * w.bytes) := by
  apply UInt64.toNat.inj; rw [bit_shl_width_nat hmem h]
  change nU64.toNat * w.bytes = (nU64.toNat * w.bytes) % 2 ^ 64
  exact (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_left _ _) h)
    (Nat.lt_of_lt_of_le hmem USize.size_le))).symm

private theorem bit_step_off_next {w : MemWidth} {mem : ByteArray} {s : UInt64} {off : USize}
    {k : Nat} (hmem : mem.size < USize.size) (hOff : off.toNat = s.toNat + k * w.bytes)
    (hFit : s.toNat + k * w.bytes + w.bytes ≤ mem.size) :
    (off + w.bytes.toUSize).toNat = s.toNat + (k + 1) * w.bytes := by
  rw [usize_add_memWidth_bytes hmem (hOff.symm ▸ hFit), hOff, Nat.succ_mul, Nat.add_assoc]

private theorem bit_fit_usz {w : MemWidth} {mem : ByteArray} {s n : UInt64}
    (hmem : mem.size < USize.size) (h : s.toNat + n.toNat * w.bytes ≤ mem.size) :
    s.toUSize.toNat + n.toNat * w.bytes ≤ mem.size := (bit_start_toUSize hmem h).symm ▸ h

private theorem bit_inRange_step {w : MemWidth} {mem : ByteArray} {dS nU64 : UInt64} {k : Nat}
    (hk : k < nU64.toNat)
    (hdUsz : (dS + UInt64.ofNat (k * w.bytes)).toUSize.toNat = dS.toNat + k * w.bytes)
    (hbl : (nU64 <<< w.shift.toUInt64).toNat = nU64.toNat * w.bytes)
    (hdAll : dS.toNat + nU64.toNat * w.bytes ≤ mem.size) :
    (dS.toNat ≤ (dS + UInt64.ofNat (k * w.bytes)).toUSize.toNat ∧
      (dS + UInt64.ofNat (k * w.bytes)).toUSize.toNat + w.bytes ≤
        dS.toNat + (nU64 <<< w.shift.toUInt64).toNat) ∧
    dS.toNat + (nU64 <<< w.shift.toUInt64).toNat ≤ mem.size := by
  rw [hdUsz, hbl]
  have hkw : (k + 1) * w.bytes ≤ nU64.toNat * w.bytes := Nat.mul_le_mul_right w.bytes hk
  rw [Nat.succ_mul] at hkw
  exact ⟨⟨Nat.le_add_right _ _, by rw [Nat.add_assoc]; exact Nat.add_le_add_left hkw _⟩, hdAll⟩

private theorem bit_fit_next {w : MemWidth} {sz s k rem' : Nat}
    (h : s + k * w.bytes + (rem' + 1) * w.bytes ≤ sz) :
    s + (k + 1) * w.bytes + rem' * w.bytes ≤ sz := by
  have heq : s + (k + 1) * w.bytes + rem' * w.bytes =
      s + k * w.bytes + (rem' + 1) * w.bytes := by
    rw [Nat.succ_mul k, Nat.succ_mul rem', ← Nat.add_assoc s, Nat.add_assoc (s + k * w.bytes),
      Nat.add_comm w.bytes, ← Nat.add_assoc]
  rw [heq]; exact h

private theorem bit_fit_step_cur {w : MemWidth} {sz off rem' : Nat}
    (h : off + (rem' + 1) * w.bytes ≤ sz) : off + w.bytes ≤ sz := by
  rw [Nat.succ_mul] at h
  exact Nat.le_trans (Nat.add_le_add_left (Nat.le_add_left _ _) _) h

private theorem bit_k1_mul {w : MemWidth} (s k : Nat) :
    s + k * w.bytes + w.bytes = s + (k + 1) * w.bytes := by
  rw [Nat.succ_mul, Nat.add_assoc]

private theorem bit_add_zero_mul (a b : Nat) : a = a + 0 * b := by
  rw [Nat.zero_mul, Nat.add_zero]

private theorem bit_ofNat_usize_eq {w : MemWidth} {x : UInt64} {n : Nat} {mem : ByteArray}
    (hmem : mem.size < USize.size) (hUsz : x.toUSize.toNat = n) (hFit : n + w.bytes ≤ mem.size) :
    x.toUSize = USize.ofNat n ∧ (USize.ofNat n).toNat = n := by
  have hnLt : n < USize.size :=
    Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ _) hFit) hmem
  have hmod : (USize.ofNat n).toNat = n := by
    change n % USize.size = n; exact Nat.mod_eq_of_lt hnLt
  exact ⟨usize_eq_of_toNat_eq (hUsz.trans hmod.symm), hmod⟩

private theorem bit_hk_lt {k rem' n : Nat} (hk : k + (rem' + 1) = n) : k < n :=
  hk ▸ Nat.lt_of_lt_of_le (Nat.lt_succ_self k)
    (Nat.add_le_add_left (Nat.succ_le_succ (Nat.zero_le _)) _)

/-! ## 2. Multi-Step Body Execution -/

private theorem evalBitBody_step_elim {fe : Nat} {slice : Array Instr} {sIdx : Slot}
    {stopOff : Nat} {stopAtExact : Bool} {f cur : Nat} {st stEnd : BitSymState}
    (heval : evalBitBody fe slice sIdx stopOff stopAtExact (f + 1) cur st = some stEnd) :
    (stopAtExact = true ∧ cur = stopOff ∧ st = stEnd) ∨
    (∃ tgtPc, slice[cur]? = some (.jmp tgtPc) ∧ stopAtExact = false ∧
      fe ≤ tgtPc.toNat ∧ tgtPc.toNat - fe = stopOff ∧ st = stEnd) ∨
    (∃ ins st1, slice[cur]? = some ins ∧
      stepBitSym fe slice.size sIdx st ins = some st1 ∧
      evalBitBody fe slice sIdx stopOff stopAtExact f (cur + 1) st1 = some stEnd) := by
  have hEqOpt : ∀ {ins} {x : Option BitSymState},
      x = stepBitSym fe slice.size sIdx st ins →
      evalBitBody.match_1 (fun _ => Option BitSymState) x (fun _ => none)
        (fun st' => evalBitBody fe slice sIdx stopOff stopAtExact f (cur + 1) st') =
        some stEnd →
      ∃ ins' st1, some ins = some ins' ∧
        stepBitSym fe slice.size sIdx st ins' = some st1 ∧
        evalBitBody fe slice sIdx stopOff stopAtExact f (cur + 1) st1 = some stEnd :=
    fun {ins} {x} hxe hx => by
      cases x with | none => cases hx | some st1 => exact ⟨ins, st1, rfl, hxe.symm, hx⟩
  dsimp only [evalBitBody] at heval
  by_cases h1 : (stopAtExact && cur == stopOff) = true
  · rw [ite_eq_left h1] at heval
    exact bit_ba2 h1 fun hs hc => Or.inl ⟨hs, beq_iff_eq.mp hc, Option.some.inj heval⟩
  · rw [ite_eq_right h1] at heval
    by_cases h2 : (stopAtExact && stopOff < cur) = true
    · rw [ite_eq_left h2] at heval; cases heval
    · rw [ite_eq_right h2] at heval
      cases hg : slice[cur]? with
      | none => rw [hg] at heval; cases heval
      | some ins =>
        rw [hg] at heval
        cases ins with
        | jmp tgtPc =>
          dsimp only at heval
          by_cases h3 : (!stopAtExact && fe ≤ tgtPc.toNat &&
              tgtPc.toNat - fe == stopOff) = true
          · rw [ite_eq_left h3] at heval
            exact bit_ba3 h3 fun hns hle hsub =>
              Or.inr (Or.inl ⟨tgtPc, rfl, bit_not_eq_false hns, of_decide_eq_true hle,
                beq_iff_eq.mp hsub, Option.some.inj heval⟩)
          · rw [ite_eq_right h3] at heval; cases heval
        | _ => dsimp only at heval; exact Or.inr (Or.inr (hEqOpt rfl heval))

private theorem bitBodyOutcome_prepend {P : Prog} {ns fe : Nat} {sIdx : Slot} {stopOff : Nat}
    {hi0 mem0 : ByteArray} {hmem0 : mem0.size < USize.size} {stEnd : BitSymState}
    {pc pc1 : USize} {hi mem hi1 mem1 : ByteArray}
    (hs1 : LocalSteps P pc hi mem pc1 hi1 mem1)
    (hrec : BitBodyOutcome P ns fe sIdx stopOff hi0 mem0 hmem0 stEnd pc1 hi1 mem1) :
    BitBodyOutcome P ns fe sIdx stopOff hi0 mem0 hmem0 stEnd pc hi mem := by
  rcases hrec with ⟨pc', hi', mem', hpc', hsR, hinv'⟩ |
    ⟨a1, a2, w, pred, arr, arg, fOff, a, v, argVal, pcF, hiF, h1, h2, h3, h4, h5, h6, h7,
     hsF, hszF, hpreF⟩
  · exact Or.inl ⟨pc', hi', mem', hpc', .trans hs1 hsR, hinv'⟩
  · exact Or.inr ⟨a1, a2, w, pred, arr, arg, fOff, a, v, argVal, pcF, hiF,
      h1, h2, h3, h4, h5, h6, h7, .trans hs1 hsF, hszF, hpreF⟩

private theorem evalBitBody_exec {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {ns : Nat} {sIdx : Slot} {stopOff : Nat} {stopAtExact : Bool}
    {hi0 mem0 : ByteArray} {hmem0 : mem0.size < USize.size} {stEnd : BitSymState}
    (hwf : Prog.wf P = true) (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn)
    (hns : ns * 8 ≤ hi0.size) (hhi0 : hi0.size < USize.size) (hstopLt : stopOff < slice.size)
    (hinvLdOk : ∀ sP disp, (sP, disp) ∈ stEnd.invLoads →
      (evalInvD hi0 mem0 hmem0 (.load8 sP disp)).isSome = true)
    (helemLdOk : ∀ wL srcL a, (wL, srcL) ∈ stEnd.elemLoads →
      evalBitAddrD wL srcL hi0 mem0 hmem0 (getSlotD hi0 sIdx) = some a →
      a.toUSize.toNat + wL.bytes ≤ mem0.size)
    (hdstOk : ∀ w dst op a, stEnd.stored = true →
      stEnd.width? = some w → stEnd.dstAddr? = some dst → stEnd.op? = some op →
      evalBitAddrD w dst hi0 mem0 hmem0 (getSlotD hi0 sIdx) = some a →
      a.toUSize.toNat + w.bytes ≤ mem0.size) :
    ∀ (fuel cur : Nat) (st : BitSymState) (pc : USize) (hi mem : ByteArray),
      evalBitBody fn.entry.toNat slice sIdx stopOff stopAtExact fuel cur st = some stEnd →
      pc.toNat = fn.entry.toNat + cur →
      BitSymInv ns sIdx hi0 mem0 hmem0 st hi mem →
      (stopAtExact = false →
        BitBodyOutcome P ns fn.entry.toNat sIdx stopOff hi0 mem0 hmem0 stEnd pc hi mem) ∧
      (stopAtExact = true →
        (cur = stopOff ∧ st = stEnd ∧ BitSymInv ns sIdx hi0 mem0 hmem0 stEnd hi mem) ∨
        BitBodyOutcome P ns fn.entry.toNat sIdx stopOff hi0 mem0 hmem0 stEnd pc hi mem) := by
  have hszSl : slice.size = fn.codeLen.toNat := by rw [hslice, extractSlice_size]
  have hslProps := extractSlice_code_props hbound hslice
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ h; dsimp only [evalBitBody] at h; cases h
  | succ f ih =>
    intro cur st pc hi mem heval hpc hinv
    rcases evalBitBody_step_elim heval with
      ⟨hsT, hcEq, rfl⟩ | ⟨tgtPc, hget, hsF, hle, hsub, rfl⟩ | ⟨ins, st1, hget, hst1, heval1⟩
    · exact ⟨(fun hf => by rw [hf] at hsT; cases hsT), fun _ => Or.inl ⟨hcEq, rfl, hinv⟩⟩
    · obtain ⟨hpcLt, hcode⟩ := code_at_pc hslProps hpc hget
      have hsJmp : LocalSteps P pc hi mem tgtPc.toUSize hi mem :=
        .one hpcLt (hinv.memSz.symm ▸ hmem0) (hinv.hiSz.symm ▸ hhi0) hcode rfl trivial rfl
      have htgtEq : tgtPc.toUSize.toNat = fn.entry.toNat + stopOff := by
        rw [UInt32.toNat_toUSize, ← hsub, Nat.add_sub_of_le hle]
      exact ⟨fun _ => Or.inl ⟨tgtPc.toUSize, hi, mem, htgtEq, hsJmp, hinv⟩,
        fun ht => by rw [ht] at hsF; cases hsF⟩
    · obtain ⟨hpcLt, hcode⟩ := code_at_pc hslProps hpc hget
      have hszSt := And.intro hinv.slotsSz (And.intro hinv.wrSz hinv.wrPreSz)
      have hf1 : st.stored = true → st.scanned = false := fun h => (hinv.memInv.2 h).1
      have hf2 : st.scanned = true → st.stored = false ∧ st.dstAddr? = none := fun h => by
        obtain ⟨hsf, _, _, _, _, _, _, _, _, _, _, hdn, _⟩ := hinv.scanInv h; exact ⟨hsf, hdn⟩
      obtain ⟨s1, s2, s3, f1', f2', _, _, _, _, _, _⟩ := stepBitSym_trace hszSt hf1 hf2 hst1
      obtain ⟨_, _, _, _, _, _, _, el2, il2, stM2, scM2⟩ :=
        evalBitBody_trace ⟨s1, s2, s3⟩ f1' f2' heval1
      have hstepRes := stepBitSym_exec (fn := fn) (slice := slice) hns hhi0 hpcLt hcode hinv
        hst1 (fun sP disp hx => hinvLdOk sP disp (il2 _ hx))
        (fun wL srcL a hx hAE => helemLdOk wL srcL a (el2 _ hx) hAE)
        (fun w dst op a _ hst1T hw1 hda1 hop1 hAE => by
          obtain ⟨hstE, _, hwE, hdaE, hopE⟩ := stM2 hst1T
          exact hdstOk w dst op a hstE (hwE.trans hw1) (hdaE.trans hda1) (hopE.trans hop1) hAE)
      rcases hstepRes with ⟨hi1, mem1, hs1, hinv1⟩ |
        ⟨hsc1, _, w, pred, arr, arg, fOff, a, v, argVal, pcF, hw1, hop1, hAE, hargE, hvLd,
         hprT, hpcF, hsF, hpreF⟩
      · have hcur1Lt : cur + 1 < slice.size := by
          cases f with
          | zero => dsimp only [evalBitBody] at heval1; cases heval1
          | succ f' =>
            rcases evalBitBody_step_elim heval1 with
              ⟨_, hcEq, _⟩ | ⟨_, hget1, _, _, _, _⟩ | ⟨_, _, hget1, _, _⟩
            · rw [hcEq]; exact hstopLt
            · exact bit_getElem?_some_lt hget1
            · exact bit_getElem?_some_lt hget1
        have hpc1Lt : pc.toNat + 1 < P.code.size := by
          rw [hpc, Nat.add_assoc]
          exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left (hszSl ▸ hcur1Lt) _) hbound
        have hpc1E : (pc + 1).toNat = fn.entry.toNat + (cur + 1) := by
          rw [pc_add1_toNat hwf hpc1Lt, hpc, Nat.add_assoc]
        have hrec := ih (cur + 1) st1 (pc + 1) hi1 mem1 heval1 hpc1E hinv1
        exact ⟨fun hf => bitBodyOutcome_prepend hs1 (hrec.1 hf),
          fun ht => (hrec.2 ht).elim
            (fun ⟨hcurE, hstE, hinvE⟩ =>
              Or.inr (Or.inl ⟨pc + 1, hi1, mem1, hcurE ▸ hpc1E, hs1, hstE ▸ hinvE⟩))
            (fun ho => Or.inr (bitBodyOutcome_prepend hs1 ho))⟩
      · obtain ⟨hscE, hstEF, hwE, _, hopE, hpreE⟩ := scM2 hsc1
        have hout : BitBodyOutcome P ns fn.entry.toNat sIdx stopOff hi0 mem0 hmem0
            stEnd pc hi mem :=
          Or.inr ⟨hscE, hstEF, w, pred, arr, arg, fOff, a, v, argVal, pcF, hi,
            hwE.trans hw1, hopE.trans hop1, hAE, hargE, hvLd, hprT, hpcF, hsF, hinv.hiSz,
            fun s hs hu => hpreF s hs (hpreE ▸ hu)⟩
        exact ⟨fun _ => hout, fun _ => Or.inr hout⟩

/-! ## 3. Validator Unpacking & Address/Store-Disjointness Helpers -/

private theorem checkMemBitKernelAt_cases {fns : Array FnInfo} {fn : FnInfo}
    {slice : Array Instr} {liveIn : Array (Array Bool)} {hdr : Nat} {d : MemBitKernelDesc}
    (hchk : checkMemBitKernelAt fns fn slice liveIn hdr = some d) :
    (∃ hinfo stEnd,
      hinfo ∈ matchMemHeaders? fn.entry.toNat slice hdr ∧
      evalBitBody fn.entry.toNat slice hinfo.sIdx hdr false slice.size hinfo.bodyOff
        (initBitSymState fn.numSlots.toNat hinfo.hCmp?) = some stEnd ∧
      BitValProps fn liveIn hdr hinfo.bodyOff hinfo.exitOff hinfo.sIdx hinfo.lim hinfo.inclusive
        false hinfo.hCmp? stEnd d) ∨
    (∃ latch linfo stBody stEnd,
      matchMemRotLatch? fn.entry.toNat slice hdr latch = some linfo ∧
      evalBitBody fn.entry.toNat slice linfo.sIdx linfo.latchOff true slice.size hdr
        (initBitSymState fn.numSlots.toNat none) = some stBody ∧
      stepBitRotLatchSym linfo stBody = some stEnd ∧
      BitValProps fn liveIn hdr hdr linfo.exitOff linfo.sIdx linfo.lim linfo.inclusive
        true linfo.hCmp? stEnd d) := by
  have tryH : ∀ (cands : List MemHeaderInfo),
      tryBitHeaders fn slice liveIn hdr cands = some d →
      ∃ hinfo stEnd, hinfo ∈ cands ∧
        evalBitBody fn.entry.toNat slice hinfo.sIdx hdr false slice.size hinfo.bodyOff
          (initBitSymState fn.numSlots.toNat hinfo.hCmp?) = some stEnd ∧
        BitValProps fn liveIn hdr hinfo.bodyOff hinfo.exitOff hinfo.sIdx hinfo.lim hinfo.inclusive
          false hinfo.hCmp? stEnd d := by
    intro cands; induction cands with
    | nil => intro h; dsimp only [tryBitHeaders] at h; cases h
    | cons hinfo rest ih =>
      intro h; dsimp only [tryBitHeaders] at h
      cases he : evalBitBody fn.entry.toNat slice hinfo.sIdx hdr false slice.size hinfo.bodyOff
          (initBitSymState fn.numSlots.toNat hinfo.hCmp?) with
      | none =>
        rw [he] at h; dsimp only at h; obtain ⟨hi, st, hm, he2, hv2⟩ := ih h
        exact ⟨hi, st, List.mem_cons_of_mem _ hm, he2, hv2⟩
      | some st =>
        rw [he] at h; dsimp only at h
        cases hv : validateBitState fn liveIn hdr hinfo.bodyOff hinfo.exitOff hinfo.sIdx
            hinfo.lim hinfo.inclusive false hinfo.hCmp? st with
        | none =>
          rw [hv] at h; dsimp only at h; obtain ⟨hi, st2, hm, he2, hv2⟩ := ih h
          exact ⟨hi, st2, List.mem_cons_of_mem _ hm, he2, hv2⟩
        | some d' =>
          rw [hv] at h; injection h with heq; subst heq
          exact ⟨hinfo, st, List.mem_cons_self, he, validateBitState_props hv⟩
  dsimp only [checkMemBitKernelAt] at hchk
  by_cases hbad :
      (fn.numSlots.toNat == 0 || decide (65536 < fn.numSlots.toNat) ||
        liveIn.size != slice.size) = true
  · rw [ite_eq_left hbad] at hchk; cases hchk
  · rw [ite_eq_right hbad] at hchk
    cases ht : tryBitHeaders fn slice liveIn hdr (matchMemHeaders? fn.entry.toNat slice hdr) with
    | some d1 => rw [ht] at hchk; injection hchk with he; subst he; exact Or.inl (tryH _ ht)
    | none =>
      rw [ht] at hchk; dsimp only at hchk
      cases hf : findMemRotLatchAux fn.entry.toNat slice hdr (slice.size - hdr) hdr with
      | none => rw [hf] at hchk; cases hchk
      | some linfo =>
        rw [hf] at hchk; dsimp only at hchk; obtain ⟨latch, hm⟩ := findMemRotLatchAux_sound hf
        cases he : evalBitBody fn.entry.toNat slice linfo.sIdx linfo.latchOff true slice.size hdr
            (initBitSymState fn.numSlots.toNat none) with
        | none => rw [he] at hchk; cases hchk
        | some stBody =>
          rw [he] at hchk; dsimp only at hchk
          cases hs : stepBitRotLatchSym linfo stBody with
          | none => rw [hs] at hchk; cases hchk
          | some stEnd =>
            rw [hs] at hchk; dsimp only at hchk
            exact Or.inr ⟨latch, linfo, stBody, stEnd, hm, he, hs, validateBitState_props hchk⟩

private theorem evalBitAddrSpec_slots_agree {g1 g2 : Slot → Option UInt64} {mem : ByteArray}
    {hmem : mem.size < USize.size} {spec : BitAddrSpec} {P : Slot → Prop}
    (hs : AddrSlotsP P spec) (hag : ∀ s, P s → g1 s = g2 s) :
    evalBitAddrSpec? g1 mem hmem spec = evalBitAddrSpec? g2 mem hmem spec := by
  unfold evalBitAddrSpec?; rw [evalInvExpr_slots_agree hs.1 hag]
  cases evalInvExpr g2 mem hmem spec.base with
  | none => rfl
  | some _ =>
    cases ho : spec.off? with
    | none => rfl
    | some eO => dsimp only; rw [evalInvExpr_slots_agree (hs.2 eO ho) hag]

private theorem bitAddrDisjRange_slots_agree {g1 g2 : Slot → Option UInt64}
    {dstStart byteLen : UInt64} {spec : BitAddrSpec} {P : Slot → Prop}
    (hs : AddrSlotsP P spec) (hag : ∀ s, P s → g1 s = g2 s) :
    bitAddrDisjRange g1 dstStart byteLen spec = bitAddrDisjRange g2 dstStart byteLen spec := by
  unfold bitAddrDisjRange; rw [invExprDisjRange_slots_agree hs.1 hag]
  cases ho : spec.off? with
  | none => rfl
  | some eO => dsimp only; rw [invExprDisjRange_slots_agree (hs.2 eO ho) hag]

private theorem evalBitAddrSpec_store_disj {g : Slot → Option UInt64} {mem : ByteArray}
    {w : MemWidth} {off : USize} {val dstStart byteLen : UInt64}
    (hmem : mem.size < USize.size) (hfit : off.toNat + w.bytes ≤ mem.size)
    (hin : dstStart.toNat ≤ off.toNat ∧ off.toNat + w.bytes ≤ dstStart.toNat + byteLen.toNat)
    (hdstFit : dstStart.toNat + byteLen.toNat ≤ mem.size)
    {spec : BitAddrSpec} (hdisj : bitAddrDisjRange g dstStart byteLen spec = true) :
    evalBitAddrSpec? g (storeWidthBA w mem off val hfit hmem)
        (storeWidthBA_size w mem off val hfit hmem ▸ hmem) spec =
      evalBitAddrSpec? g mem hmem spec := by
  unfold bitAddrDisjRange at hdisj
  refine bit_ba2 hdisj fun hd1 hd2 => ?_
  unfold evalBitAddrSpec?; rw [evalInvExpr_store_disj hmem hfit hin hdstFit hd1]
  cases evalInvExpr g mem hmem spec.base with
  | none => rfl
  | some _ =>
    cases ho : spec.off? with
    | none => rfl
    | some eO =>
      rw [ho] at hd2; dsimp only; rw [evalInvExpr_store_disj hmem hfit hin hdstFit hd2]

private theorem evalBitAddrD_of_spec {w : MemWidth} {spec : BitAddrSpec}
    {hi mem : ByteArray} {hmem : mem.size < USize.size} {b o idx : UInt64}
    (h : evalBitAddrSpec? (getSlotOptD hi) mem hmem spec = some (b, o)) :
    evalBitAddrD w spec hi mem hmem idx = some (evalBitAddr w spec b o idx) := by
  unfold evalBitAddrSpec? at h; unfold evalBitAddrD evalInvD
  cases hb : evalInvExpr (getSlotOptD hi) mem hmem spec.base with
  | none => rw [hb] at h; cases h
  | some b' =>
    rw [hb] at h; dsimp only at h
    cases ho : spec.off? with
    | none =>
      rw [ho] at h; dsimp only at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h); rfl
    | some eO =>
      rw [ho] at h; dsimp only at h
      cases heo : evalInvExpr (getSlotOptD hi) mem hmem eO with
      | none => rw [heo] at h; cases h
      | some o' =>
        rw [heo] at h; dsimp only at h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h); dsimp only; rw [heo]

/-! ## 4. Factored `AddrRun`, `BitLoopData`, `BitRemRel` & Per-Op Loop Step -/

private def AddrRun (w : MemWidth) (hiS mem : ByteArray) (hmem : mem.size < USize.size)
    (i0 nU64 : UInt64) (spec : BitAddrSpec) (start : UInt64) : Prop :=
  ∃ b o, evalBitAddrSpec? (getSlotOptD hiS) mem hmem spec = some (b, o) ∧
    checkAddrRangeU64 mem.size.toUInt64 w i0 nU64 b o spec.disp spec.off?.isSome
      spec.off32 = some start

private theorem AddrRun.at_k {w : MemWidth} {hiS hi mem : ByteArray} {hmem : mem.size < USize.size}
    {i0 nU64 start : UInt64} {spec : BitAddrSpec} {ns k : Nat} {wr : Array Bool} {sIdx : Slot}
    (hr : AddrRun w hiS mem hmem i0 nU64 spec start)
    (hinv : bitAddrInvariant wr ns spec = true)
    (hunwr : ∀ s : Slot, s.toNat < ns → wr.getD s.toNat false = false →
      getSlotD hi s = getSlotD hiS s)
    (hk : k < nU64.toNat) (hidx : getSlotD hi sIdx = i0 + UInt64.ofNat k)
    (hidxK : (i0 + UInt64.ofNat k).toNat = i0.toNat + k) :
    (evalBitAddrSpec? (getSlotOptD hi) mem hmem spec).isSome = true ∧
    evalBitAddrD w spec hi mem hmem (getSlotD hi sIdx) =
      some (start + UInt64.ofNat (k * w.bytes)) ∧
    (start + UInt64.ofNat (k * w.bytes)).toUSize.toNat = start.toNat + k * w.bytes ∧
    start.toNat + k * w.bytes + w.bytes ≤ mem.size ∧
    start.toNat + nU64.toNat * w.bytes ≤ mem.size := by
  obtain ⟨b, o, hev, hrg⟩ := hr
  have hag : evalBitAddrSpec? (getSlotOptD hi) mem hmem spec = some (b, o) :=
    (evalBitAddrSpec_slots_agree (bitAddrInvariant_to_slots hinv)
      (fun _ h => congrArg some (hunwr _ h.1 h.2))).trans hev
  obtain ⟨hAE, hUsz, hFit⟩ := checkBitAddrRange_elem hmem hrg hk hidxK
  exact ⟨by rw [hag]; rfl, by rw [evalBitAddrD_of_spec hag, hidx, hAE], hUsz, hFit,
    checkAddrRangeU64_fit hmem hrg⟩

private theorem AddrRun.step_store {w : MemWidth} {hiS mem : ByteArray}
    {hmem : mem.size < USize.size} {i0 nU64 dstStart start val : UInt64} {spec : BitAddrSpec}
    {off : USize} (hfit : off.toNat + w.bytes ≤ mem.size)
    (hin : dstStart.toNat ≤ off.toNat ∧
      off.toNat + w.bytes ≤ dstStart.toNat + (nU64 <<< w.shift.toUInt64).toNat)
    (hdstFit : dstStart.toNat + (nU64 <<< w.shift.toUInt64).toNat ≤ mem.size)
    (hdisj : bitAddrDisjRange (getSlotOptD hiS) dstStart (nU64 <<< w.shift.toUInt64) spec = true)
    (hr : AddrRun w hiS mem hmem i0 nU64 spec start) :
    AddrRun w hiS (storeWidthBA w mem off val hfit hmem)
      (storeWidthBA_size w mem off val hfit hmem ▸ hmem) i0 nU64 spec start := by
  obtain ⟨b, o, hev, hrg⟩ := hr
  exact ⟨b, o, (evalBitAddrSpec_store_disj hmem hfit hin hdstFit hdisj).trans hev,
    by rw [storeWidthBA_size]; exact hrg⟩

private def BitLoopData (P : Prog) (fn : FnInfo) (slice : Array Instr)
    (desc : MemBitKernelDesc) (hiS memS : ByteArray) (i0 nU64 iEnd : UInt64) : Prop :=
  Prog.wf P = true ∧
  fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size ∧
  slice = extractSlice P.code fn ∧
  fn.numSlots.toNat * 8 ≤ hiS.size ∧
  hiS.size < USize.size ∧
  memS.size < USize.size ∧
  i0 = getSlotD hiS desc.sIdx ∧
  (∀ k, k < nU64.toNat →
    (i0 + UInt64.ofNat k).toNat = i0.toNat + k ∧
    stepMemIdx desc.idx32 (i0 + UInt64.ofNat k) = i0 + UInt64.ofNat (k + 1)) ∧
  0 < nU64.toNat ∧
  iEnd = i0 + nU64

private def BitRemRel (desc : MemBitKernelDesc) (hiS memS : ByteArray)
    (hmemS : memS.size < USize.size) (i0 nU64 iEnd : UInt64) (ex : MemBitExit) (iOut : UInt64)
    (memOut : ByteArray) (k rem : Nat) (mem : ByteArray) (hmemSz : mem.size = memS.size) : Prop :=
  have hmem : mem.size < USize.size := hmemSz.symm ▸ hmemS
  match desc.op with
  | .memcpy src =>
    ∃ dst dS sS, desc.dst? = some dst ∧ ex = .done ∧ iOut = iEnd ∧
      AddrRun desc.width hiS mem hmem i0 nU64 dst dS ∧
      AddrRun desc.width hiS mem hmem i0 nU64 src sS ∧
      bitAddrDisjRange (getSlotOptD hiS) dS (nU64 <<< desc.width.shift.toUInt64) dst = true ∧
      bitAddrDisjRange (getSlotOptD hiS) dS (nU64 <<< desc.width.shift.toUInt64) src = true ∧
      ∃ hfitD hfitS, memOut = seqMemCpyBA desc.width (dS.toNat + k * desc.width.bytes)
        (sS.toNat + k * desc.width.bytes) rem mem hmem hfitD hfitS
  | .bitUnary bop src mask =>
    ∃ dst maskV dS sS, desc.dst? = some dst ∧ ex = .done ∧ iOut = iEnd ∧
      AddrRun desc.width hiS mem hmem i0 nU64 dst dS ∧
      AddrRun desc.width hiS mem hmem i0 nU64 src sS ∧
      evalInvD hiS mem hmem mask = some maskV ∧
      bitAddrDisjRange (getSlotOptD hiS) dS (nU64 <<< desc.width.shift.toUInt64) dst = true ∧
      bitAddrDisjRange (getSlotOptD hiS) dS (nU64 <<< desc.width.shift.toUInt64) src = true ∧
      invExprDisjRange (getSlotOptD hiS) dS (nU64 <<< desc.width.shift.toUInt64) mask = true ∧
      ∃ (dOff sOff : USize) (hfitD hfitS : _),
        dOff.toNat = dS.toNat + k * desc.width.bytes ∧
        sOff.toNat = sS.toNat + k * desc.width.bytes ∧
        memOut = membitUnaryLoopCore desc.width bop maskV dOff sOff rem mem hmem hfitD hfitS
  | .bitBinary bop srcA srcB =>
    ∃ dst dS aS bS, desc.dst? = some dst ∧ ex = .done ∧ iOut = iEnd ∧
      AddrRun desc.width hiS mem hmem i0 nU64 dst dS ∧
      AddrRun desc.width hiS mem hmem i0 nU64 srcA aS ∧
      AddrRun desc.width hiS mem hmem i0 nU64 srcB bS ∧
      bitAddrDisjRange (getSlotOptD hiS) dS (nU64 <<< desc.width.shift.toUInt64) dst = true ∧
      bitAddrDisjRange (getSlotOptD hiS) dS (nU64 <<< desc.width.shift.toUInt64) srcA = true ∧
      bitAddrDisjRange (getSlotOptD hiS) dS (nU64 <<< desc.width.shift.toUInt64) srcB = true ∧
      ∃ (dOff aOff bOff : USize) (hfitD hfitA hfitB : _),
        dOff.toNat = dS.toNat + k * desc.width.bytes ∧
        aOff.toNat = aS.toNat + k * desc.width.bytes ∧
        bOff.toNat = bS.toNat + k * desc.width.bytes ∧
        memOut = membitBinaryLoopCore desc.width bop dOff aOff bOff rem mem hmem hfitD hfitA hfitB
  | .bitScan pred arr arg _ =>
    ∃ argV arrStart, desc.dst? = none ∧ mem = memS ∧ memOut = memS ∧
      AddrRun desc.width hiS mem hmem i0 nU64 arr arrStart ∧
      evalInvD hiS mem hmem arg = some argV ∧
      ∃ (aOff : USize) (hfitA : _),
        aOff.toNat = arrStart.toNat + k * desc.width.bytes ∧
        match membitScanLoopCore desc.width pred argV aOff k rem mem hmem hfitA with
        | some j => ex = .found ∧ iOut = i0 + UInt64.ofNat j
        | none => ex = .done ∧ iOut = iEnd

private def BitLoopGoal (P : Prog) (fn : FnInfo) (liveIn : Array (Array Bool))
    (desc : MemBitKernelDesc) (hiS : ByteArray) (ex : MemBitExit) (iOut : UInt64)
    (memOut : ByteArray) (pc : USize) (hi mem : ByteArray) : Prop :=
  ∃ pcEnd hiEnd,
    pcEnd.toNat = fn.entry.toNat + desc.targetOff ex ∧
    LocalSteps P pc hi mem pcEnd hiEnd memOut ∧
    hiEnd.size = hiS.size ∧
    ∀ s : Slot, s.toNat < fn.numSlots.toNat →
      (liveIn.getD (desc.targetOff ex) #[]).getD s.toNat false = true →
      getSlotD hiEnd s = if s = desc.sIdx then iOut else getSlotD hiS s

private theorem loadWidthBA_congr {w : MemWidth} {m : ByteArray} {o1 o2 : USize}
    {h1 : o1.toNat + w.bytes ≤ m.size} {h2 : o2.toNat + w.bytes ≤ m.size}
    {hsz : m.size < USize.size} (ho : o1 = o2) :
    loadWidthBA w m o1 h1 hsz = loadWidthBA w m o2 h2 hsz := by subst ho; rfl

private theorem storeWidthBA_congr {w : MemWidth} {m : ByteArray} {o1 o2 : USize}
    {v1 v2 : UInt64} {h1 : o1.toNat + w.bytes ≤ m.size} {h2 : o2.toNat + w.bytes ≤ m.size}
    {hsz : m.size < USize.size} (ho : o1 = o2) (hv : v1 = v2) :
    storeWidthBA w m o1 v1 h1 hsz = storeWidthBA w m o2 v2 h2 hsz := by subst ho; subst hv; rfl

private theorem membitUnaryLoopCore_congr {w : MemWidth} {op : BitOp} {mask : UInt64}
    {d1 d2 s1 s2 : USize} {rem : Nat} {m1 m2 : ByteArray}
    {h1 : m1.size < USize.size} {h2 : m2.size < USize.size}
    {hd1 : d1.toNat + rem * w.bytes ≤ m1.size} {hd2 : d2.toNat + rem * w.bytes ≤ m2.size}
    {hs1 : s1.toNat + rem * w.bytes ≤ m1.size} {hs2 : s2.toNat + rem * w.bytes ≤ m2.size}
    (hd : d1 = d2) (hs : s1 = s2) (hm : m1 = m2) :
    membitUnaryLoopCore w op mask d1 s1 rem m1 h1 hd1 hs1 =
      membitUnaryLoopCore w op mask d2 s2 rem m2 h2 hd2 hs2 := by
  subst hd; subst hs; subst hm; rfl

private theorem membitBinaryLoopCore_congr {w : MemWidth} {op : BitOp}
    {d1 d2 a1 a2 b1 b2 : USize} {rem : Nat} {m1 m2 : ByteArray}
    {h1 : m1.size < USize.size} {h2 : m2.size < USize.size}
    {hd1 : d1.toNat + rem * w.bytes ≤ m1.size} {hd2 : d2.toNat + rem * w.bytes ≤ m2.size}
    {ha1 : a1.toNat + rem * w.bytes ≤ m1.size} {ha2 : a2.toNat + rem * w.bytes ≤ m2.size}
    {hb1 : b1.toNat + rem * w.bytes ≤ m1.size} {hb2 : b2.toNat + rem * w.bytes ≤ m2.size}
    (hd : d1 = d2) (ha : a1 = a2) (hb : b1 = b2) (hm : m1 = m2) :
    membitBinaryLoopCore w op d1 a1 b1 rem m1 h1 hd1 ha1 hb1 =
      membitBinaryLoopCore w op d2 a2 b2 rem m2 h2 hd2 ha2 hb2 := by
  subst hd; subst ha; subst hb; subst hm; rfl

private theorem bitRemRel_zero_done {desc hiS memS hmemS i0 nU64 iEnd ex iOut memOut k mem hmemSz}
    (hrem : BitRemRel desc hiS memS hmemS i0 nU64 iEnd ex iOut memOut k 0 mem hmemSz) :
    ex = .done ∧ iOut = iEnd ∧ memOut = mem := by
  unfold BitRemRel at hrem
  cases hOp : desc.op with
  | memcpy _ =>
    rw [hOp] at hrem; dsimp only at hrem
    obtain ⟨_, _, _, _, hex, hio, _, _, _, _, _, _, hmo⟩ := hrem; exact ⟨hex, hio, hmo⟩
  | bitUnary _ _ _ =>
    rw [hOp] at hrem; dsimp only at hrem
    obtain ⟨_, _, _, _, _, hex, hio, _, _, _, _, _, _, _, _, _, _, _, _, hmo⟩ := hrem
    rw [membitUnaryLoopCore_zero] at hmo; exact ⟨hex, hio, hmo⟩
  | bitBinary _ _ _ =>
    rw [hOp] at hrem; dsimp only at hrem
    obtain ⟨_, _, _, _, _, hex, hio, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hmo⟩ := hrem
    rw [membitBinaryLoopCore_zero] at hmo; exact ⟨hex, hio, hmo⟩
  | bitScan _ _ _ _ =>
    rw [hOp] at hrem; dsimp only at hrem
    obtain ⟨_, _, _, hmS, hmo, _, _, _, _, _, hsc⟩ := hrem
    rw [membitScanLoopCore_zero] at hsc; exact ⟨hsc.1, hsc.2, hmo.trans hmS.symm⟩

private def BitBodyEq (stBody stEnd : BitSymState) : Prop :=
  stBody.stored = stEnd.stored ∧ stBody.scanned = stEnd.scanned ∧
  stBody.width? = stEnd.width? ∧ stBody.dstAddr? = stEnd.dstAddr? ∧
  stBody.op? = stEnd.op? ∧ stBody.elemLoads = stEnd.elemLoads ∧
  stBody.invLoads = stEnd.invLoads ∧
  (stBody.scanned = true → stBody.writtenPreScan = stEnd.writtenPreScan)

private def BitIterOut (fn : FnInfo) (liveIn : Array (Array Bool)) (desc : MemBitKernelDesc)
    (hiS memS : ByteArray) (hmemS : memS.size < USize.size) (i0 nU64 iEnd : UInt64)
    (ex : MemBitExit) (iOut : UInt64) (memOut : ByteArray) (sIdx : Slot)
    (stBody : BitSymState) (k rem' : Nat) (hi mem : ByteArray)
    (hmem : mem.size < USize.size) : Prop :=
  (∀ sP disp, (sP, disp) ∈ stBody.invLoads →
    (evalInvD hi mem hmem (.load8 sP disp)).isSome = true) ∧
  (∀ wL srcL a, (wL, srcL) ∈ stBody.elemLoads →
    evalBitAddrD wL srcL hi mem hmem (getSlotD hi sIdx) = some a →
    a.toUSize.toNat + wL.bytes ≤ mem.size) ∧
  (∀ w dst op a, stBody.stored = true → stBody.width? = some w →
    stBody.dstAddr? = some dst → stBody.op? = some op →
    evalBitAddrD w dst hi mem hmem (getSlotD hi sIdx) = some a →
    a.toUSize.toNat + w.bytes ≤ mem.size) ∧
  (∀ {hi' mem'}, BitSymInv fn.numSlots.toNat sIdx hi mem hmem stBody hi' mem' →
    ∃ hmem'Sz : mem'.size = memS.size,
      BitRemRel desc hiS memS hmemS i0 nU64 iEnd ex iOut memOut (k + 1) rem' mem' hmem'Sz) ∧
  (∀ {w pred arr arg fOff a v argV} {pcF : USize} {hiF : ByteArray},
    stBody.scanned = true → stBody.stored = false →
    stBody.width? = some w → stBody.op? = some (.bitScan pred arr arg fOff) →
    evalBitAddrD w arr hi mem hmem (getSlotD hi sIdx) = some a →
    evalInvD hi mem hmem arg = some argV →
    (∃ hfit : a.toUSize.toNat + w.bytes ≤ mem.size, v = loadWidthBA w mem a.toUSize hfit hmem) →
    evalBitScanPred pred v argV = true →
    pcF.toNat = fn.entry.toNat + fOff →
    hiF.size = hi.size →
    (∀ s : Slot, s.toNat < fn.numSlots.toNat → stBody.writtenPreScan.getD s.toNat false = false →
      getSlotD hiF s = getSlotD hi s) →
    ex = .found ∧ iOut = i0 + UInt64.ofNat k ∧ memOut = mem ∧
    pcF.toNat = fn.entry.toNat + desc.targetOff ex ∧
    ∀ s : Slot, s.toNat < fn.numSlots.toNat →
      (liveIn.getD (desc.targetOff ex) #[]).getD s.toNat false = true →
      getSlotD hiF s = if s = desc.sIdx then iOut else getSlotD hiS s)

private theorem bit_store_inv_unpack {ns : Nat} {sIdx : Slot} {hi mem hi' mem' : ByteArray}
    {hmem : mem.size < USize.size} {stBody stEnd : BitSymState} {desc : MemBitKernelDesc}
    {dst : BitAddrSpec} {dAddr : UInt64}
    (hBodyEq : BitBodyEq stBody stEnd)
    (hstOrSc : stEnd.stored = true ∨ stEnd.scanned = true)
    (hwSome : stEnd.width? = some desc.width)
    (hdstEq : stEnd.dstAddr? = desc.dst?)
    (hopSome : stEnd.op? = some desc.op)
    (hd : desc.dst? = some dst)
    (hne : ∀ p a g f, desc.op ≠ .bitScan p a g f)
    (hdEval : evalBitAddrD desc.width dst hi mem hmem (getSlotD hi sIdx) = some dAddr)
    (hinv' : BitSymInv ns sIdx hi mem hmem stBody hi' mem') :
    ∃ (res : UInt64) (hfitA : dAddr.toUSize.toNat + desc.width.bytes ≤ mem.size),
      evalBitOpResD desc.width desc.op sIdx hi mem hmem = some res ∧
      mem' = storeWidthBA desc.width mem dAddr.toUSize res hfitA hmem := by
  have hstT : stBody.stored = true := by
    rcases hstOrSc with hst | hsc
    · exact hBodyEq.1.trans hst
    · exfalso
      obtain ⟨_, _, _, pred, arr, arg, fOff, _, _, _, _, _, hopS, _⟩ :=
        hinv'.scanInv (hBodyEq.2.1.trans hsc)
      exact hne pred arr arg fOff
        (Option.some.inj ((hBodyEq.2.2.2.2.1.symm.trans hopS).symm.trans hopSome)).symm
  obtain ⟨_, w, dst', op', a, res, hw, hda, hop', haE, hresE, hfitA, hmem'Eq⟩ := hinv'.memInv.2 hstT
  rw [hBodyEq.2.2.1, hwSome] at hw; cases Option.some.inj hw
  rw [hBodyEq.2.2.2.1, hdstEq, hd] at hda; cases Option.some.inj hda
  rw [hBodyEq.2.2.2.2.1, hopSome] at hop'; cases Option.some.inj hop'
  rw [hdEval] at haE; cases Option.some.inj haE
  exact ⟨res, hfitA, hresE, hmem'Eq⟩

private theorem bitIter_loads_and_step {fn liveIn desc hiS memS hmemS i0 nU64 iEnd ex iOut memOut}
    {hdr bodyOff exitOff : Nat} {sIdx : Slot} {lim : MemLim} {incl isRot : Bool}
    {hCmp? : Option Slot} {stBody stEnd : BitSymState}
    (hv : BitValProps fn liveIn hdr bodyOff exitOff sIdx lim incl isRot hCmp? stEnd desc)
    (hBodyEq : BitBodyEq stBody stEnd)
    {k rem' : Nat} (hkLt : k < nU64.toNat)
    (hidxK : (i0 + UInt64.ofNat k).toNat = i0.toNat + k)
    {hi mem : ByteArray} (hmemSz : mem.size = memS.size)
    (hidx : getSlotD hi sIdx = i0 + UInt64.ofNat k)
    (hunwr : ∀ s : Slot, s.toNat < fn.numSlots.toNat → stEnd.written.getD s.toNat false = false →
      getSlotD hi s = getSlotD hiS s)
    (hrem : BitRemRel desc hiS memS hmemS i0 nU64 iEnd ex iOut memOut k (rem' + 1) mem hmemSz) :
    BitIterOut fn liveIn desc hiS memS hmemS i0 nU64 iEnd ex iOut memOut sIdx stBody k rem'
      hi mem (hmemSz.symm ▸ hmemS) := by
  have hmem : mem.size < USize.size := hmemSz.symm ▸ hmemS
  have hcov := hv.loadsCov; unfold memBitLoadsCovered at hcov
  refine bit_ba2 hcov fun hcovE hcovI => ?_
  rw [List.all_eq_true] at hcovE hcovI
  have hopI := hv.opInv; have hdstI := hv.dstInv
  have hDstOkOf : ∀ {dst a0}, desc.dst? = some dst →
      evalBitAddrD desc.width dst hi mem hmem (getSlotD hi sIdx) = some a0 →
      a0.toUSize.toNat + desc.width.bytes ≤ mem.size →
      ∀ w dst' op' a, stBody.stored = true → stBody.width? = some w →
        stBody.dstAddr? = some dst' → stBody.op? = some op' →
        evalBitAddrD w dst' hi mem hmem (getSlotD hi sIdx) = some a →
        a.toUSize.toNat + w.bytes ≤ mem.size := fun hd hEv hF _ _ _ _ _ hw hda _ hAE => by
    rw [hBodyEq.2.2.1, hv.widthSome] at hw; cases Option.some.inj hw
    rw [hBodyEq.2.2.2.1, hv.dstEq, hd] at hda; cases Option.some.inj hda
    rw [hEv] at hAE; cases Option.some.inj hAE; exact hF
  have hElOkOf : ∀ {src a0},
      evalBitAddrD desc.width src hi mem hmem (getSlotD hi sIdx) = some a0 →
      a0.toUSize.toNat + desc.width.bytes ≤ mem.size →
      ∀ {wL srcL a}, ((wL == desc.width) && (srcL == src)) = true →
        evalBitAddrD wL srcL hi mem hmem (getSlotD hi sIdx) = some a →
        a.toUSize.toNat + wL.bytes ≤ mem.size := fun {_ _} hEv hF {_ _ _} hc hAE =>
    bit_ba2 hc fun hwB hsB => by
      cases memWidth_eq_of_beq hwB; cases bitAddrSpec_eq_of_beq hsB
      rw [hEv] at hAE; cases Option.some.inj hAE; exact hF
  unfold BitIterOut
  cases hOp : desc.op with
  | memcpy src =>
    unfold BitRemRel at hrem; rw [hOp] at hrem hcovE hcovI hopI; dsimp only at hrem
    obtain ⟨dst, dS, sS, hd, hex, hio, hrd, hrs, hdd, hds, hfd, hfs, hmo⟩ := hrem
    obtain ⟨hdSome, hdEval, hdUsz, hdFit, hdAll⟩ :=
      hrd.at_k (hdstI.2.1 dst hd) hunwr hkLt hidx hidxK
    obtain ⟨hsSome, hsEval, hsUsz, hsFit, _⟩ := hrs.at_k hopI hunwr hkLt hidx hidxK
    have hblEq := bit_shl_width_nat hmem hdAll
    refine ⟨fun sP disp hx => ?_,
      fun wL srcL a hx => hElOkOf hsEval (hsUsz.symm ▸ hsFit)
        (hcovE (wL, srcL) (hBodyEq.2.2.2.2.2.1 ▸ hx)),
      hDstOkOf hd hdEval (hdUsz.symm ▸ hdFit), fun {hi' mem'} hinv' => ?_,
      fun _ _ _ hop' _ _ _ _ _ _ _ => by rw [hBodyEq.2.2.2.2.1, hv.opSome, hOp] at hop'; cases hop'⟩
    · have hc := hcovI (sP, disp) (hBodyEq.2.2.2.2.2.2.1 ▸ hx); rw [hd] at hc
      exact ((Bool.or_eq_true _ _).mp hc).elim (fun h => bitAddrHasLoad8_eval_isSome h hdSome)
        (fun h => bitAddrHasLoad8_eval_isSome h hsSome)
    · obtain ⟨res, hfitA, hresE, hmem'Eq⟩ := bit_store_inv_unpack hBodyEq hv.stOrSc hv.widthSome
        hv.dstEq hv.opSome hd (fun _ _ _ _ h => by rw [hOp] at h; cases h) hdEval hinv'
      rw [hOp] at hresE; unfold evalBitOpResD at hresE; dsimp only at hresE
      rw [hsEval] at hresE; dsimp only at hresE
      have hsFit' : (sS + UInt64.ofNat (k * desc.width.bytes)).toUSize.toNat + desc.width.bytes ≤
          mem.size := hsUsz.symm ▸ hsFit
      rw [dite_eq_left hsFit'] at hresE; cases Option.some.inj hresE; subst hmem'Eq
      obtain ⟨hinR, hdstF⟩ := bit_inRange_step hkLt hdUsz hblEq hdAll
      obtain ⟨hEqD, hModD⟩ := bit_ofNat_usize_eq hmem hdUsz hdFit
      obtain ⟨hEqS, hModS⟩ := bit_ofNat_usize_eq hmem hsUsz hsFit
      refine ⟨hinv'.memSz.trans hmemSz, ?_⟩; unfold BitRemRel; rw [hOp]
      refine ⟨dst, dS, sS, hd, hex, hio, hrd.step_store hfitA hinR hdstF hdd,
        hrs.step_store hfitA hinR hdstF hds, hdd, hds,
        by rw [storeWidthBA_size]; exact bit_fit_next hfd,
        by rw [storeWidthBA_size]; exact bit_fit_next hfs, ?_⟩
      dsimp only [seqMemCpyBA] at hmo; rw [hmo]
      exact seqMemCpyBA_congr (bit_k1_mul dS.toNat k) (bit_k1_mul sS.toNat k) rfl
        (storeWidthBA_congr hEqD.symm (loadWidthBA_congr (h1 := hModS.symm ▸ hsFit) hEqS.symm))
  | bitUnary bop src mask =>
    unfold BitRemRel at hrem; rw [hOp] at hrem hcovE hcovI hopI; dsimp only at hrem
    refine bit_ba2 hopI fun hsrcI hmaskI => ?_
    obtain ⟨dst, mV, dS, sS, hd, hex, hio, hrd, hrs, hem, hdd, hds, hdm,
      dOff, sOff, hfd, hfs, hdOff, hsOff, hmo⟩ := hrem
    obtain ⟨hdSome, hdEval, hdUsz, hdFit, hdAll⟩ :=
      hrd.at_k (hdstI.2.1 dst hd) hunwr hkLt hidx hidxK
    obtain ⟨hsSome, hsEval, hsUsz, hsFit, _⟩ := hrs.at_k hsrcI hunwr hkLt hidx hidxK
    have hem' : evalInvD hi mem hmem mask = some mV :=
      (evalInvExpr_slots_agree (invExprInvariant_to_slots hmaskI)
        (fun _ h => congrArg some (hunwr _ h.1 h.2))).trans hem
    have hblEq := bit_shl_width_nat hmem hdAll
    refine ⟨fun sP disp hx => ?_,
      fun wL srcL a hx => hElOkOf hsEval (hsUsz.symm ▸ hsFit)
        (hcovE (wL, srcL) (hBodyEq.2.2.2.2.2.1 ▸ hx)),
      hDstOkOf hd hdEval (hdUsz.symm ▸ hdFit), fun {hi' mem'} hinv' => ?_,
      fun _ _ _ hop' _ _ _ _ _ _ _ => by rw [hBodyEq.2.2.2.2.1, hv.opSome, hOp] at hop'; cases hop'⟩
    · have hc := hcovI (sP, disp) (hBodyEq.2.2.2.2.2.2.1 ▸ hx); rw [hd] at hc
      rcases (Bool.or_eq_true _ _).mp hc with h1 | h23
      · exact bitAddrHasLoad8_eval_isSome h1 hdSome
      · exact ((Bool.or_eq_true _ _).mp h23).elim (fun h => bitAddrHasLoad8_eval_isSome h hsSome)
          (fun h => invExprHasLoad8_eval_isSome h (by unfold evalInvD at hem'; rw [hem']; rfl))
    · obtain ⟨res, hfitA, hresE, hmem'Eq⟩ := bit_store_inv_unpack hBodyEq hv.stOrSc hv.widthSome
        hv.dstEq hv.opSome hd (fun _ _ _ _ h => by rw [hOp] at h; cases h) hdEval hinv'
      rw [hOp] at hresE; unfold evalBitOpResD at hresE; dsimp only at hresE
      rw [hsEval, hem'] at hresE; dsimp only at hresE
      have hsFit' : (sS + UInt64.ofNat (k * desc.width.bytes)).toUSize.toNat + desc.width.bytes ≤
          mem.size := hsUsz.symm ▸ hsFit
      rw [dite_eq_left hsFit'] at hresE; cases Option.some.inj hresE; subst hmem'Eq
      obtain ⟨hinR, hdstF⟩ := bit_inRange_step hkLt hdUsz hblEq hdAll
      have hdNext := bit_step_off_next hmem hdOff hdFit
      have hsNext := bit_step_off_next hmem hsOff hsFit
      refine ⟨hinv'.memSz.trans hmemSz, ?_⟩; unfold BitRemRel; rw [hOp]
      refine ⟨dst, mV, dS, sS, hd, hex, hio, hrd.step_store hfitA hinR hdstF hdd,
        hrs.step_store hfitA hinR hdstF hds,
        (evalInvExpr_store_disj hmem hfitA hinR hdstF hdm).trans hem,
        hdd, hds, hdm, dOff + desc.width.bytes.toUSize, sOff + desc.width.bytes.toUSize,
        by rw [hdNext, storeWidthBA_size]; exact bit_fit_next (hdOff ▸ hfd),
        by rw [hsNext, storeWidthBA_size]; exact bit_fit_next (hsOff ▸ hfs), hdNext, hsNext, ?_⟩
      rw [membitUnaryLoopCore_succ] at hmo; dsimp only at hmo; rw [hmo]
      exact membitUnaryLoopCore_congr rfl rfl (storeWidthBA_congr
        (usize_eq_of_toNat_eq (hdOff.trans hdUsz.symm))
        (congrArg (fun x => evalBitOp bop x mV) (loadWidthBA_congr (h1 := bit_fit_step_cur hfs)
          (usize_eq_of_toNat_eq (hsOff.trans hsUsz.symm)))))
  | bitBinary bop srcA srcB =>
    unfold BitRemRel at hrem; rw [hOp] at hrem hcovE hcovI hopI; dsimp only at hrem
    refine bit_ba2 hopI fun hAI hBI => ?_
    obtain ⟨dst, dS, aS, bS, hd, hex, hio, hrd, hra, hrb, hdd, hda, hdb,
      dOff, aOff, bOff, hfd, hfa, hfb, hdOff, haOff, hbOff, hmo⟩ := hrem
    obtain ⟨hdSome, hdEval, hdUsz, hdFit, hdAll⟩ :=
      hrd.at_k (hdstI.2.1 dst hd) hunwr hkLt hidx hidxK
    obtain ⟨haSome, haEval, haUsz, haFit, _⟩ := hra.at_k hAI hunwr hkLt hidx hidxK
    obtain ⟨hbSome, hbEval, hbUsz, hbFit, _⟩ := hrb.at_k hBI hunwr hkLt hidx hidxK
    have hblEq := bit_shl_width_nat hmem hdAll
    refine ⟨fun sP disp hx => ?_, fun wL srcL a hx hAE => ?_,
      hDstOkOf hd hdEval (hdUsz.symm ▸ hdFit), fun {hi' mem'} hinv' => ?_,
      fun _ _ _ hop' _ _ _ _ _ _ _ => by rw [hBodyEq.2.2.2.2.1, hv.opSome, hOp] at hop'; cases hop'⟩
    · have hc := hcovI (sP, disp) (hBodyEq.2.2.2.2.2.2.1 ▸ hx); rw [hd] at hc
      rcases (Bool.or_eq_true _ _).mp hc with h1 | h23
      · exact bitAddrHasLoad8_eval_isSome h1 hdSome
      · exact ((Bool.or_eq_true _ _).mp h23).elim (fun h => bitAddrHasLoad8_eval_isSome h haSome)
          (fun h => bitAddrHasLoad8_eval_isSome h hbSome)
    · exact bit_ba2 (hcovE (wL, srcL) (hBodyEq.2.2.2.2.2.1 ▸ hx)) fun hwB hsB => by
        cases memWidth_eq_of_beq hwB
        rcases (Bool.or_eq_true _ _).mp hsB with h1 | h2
        · cases bitAddrSpec_eq_of_beq h1; rw [haEval] at hAE; cases Option.some.inj hAE
          rw [haUsz]; exact haFit
        · cases bitAddrSpec_eq_of_beq h2; rw [hbEval] at hAE; cases Option.some.inj hAE
          rw [hbUsz]; exact hbFit
    · obtain ⟨res, hfitA, hresE, hmem'Eq⟩ := bit_store_inv_unpack hBodyEq hv.stOrSc hv.widthSome
        hv.dstEq hv.opSome hd (fun _ _ _ _ h => by rw [hOp] at h; cases h) hdEval hinv'
      rw [hOp] at hresE; unfold evalBitOpResD at hresE; dsimp only at hresE
      rw [haEval, hbEval] at hresE; dsimp only at hresE
      have haFit' : (aS + UInt64.ofNat (k * desc.width.bytes)).toUSize.toNat + desc.width.bytes ≤
          mem.size := haUsz.symm ▸ haFit
      have hbFit' : (bS + UInt64.ofNat (k * desc.width.bytes)).toUSize.toNat + desc.width.bytes ≤
          mem.size := hbUsz.symm ▸ hbFit
      rw [dite_eq_left haFit', dite_eq_left hbFit'] at hresE; cases Option.some.inj hresE
      subst hmem'Eq
      obtain ⟨hinR, hdstF⟩ := bit_inRange_step hkLt hdUsz hblEq hdAll
      have hdNext := bit_step_off_next hmem hdOff hdFit
      have haNext := bit_step_off_next hmem haOff haFit
      have hbNext := bit_step_off_next hmem hbOff hbFit
      refine ⟨hinv'.memSz.trans hmemSz, ?_⟩; unfold BitRemRel; rw [hOp]
      refine ⟨dst, dS, aS, bS, hd, hex, hio, hrd.step_store hfitA hinR hdstF hdd,
        hra.step_store hfitA hinR hdstF hda, hrb.step_store hfitA hinR hdstF hdb, hdd, hda, hdb,
        dOff + desc.width.bytes.toUSize, aOff + desc.width.bytes.toUSize,
        bOff + desc.width.bytes.toUSize,
        by rw [hdNext, storeWidthBA_size]; exact bit_fit_next (hdOff ▸ hfd),
        by rw [haNext, storeWidthBA_size]; exact bit_fit_next (haOff ▸ hfa),
        by rw [hbNext, storeWidthBA_size]; exact bit_fit_next (hbOff ▸ hfb),
        hdNext, haNext, hbNext, ?_⟩
      rw [membitBinaryLoopCore_succ] at hmo; dsimp only at hmo; rw [hmo]
      exact membitBinaryLoopCore_congr rfl rfl rfl (storeWidthBA_congr
        (usize_eq_of_toNat_eq (hdOff.trans hdUsz.symm))
        (by rw [loadWidthBA_congr (h1 := bit_fit_step_cur hfa) (h2 := haFit')
              (usize_eq_of_toNat_eq (haOff.trans haUsz.symm)),
            loadWidthBA_congr (h1 := bit_fit_step_cur hfb) (h2 := hbFit')
              (usize_eq_of_toNat_eq (hbOff.trans hbUsz.symm))]))
  | bitScan pred arr arg fOff =>
    unfold BitRemRel at hrem; rw [hOp] at hrem hcovE hcovI hopI; dsimp only at hrem
    refine bit_ba2 hopI fun hArrI hArgI => ?_
    obtain ⟨argV, aS, hd, hmemEqS, hmo, hra, heg, aOff, hfa, haOff, hsc⟩ := hrem
    subst hmemEqS
    obtain ⟨haSome, haEval, haUsz, haFit, _⟩ := hra.at_k hArrI hunwr hkLt hidx hidxK
    have heg' : evalInvD hi mem hmem arg = some argV :=
      (evalInvExpr_slots_agree (invExprInvariant_to_slots hArgI)
        (fun _ h => congrArg some (hunwr _ h.1 h.2))).trans heg
    have hEqA : aOff = (aS + UInt64.ofNat (k * desc.width.bytes)).toUSize :=
      usize_eq_of_toNat_eq (haOff.trans haUsz.symm)
    refine ⟨fun sP disp hx => ?_,
      fun wL srcL a hx => hElOkOf haEval (haUsz.symm ▸ haFit)
        (hcovE (wL, srcL) (hBodyEq.2.2.2.2.2.1 ▸ hx)),
      (fun _ _ _ _ _ _ hda _ _ => by rw [hBodyEq.2.2.2.1, hv.dstEq, hd] at hda; cases hda),
      fun {hi' mem'} hinv' => ?_,
      fun {w' pred' arr' arg' fOff' a' v' argV' pcF hiF} hscB _ hw' hop' haE' hargE' hvLd' hprT
          hpcF _ hpreF => ?_⟩
    · have hc := hcovI (sP, disp) (hBodyEq.2.2.2.2.2.2.1 ▸ hx)
      rw [hd] at hc; dsimp only at hc; rw [Bool.false_or] at hc
      exact ((Bool.or_eq_true _ _).mp hc).elim (fun h => bitAddrHasLoad8_eval_isSome h haSome)
        (fun h => invExprHasLoad8_eval_isSome h (by unfold evalInvD at heg'; rw [heg']; rfl))
    · have hscT : stBody.scanned = true := by
        rcases hv.stOrSc with hst | hsc'
        · exfalso; obtain ⟨_, _, _, _, _, _, _, hda', _⟩ := hinv'.memInv.2 (hBodyEq.1.trans hst)
          rw [hBodyEq.2.2.2.1, hv.dstEq, hd] at hda'; cases hda'
        · exact hBodyEq.2.1.trans hsc'
      obtain ⟨_, hmem'Eq, w', pred', arr', arg', fOff', a', v', argV', hw', _, hop', haE', hargE',
        ⟨_, hv'⟩, hprF⟩ := hinv'.scanInv hscT
      rw [hBodyEq.2.2.1, hv.widthSome] at hw'; cases Option.some.inj hw'
      rw [hBodyEq.2.2.2.2.1, hv.opSome, hOp] at hop'; cases Option.some.inj hop'
      rw [haEval] at haE'; cases Option.some.inj haE'
      rw [heg'] at hargE'; cases Option.some.inj hargE'
      have hvEq : loadWidthBA desc.width mem aOff (bit_fit_step_cur hfa) hmem = v' :=
        (loadWidthBA_congr hEqA).trans hv'.symm
      have haNext := bit_step_off_next hmem haOff haFit
      refine ⟨hmem'Eq ▸ rfl, ?_⟩; unfold BitRemRel; rw [hOp]
      refine ⟨argV, aS, hd, hmem'Eq, hmo, hmem'Eq ▸ hra, hmem'Eq ▸ heg,
        aOff + desc.width.bytes.toUSize,
        by rw [hmem'Eq, haNext]; exact bit_fit_next (haOff ▸ hfa), haNext, ?_⟩
      rw [membitScanLoopCore_succ] at hsc; dsimp only at hsc
      rw [hvEq, hprF, ite_eq_right Bool.false_ne_true] at hsc; subst hmem'Eq; exact hsc
    · rw [hBodyEq.2.2.1, hv.widthSome] at hw'; cases Option.some.inj hw'
      rw [hBodyEq.2.2.2.2.1, hv.opSome, hOp] at hop'; cases Option.some.inj hop'
      rw [haEval] at haE'; cases Option.some.inj haE'
      rw [heg'] at hargE'; cases Option.some.inj hargE'
      obtain ⟨_, hv'⟩ := hvLd'
      have hvEq : loadWidthBA desc.width mem aOff (bit_fit_step_cur hfa) hmem = v' :=
        (loadWidthBA_congr hEqA).trans hv'.symm
      rw [membitScanLoopCore_succ] at hsc; dsimp only at hsc
      rw [hvEq, hprT, ite_eq_left rfl] at hsc
      obtain ⟨hexF, hiOutF⟩ := hsc
      obtain ⟨_, _, hlivePre⟩ := hv.scanLive pred arr arg fOff hOp
      have htg : desc.targetOff ex = fOff := by
        rw [hexF]; unfold MemBitKernelDesc.targetOff; rw [hOp]
      refine ⟨hexF, hiOutF, hmo, htg ▸ hpcF, fun s hs hlv => ?_⟩
      rw [htg] at hlv; obtain ⟨hpreS, hwrS⟩ := hlivePre s.toNat hs hlv
      rw [hpreF s hs (by rw [hBodyEq.2.2.2.2.2.2.2 hscB]; exact hpreS)]
      by_cases hsi : s = desc.sIdx
      · subst hsi; rw [ite_eq_left rfl, hv.sIdxEq, hidx, hiOutF]
      · rw [ite_eq_right hsi]
        exact hunwr s hs (hwrS (fun h => hsi (hv.sIdxEq ▸ UInt16.toNat.inj h)))

private theorem bitSymVal_beq_inv_slot {v : BitSymVal} {s : Slot}
    (h : (v == .inv (.slot s)) = true) : v = .inv (.slot s) := by
  cases v with
  | inv e =>
    cases e with
    | slot s' => exact congrArg (BitSymVal.inv ∘ InvExpr.slot) (beq_iff_eq.mp h)
    | _ => cases h
  | _ => cases h

private theorem stepBitRotLatchSym_props {fn liveIn desc} {hdr latch : Nat}
    {slice : Array Instr} {linfo : MemRotLatchInfo} {stBody stEnd : BitSymState}
    (hm : matchMemRotLatch? fn.entry.toNat slice hdr latch = some linfo)
    (heval : evalBitBody fn.entry.toNat slice linfo.sIdx linfo.latchOff true slice.size hdr
      (initBitSymState fn.numSlots.toNat none) = some stBody)
    (hsym : stepBitRotLatchSym linfo stBody = some stEnd)
    (hv : BitValProps fn liveIn hdr hdr linfo.exitOff linfo.sIdx linfo.lim linfo.inclusive
      true linfo.hCmp? stEnd desc) :
    BitBodyEq stBody stEnd ∧
    (∀ v, stBody.written.getD v false = true → stEnd.written.getD v false = true) ∧
    (∀ hc, linfo.hCmp? = some hc → stEnd.written.getD hc.toNat false = true) ∧
    (linfo.isIncJlt = true →
      stBody.slots.getD linfo.sIdx.toNat .unk = .inv (.slot linfo.sIdx) ∧ desc.idx32 = false ∧
      stEnd.written.getD linfo.sIdx.toNat false = true) ∧
    (linfo.isIncJlt = false →
      stBody.slots.getD linfo.sIdx.toNat .unk = .nextIdx linfo.sIdx desc.idx32) := by
  have hszB := evalBitBody_trace (ns := fn.numSlots.toNat)
    (initBitSymState_sz fn.numSlots.toNat none) (fun h => by cases h) (fun h => by cases h) heval
  have hSz := And.intro hszB.1 (And.intro hszB.2.1 hszB.2.2.1)
  have fromSet : ∀ {s v}, stBody.setSlot s v = some stEnd →
      BitBodyEq stBody stEnd ∧
      (∀ u, stBody.written.getD u false = true → stEnd.written.getD u false = true) ∧
      stEnd.written.getD s.toNat false = true := fun {s _} h => by
    obtain ⟨_, _, _, h3, hst, hsc, hel, hil, hw, hda, hop, _, hgW, hgP⟩ := bitSetSlot_props hSz h
    refine ⟨⟨hst.symm, hsc.symm, hw.symm, hda.symm, hop.symm, hel.symm, hil.symm, fun ht => ?_⟩,
      fun u hu => by
        rw [hgW]; by_cases hsu : u = s.toNat
        · rw [ite_eq_left hsu]
        · rw [ite_eq_right hsu]; exact hu,
      by rw [hgW, ite_eq_left rfl]⟩
    apply Array.ext (by rw [h3, hSz.2.2])
    intro j hj1 hj2; have hgj := hgP j
    rw [ite_eq_left ht, Array.getD, dite_eq_left hj2, Array.getD, dite_eq_left hj1] at hgj
    exact hgj.symm
  unfold stepBitRotLatchSym at hsym
  cases hinc : linfo.isIncJlt with
  | true =>
    rw [hinc, ite_eq_left rfl] at hsym
    by_cases hsi : (stBody.slots.getD linfo.sIdx.toNat .unk == .inv (.slot linfo.sIdx)) = true
    · rw [ite_eq_left hsi] at hsym
      have hSlotEq := bitSymVal_beq_inv_slot hsi
      have hni := hv.nextIdx
      rw [(bitSetSlot_props hSz hsym).2.2.2.2.2.2.2.2.2.2.2.1, ite_eq_left rfl] at hni
      have hnoCmp : linfo.hCmp? = none := (matchMemRotLatch?_incJlt_props hm hinc).1
      obtain ⟨h1, h2, h3⟩ := fromSet hsym
      exact ⟨h1, h2, (fun _ h => by rw [hnoCmp] at h; cases h),
        fun _ => ⟨hSlotEq, (BitSymVal.nextIdx.inj hni).2.symm, h3⟩, fun h => by cases h⟩
    · rw [ite_eq_right hsi] at hsym; cases hsym
  | false =>
    rw [hinc, ite_eq_right Bool.false_ne_true] at hsym
    cases hhc : linfo.hCmp? with
    | none =>
      rw [hhc] at hsym; cases Option.some.inj hsym
      exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩, fun _ h => h,
        (fun _ h => by cases h), (fun h => by cases h), fun _ => hv.nextIdx⟩
    | some hc =>
      rw [hhc] at hsym; obtain ⟨h1, h2, h3⟩ := fromSet hsym
      have hne : linfo.sIdx.toNat ≠ hc.toNat :=
        fun h => (hv.hCmpOk hc hhc).1 (UInt16.toNat.inj h).symm
      have hni := hv.nextIdx
      rw [(bitSetSlot_props hSz hsym).2.2.2.2.2.2.2.2.2.2.2.1, ite_eq_right hne] at hni
      exact ⟨h1, h2, (fun _ h => by cases Option.some.inj h; exact h3),
        (fun h => by cases h), fun _ => hni⟩

private theorem memBitKernel_unrot_loop
    {P fn slice liveIn desc hiS memS i0 nU64 iEnd ex iOut memOut}
    {hdr : Nat} {hinfo : MemHeaderInfo} {stEnd : BitSymState}
    (ld : BitLoopData P fn slice desc hiS memS i0 nU64 iEnd)
    (hmemL : hinfo ∈ matchMemHeaders? fn.entry.toNat slice hdr)
    (heval : evalBitBody fn.entry.toNat slice hinfo.sIdx hdr false slice.size hinfo.bodyOff
      (initBitSymState fn.numSlots.toNat hinfo.hCmp?) = some stEnd)
    (hv : BitValProps fn liveIn hdr hinfo.bodyOff hinfo.exitOff hinfo.sIdx hinfo.lim hinfo.inclusive
      false hinfo.hCmp? stEnd desc)
    (hcondT : ∀ k, k < nU64.toNat →
      loopCond hinfo.inclusive (i0 + UInt64.ofNat k) (evalLimSlotD hinfo.lim hiS) = true)
    (hcondF : loopCond hinfo.inclusive (i0 + UInt64.ofNat nU64.toNat)
      (evalLimSlotD hinfo.lim hiS) = false) :
    ∀ (rem k : Nat) (_hk : k + rem = nU64.toNat) (pc : USize) (hi mem : ByteArray)
      (_hpc : pc.toNat = fn.entry.toNat + hdr) (_hhiSz : hi.size = hiS.size)
      (hmemSz : mem.size = memS.size) (_hidx : getSlotD hi hinfo.sIdx = i0 + UInt64.ofNat k)
      (_hunwr : ∀ s : Slot, s.toNat < fn.numSlots.toNat → stEnd.written.getD s.toNat false = false →
        getSlotD hi s = getSlotD hiS s)
      (_hrem : BitRemRel desc hiS memS ld.2.2.2.2.2.1 i0 nU64 iEnd ex iOut memOut k rem mem hmemSz),
      BitLoopGoal P fn liveIn desc hiS ex iOut memOut pc hi mem := by
  obtain ⟨hwf, hbound, hslice, hns, hhiS, hmemS, _, hstepI, _, hiEndEq⟩ := ld
  have hlimAgree : ∀ hi,
      (∀ s : Slot, s.toNat < fn.numSlots.toNat → stEnd.written.getD s.toNat false = false →
        getSlotD hi s = getSlotD hiS s) →
      evalLimSlotD hinfo.lim hi = evalLimSlotD hinfo.lim hiS := fun hi hu => by
    cases hl : hinfo.lim with
    | imm _ => rfl
    | slot sL => obtain ⟨hsL, hwL⟩ := hv.limInv sL hl; exact hu sL hsL hwL
  have hcmpWr : ∀ hc, hinfo.hCmp? = some hc → stEnd.written.getD hc.toNat false = true :=
    fun hc hC => by
      have hhcLt := (hv.hCmpOk hc hC).2.1
      have htr := evalBitBody_trace (ns := fn.numSlots.toNat)
        (initBitSymState_sz fn.numSlots.toNat hinfo.hCmp?)
        (fun h => by cases h) (fun h => by cases h) heval
      exact htr.2.2.2.2.2.1 hc.toNat (hC ▸ initBitSymState_written_hCmp hhcLt)
  have hslProps := extractSlice_code_props hbound hslice
  intro rem; induction rem with
  | zero =>
    intro k hk pc hi mem hpc hhiSz hmemSz hidx hunwr hrem
    have hmem : mem.size < USize.size := hmemSz.symm ▸ hmemS
    have hkN : k = nU64.toNat := (Nat.add_zero k).symm.trans hk
    obtain ⟨_, _, _, pcE, hiE, hpcE, hsH, hESz, hagH⟩ := matchMemHeaders?_exec hwf
      hslProps (hhiSz.symm ▸ hns) (hhiSz.symm ▸ hhiS) hmem hmemL hv.sIdxLt
      (fun sL h => (hv.limInv sL h).1) (fun hc h => (hv.hCmpOk hc h).2.1) hpc
    rw [hidx, hkN, hlimAgree hi hunwr, hcondF, ite_eq_right Bool.false_ne_true] at hpcE
    obtain ⟨rfl, rfl, rfl⟩ := bitRemRel_zero_done hrem
    have htg : desc.targetOff .done = hinfo.exitOff := by
      unfold MemBitKernelDesc.targetOff; exact hv.exitEq
    refine ⟨pcE, hiE, htg ▸ hpcE, hsH, hESz.trans hhiSz, fun s hs hlv => ?_⟩
    have hlvE : (liveIn.getD hinfo.exitOff #[]).getD s.toNat false = true := htg ▸ hlv
    by_cases hsi : s = desc.sIdx
    · subst hsi
      rw [ite_eq_left rfl, hagH desc.sIdx hs (fun h => (hv.hCmpOk desc.sIdx h).1 hv.sIdxEq),
        hv.sIdxEq, hidx, hkN, UInt64.ofNat_toNat, hiEndEq]
    · rw [ite_eq_right hsi]
      have hne : s.toNat ≠ hinfo.sIdx.toNat := fun h => hsi (hv.sIdxEq ▸ UInt16.toNat.inj h)
      have hwrF : stEnd.written.getD s.toNat false = false := by
        cases hw : stEnd.written.getD s.toNat false
        · rfl
        · exfalso; have := (hv.writtenDead s.toNat hs hw hne).2; rw [hlvE] at this; cases this
      rw [hagH s hs (fun h => by rw [hcmpWr s h] at hwrF; cases hwrF)]
      exact hunwr s hs hwrF
  | succ rem' ih =>
    intro k hk pc hi mem hpc hhiSz hmemSz hidx hunwr hrem
    have hmem : mem.size < USize.size := hmemSz.symm ▸ hmemS
    have hkLt := bit_hk_lt hk
    obtain ⟨hhdrLt, _, _, pcB, hiB, hpcB, hsH, hBSz, hagH⟩ := matchMemHeaders?_exec hwf
      hslProps (hhiSz.symm ▸ hns) (hhiSz.symm ▸ hhiS) hmem hmemL hv.sIdxLt
      (fun sL h => (hv.limInv sL h).1) (fun hc h => (hv.hCmpOk hc h).2.1) hpc
    rw [hidx, hlimAgree hi hunwr, hcondT k hkLt, ite_eq_left rfl] at hpcB
    obtain ⟨hinvLd, helemLd, hdstOk, hRemNext, hFound⟩ := bitIter_loads_and_step hv
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩ hkLt (hstepI k hkLt).1 hmemSz
      hidx hunwr hrem
    have hbody := (evalBitBody_exec (hi0 := hi) (mem0 := mem) (hmem0 := hmem) hwf hbound
      hslice (hhiSz.symm ▸ hns) (hhiSz.symm ▸ hhiS) hhdrLt hinvLd helemLd hdstOk
      slice.size hinfo.bodyOff _ pcB hiB mem heval hpcB
      (initBitSymState_inv hv.nsLe hBSz hmem (fun s hs hne => hagH s hs hne))).1 rfl
    rcases hbody with ⟨pcN, hiN, memN, hpcN, hsB, hinvN⟩ |
      ⟨hscE, hstEF, w, pred, arr, arg, fOff, a, v, argV, pcF, hiF, hw', hop', haE', hargE',
       hvLd', hprT, hpcF, hsF, hFSz, hpreF⟩
    · obtain ⟨hmemNSz, hremN⟩ := hRemNext hinvN
      have hidxN : getSlotD hiN hinfo.sIdx = i0 + UInt64.ofNat (k + 1) := by
        have hS := hinvN.sem hinfo.sIdx hv.sIdxLt; rw [hv.nextIdx] at hS
        rw [hS.2, hidx]; exact (hstepI k hkLt).2
      have hk' : k + 1 + rem' = nU64.toNat := by rw [Nat.add_right_comm, Nat.add_assoc]; exact hk
      obtain ⟨pcE, hiE, hpcE, hsRest, hESz, hliveE⟩ := ih (k + 1) hk' pcN hiN memN hpcN
        (hinvN.hiSz.trans hhiSz) hmemNSz hidxN
        (fun s hs hu => (hinvN.unwr s hs hu).trans (hunwr s hs hu)) hremN
      exact ⟨pcE, hiE, hpcE, .trans hsH (.trans hsB hsRest), hESz, hliveE⟩
    · obtain ⟨_, _, hmo, hpcF', hliveF⟩ :=
        hFound hscE hstEF hw' hop' haE' hargE' hvLd' hprT hpcF hFSz hpreF
      exact ⟨pcF, hiF, hpcF', by rw [hmo]; exact .trans hsH hsF, hFSz.trans hhiSz, hliveF⟩

private def BitRotStepOut (P : Prog) (fn : FnInfo) (desc : MemBitKernelDesc)
    (hiS memS : ByteArray) (hmemS : memS.size < USize.size) (i0 nU64 iEnd : UInt64)
    (ex : MemBitExit) (iOut : UInt64) (memOut : ByteArray) (hdr : Nat)
    (linfo : MemRotLatchInfo) (stEnd : BitSymState) (k rem' : Nat)
    (pc : USize) (hi mem : ByteArray) : Prop :=
  ∃ (pcN : USize) (hiN memN : ByteArray) (hmemNSz : memN.size = memS.size),
    pcN.toNat = fn.entry.toNat +
      (if loopCond linfo.inclusive (i0 + UInt64.ofNat (k + 1)) (evalLimSlotD linfo.lim hiS)
       then hdr else linfo.exitOff) ∧
    LocalSteps P pc hi mem pcN hiN memN ∧ hiN.size = hiS.size ∧
    getSlotD hiN linfo.sIdx = i0 + UInt64.ofNat (k + 1) ∧
    (∀ s : Slot, s.toNat < fn.numSlots.toNat → stEnd.written.getD s.toNat false = false →
      getSlotD hiN s = getSlotD hiS s) ∧
    BitRemRel desc hiS memS hmemS i0 nU64 iEnd ex iOut memOut (k + 1) rem' memN hmemNSz

private theorem bit_rot_step_one {P fn slice liveIn desc hiS memS i0 nU64 iEnd ex iOut memOut}
    {hdr latch : Nat} {linfo : MemRotLatchInfo} {stBody stEnd : BitSymState}
    (ld : BitLoopData P fn slice desc hiS memS i0 nU64 iEnd)
    (hm : matchMemRotLatch? fn.entry.toNat slice hdr latch = some linfo)
    (heval : evalBitBody fn.entry.toNat slice linfo.sIdx linfo.latchOff true slice.size hdr
      (initBitSymState fn.numSlots.toNat none) = some stBody)
    (hv : BitValProps fn liveIn hdr hdr linfo.exitOff linfo.sIdx linfo.lim linfo.inclusive
      true linfo.hCmp? stEnd desc)
    (hBodyP : BitBodyEq stBody stEnd ∧
      (∀ v, stBody.written.getD v false = true → stEnd.written.getD v false = true) ∧
      (∀ hc, linfo.hCmp? = some hc → stEnd.written.getD hc.toNat false = true) ∧
      (linfo.isIncJlt = true →
        stBody.slots.getD linfo.sIdx.toNat .unk = .inv (.slot linfo.sIdx) ∧ desc.idx32 = false ∧
        stEnd.written.getD linfo.sIdx.toNat false = true) ∧
      (linfo.isIncJlt = false →
        stBody.slots.getD linfo.sIdx.toNat .unk = .nextIdx linfo.sIdx desc.idx32))
    {k rem' : Nat} (hk : k + (rem' + 1) = nU64.toNat) {pc : USize} {hi mem : ByteArray}
    (hpc : pc.toNat = fn.entry.toNat + hdr) (hhiSz : hi.size = hiS.size)
    (hmemSz : mem.size = memS.size) (hidx : getSlotD hi linfo.sIdx = i0 + UInt64.ofNat k)
    (hunwr : ∀ s : Slot, s.toNat < fn.numSlots.toNat → stEnd.written.getD s.toNat false = false →
      getSlotD hi s = getSlotD hiS s)
    (hrem : BitRemRel desc hiS memS ld.2.2.2.2.2.1 i0 nU64 iEnd ex iOut memOut k (rem' + 1) mem
      hmemSz) :
    BitLoopGoal P fn liveIn desc hiS ex iOut memOut pc hi mem ∨
    BitRotStepOut P fn desc hiS memS ld.2.2.2.2.2.1 i0 nU64 iEnd ex iOut memOut hdr linfo stEnd
      k rem' pc hi mem := by
  obtain ⟨hwf, hbound, hslice, hns, hhiS, hmemS, _, hstepI, _, _⟩ := ld
  have hmem : mem.size < USize.size := hmemSz.symm ▸ hmemS
  have hkLt := bit_hk_lt hk
  obtain ⟨hinvLd, helemLd, hdstOk, hRemNext, hFound⟩ :=
    bitIter_loads_and_step hv hBodyP.1 hkLt (hstepI k hkLt).1 hmemSz hidx hunwr hrem
  have hbody := (evalBitBody_exec (hi0 := hi) (mem0 := mem) (hmem0 := hmem) hwf hbound
    hslice (hhiSz.symm ▸ hns) (hhiSz.symm ▸ hhiS) (matchMemRotLatch?_latch_lt hm)
    hinvLd helemLd hdstOk slice.size hdr _ pc hi mem heval hpc
    (initBitSymState_inv hv.nsLe rfl hmem (fun _ _ _ => rfl))).2 rfl
  have hdoLatch : ∀ {pcL hiL memL}, pcL.toNat = fn.entry.toNat + linfo.latchOff →
      (LocalSteps P pc hi mem pcL hiL memL ∨ (pcL = pc ∧ hiL = hi ∧ memL = mem)) →
      BitSymInv fn.numSlots.toNat linfo.sIdx hi mem hmem stBody hiL memL →
      BitRotStepOut P fn desc hiS memS hmemS i0 nU64 iEnd ex iOut memOut hdr linfo stEnd
        k rem' pc hi mem := fun {pcL hiL memL} hpcL hstB hinvB => by
    obtain ⟨hmemLSz, hremN⟩ := hRemNext hinvB
    have hmemL : memL.size < USize.size := hmemLSz.symm ▸ hmemS
    have hhiLSz : hiL.size = hiS.size := hinvB.hiSz.trans hhiSz
    obtain ⟨_, _, _, pcN, hiN, hpcN, hsL, hNSz, hiNIdx, hagL⟩ :=
      matchMemRotLatch?_exec_inext hwf (extractSlice_code_props hbound hslice)
        (hhiLSz.symm ▸ hns) (hhiLSz.symm ▸ hhiS) hmemL hm hv.sIdxLt
        (fun sL h => (hv.limInv sL h).1) (fun hc h => (hv.hCmpOk hc h).2.1) hpcL
    have hstepK := (hstepI k hkLt).2
    have hiNextEq : (if linfo.isIncJlt then getSlotD hiL linfo.sIdx + 1
        else getSlotD hiL linfo.sIdx) = i0 + UInt64.ofNat (k + 1) := by
      cases hinc : linfo.isIncJlt with
      | true =>
        rw [ite_eq_left rfl]
        obtain ⟨hSl, h32, _⟩ := hBodyP.2.2.2.1 hinc
        have hS := hinvB.sem linfo.sIdx hv.sIdxLt; rw [hSl] at hS
        dsimp only [BitSymValSem, evalInvD, evalInvExpr, getSlotOptD] at hS
        rw [(Option.some.inj hS.2).symm.trans hidx]; rw [h32] at hstepK; exact hstepK
      | false =>
        rw [ite_eq_right Bool.false_ne_true]
        have hS := hinvB.sem linfo.sIdx hv.sIdxLt; rw [hBodyP.2.2.2.2 hinc] at hS
        rw [hS.2, hidx]; exact hstepK
    have hlimL : evalLimSlotD linfo.lim hiL = evalLimSlotD linfo.lim hiS := by
      cases hl : linfo.lim with
      | imm _ => rfl
      | slot sL =>
        obtain ⟨hsL, hwL⟩ := hv.limInv sL hl
        have hwB : stBody.written.getD sL.toNat false = false := by
          cases hw0 : stBody.written.getD sL.toNat false
          · rfl
          · exfalso; rw [hBodyP.2.1 sL.toNat hw0] at hwL; cases hwL
        exact (hinvB.unwr sL hsL hwB).trans (hunwr sL hsL hwL)
    rw [hiNextEq, hlimL] at hpcN; rw [hiNextEq] at hiNIdx
    have hsteps1 : LocalSteps P pc hi mem pcN hiN memL := by
      rcases hstB with hloc | ⟨rfl, rfl, rfl⟩; exact .trans hloc hsL; exact hsL
    refine ⟨pcN, hiN, memL, hmemLSz, hpcN, hsteps1, hNSz.trans hhiLSz, hiNIdx,
      fun s hs hu => ?_, hremN⟩
    have hwB : stBody.written.getD s.toNat false = false := by
      cases hw0 : stBody.written.getD s.toNat false
      · rfl
      · exfalso; rw [hBodyP.2.1 s.toNat hw0] at hu; cases hu
    have hneI : s ≠ linfo.sIdx := fun h => by
      subst h
      cases hinc : linfo.isIncJlt with
      | true => rw [(hBodyP.2.2.2.1 hinc).2.2] at hu; cases hu
      | false =>
        have h1 : getSlotD hiL linfo.sIdx = i0 + UInt64.ofNat k :=
          (hinvB.unwr linfo.sIdx hs hwB).trans hidx
        rw [hinc, ite_eq_right Bool.false_ne_true] at hiNextEq
        exact u64_ne_add_one _
          (h1.symm.trans (hiNextEq.trans (by rw [UInt64.ofNat_add, ← UInt64.add_assoc]; rfl)))
    rw [hagL s hs hneI (fun h => by rw [hBodyP.2.2.1 s h] at hu; cases hu)]
    exact (hinvB.unwr s hs hwB).trans (hunwr s hs hu)
  rcases hbody with ⟨hEqOff, rfl, hinvB⟩ |
    (⟨pcL, hiL, memL, hpcL, hsB, hinvB⟩ |
     ⟨hscE, hstEF, w, pred, arr, arg, fOff, a, v, argV, pcF, hiF, hw', hop', haE', hargE',
      hvLd', hprT, hpcF, hsF, hFSz, hpreF⟩)
  · exact Or.inr (hdoLatch (hEqOff ▸ hpc) (Or.inr ⟨rfl, rfl, rfl⟩) hinvB)
  · exact Or.inr (hdoLatch hpcL (Or.inl hsB) hinvB)
  · obtain ⟨_, _, hmo, hpcF', hliveF⟩ :=
      hFound hscE hstEF hw' hop' haE' hargE' hvLd' hprT hpcF hFSz hpreF
    exact Or.inl ⟨pcF, hiF, hpcF', hmo ▸ hsF, hFSz.trans hhiSz, hliveF⟩

private theorem memBitKernel_rot_loop {P fn slice liveIn desc hiS memS i0 nU64 iEnd ex iOut memOut}
    {hdr latch : Nat} {linfo : MemRotLatchInfo} {stBody stEnd : BitSymState}
    (ld : BitLoopData P fn slice desc hiS memS i0 nU64 iEnd)
    (hm : matchMemRotLatch? fn.entry.toNat slice hdr latch = some linfo)
    (heval : evalBitBody fn.entry.toNat slice linfo.sIdx linfo.latchOff true slice.size hdr
      (initBitSymState fn.numSlots.toNat none) = some stBody)
    (hsym : stepBitRotLatchSym linfo stBody = some stEnd)
    (hv : BitValProps fn liveIn hdr hdr linfo.exitOff linfo.sIdx linfo.lim linfo.inclusive
      true linfo.hCmp? stEnd desc)
    (hcondT : ∀ k, k + 1 < nU64.toNat →
      loopCond linfo.inclusive (i0 + UInt64.ofNat (k + 1)) (evalLimSlotD linfo.lim hiS) = true)
    (hcondF : loopCond linfo.inclusive (i0 + UInt64.ofNat nU64.toNat)
      (evalLimSlotD linfo.lim hiS) = false) :
    ∀ (rem k : Nat) (_hk : k + (rem + 1) = nU64.toNat) (pc : USize) (hi mem : ByteArray)
      (_hpc : pc.toNat = fn.entry.toNat + hdr) (_hhiSz : hi.size = hiS.size)
      (hmemSz : mem.size = memS.size) (_hidx : getSlotD hi linfo.sIdx = i0 + UInt64.ofNat k)
      (_hunwr : ∀ s : Slot, s.toNat < fn.numSlots.toNat → stEnd.written.getD s.toNat false = false →
        getSlotD hi s = getSlotD hiS s)
      (_hrem : BitRemRel desc hiS memS ld.2.2.2.2.2.1 i0 nU64 iEnd ex iOut memOut k (rem + 1) mem
        hmemSz),
      BitLoopGoal P fn liveIn desc hiS ex iOut memOut pc hi mem := by
  have hBodyP := stepBitRotLatchSym_props hm heval hsym hv
  intro rem; induction rem with
  | zero =>
    intro k hk pc hi mem hpc hhiSz hmemSz hidx hunwr hrem
    rcases bit_rot_step_one ld hm heval hv hBodyP hk hpc hhiSz hmemSz hidx hunwr hrem with hgoal |
      ⟨pcE, hiE, memE, hmemESz, hpcE, hs1, hESz, hiEIdx, hunwrE, hremE⟩
    · exact hgoal
    · rw [hk, hcondF, ite_eq_right Bool.false_ne_true] at hpcE
      obtain ⟨rfl, rfl, rfl⟩ := bitRemRel_zero_done hremE
      have htg : desc.targetOff .done = linfo.exitOff := by
        unfold MemBitKernelDesc.targetOff; exact hv.exitEq
      refine ⟨pcE, hiE, htg ▸ hpcE, hs1, hESz, fun s hs hlv => ?_⟩
      have hlvE : (liveIn.getD linfo.exitOff #[]).getD s.toNat false = true := htg ▸ hlv
      by_cases hsi : s = desc.sIdx
      · subst hsi; rw [ite_eq_left rfl, hv.sIdxEq, hiEIdx, hk, UInt64.ofNat_toNat,
          ld.2.2.2.2.2.2.2.2.2]
      · rw [ite_eq_right hsi]
        have hne : s.toNat ≠ linfo.sIdx.toNat := fun h => hsi (hv.sIdxEq ▸ UInt16.toNat.inj h)
        have hwrF : stEnd.written.getD s.toNat false = false := by
          cases hw : stEnd.written.getD s.toNat false
          · rfl
          · exfalso; have := (hv.writtenDead s.toNat hs hw hne).2; rw [hlvE] at this; cases this
        exact hunwrE s hs hwrF
  | succ r ih =>
    intro k hk pc hi mem hpc hhiSz hmemSz hidx hunwr hrem
    rcases bit_rot_step_one ld hm heval hv hBodyP hk hpc hhiSz hmemSz hidx hunwr hrem with hgoal |
      ⟨pcN, hiN, memN, hmemNSz, hpcN, hs1, hNSz, hiNIdx, hunwrN, hremN⟩
    · exact hgoal
    · have hk1Lt : k + 1 < nU64.toNat := by
        rw [← hk, Nat.add_assoc]
        exact Nat.add_lt_add_left (Nat.lt_add_of_pos_left (Nat.succ_pos r)) k
      rw [hcondT k hk1Lt, ite_eq_left rfl] at hpcN
      have hk' : k + 1 + (r + 1) = nU64.toNat := by
        rw [Nat.add_right_comm k 1 (r + 1), ← Nat.add_assoc]; exact hk
      obtain ⟨pcE, hiE, hpcE, hsRest, hESz, hliveE⟩ :=
        ih (k + 1) hk' pcN hiN memN hpcN hNSz hmemNSz hiNIdx hunwrN hremN
      exact ⟨pcE, hiE, hpcE, .trans hs1 hsRest, hESz, hliveE⟩

/-! ## 5. Direct CPS Unpacking, Slot Agreement & Wave-2 Soundness -/

private theorem execMemBitKernelHi_unpack {fn : FnInfo} {liveIn : Array (Array Bool)}
    {hdr bodyOff exitOff : Nat} {sIdx : Slot} {lim : MemLim} {incl isRot : Bool}
    {hCmp? : Option Slot} {stEnd : BitSymState} {desc : MemBitKernelDesc}
    {hi mem hi' mem' : ByteArray} {ex : MemBitExit} {hhi : hi.size < USize.size}
    (hv : BitValProps fn liveIn hdr bodyOff exitOff sIdx lim incl isRot hCmp? stEnd desc)
    (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hrun : execMemBitKernelHi desc hi mem hhi = .ok ex hi' mem') :
    ∃ (hmem : mem.size < USize.size) (nU64 iEnd iOut : UInt64),
      hi'.size = hi.size ∧ mem'.size = mem.size ∧
      (∀ s : Slot, getSlotD hi' s = if s = desc.sIdx then iOut else getSlotD hi s) ∧
      computeTripCount? (getSlotD hi desc.sIdx) (evalLimSlotD desc.lim hi)
        desc.inclusive desc.idx32 desc.isRotated = some (nU64, iEnd) ∧
      ((nU64 = 0 ∧ ex = .done ∧ iOut = getSlotD hi desc.sIdx ∧ mem' = mem) ∨
       (0 < nU64.toNat ∧
        BitRemRel desc hi mem hmem (getSlotD hi desc.sIdx) nU64 iEnd ex iOut mem'
          0 nU64.toNat mem rfl)) := by
  rw [execMemBitKernelHi_eq] at hrun
  by_cases hsIdx : desc.sIdx.toNat * 8 + 7 < hi.size
  rotate_left
  · rw [dite_eq_right hsIdx] at hrun; cases hrun
  rw [dite_eq_left hsIdx] at hrun
  have hread : ∀ s : Slot, s.toNat < fn.numSlots.toNat →
      getSlotHiD hi hhi s = getSlotOptD hi s := fun s hs => by
    have hok : s.toNat * 8 + 7 < hi.size := slotOk_of_lt hns hs
    unfold getSlotHiD getSlotOptD; rw [dite_eq_left hok, getSlotD_eq hok hhi]
  have hreadInv : ∀ {e}, invExprInvariant stEnd.written fn.numSlots.toNat e = true →
      InvSlotsP (fun s => s.toNat < fn.numSlots.toNat) e :=
    fun h => invSlotsP_mono (fun _ hx => hx.1) (invExprInvariant_to_slots h)
  have hreadAddr : ∀ {a}, bitAddrInvariant stEnd.written fn.numSlots.toNat a = true →
      AddrSlotsP (fun s => s.toNat < fn.numSlots.toNat) a :=
    fun h => addrSlotsP_mono (fun _ hx => hx.1) (bitAddrInvariant_to_slots h)
  cases hcore : runMemBitCore desc (getSlotHiD hi hhi) mem with
  | none => rw [hcore] at hrun; cases hrun
  | some r =>
    rcases r with ⟨ex0, iOut, mOut⟩; rw [hcore] at hrun; dsimp only at hrun
    obtain ⟨rfl, rfl, rfl⟩ := KernelLinOut.ok.inj hrun
    have hhi'Sz : (Frame.set hi desc.sIdx iOut hsIdx hhi).size = hi.size := Frame.set_size ..
    have hhi'Sl : ∀ s : Slot, getSlotD (Frame.set hi desc.sIdx iOut hsIdx hhi) s =
        if s = desc.sIdx then iOut else getSlotD hi s := fun s => getSlotD_set hsIdx hhi
    let Q : Option (MemBitExit × UInt64 × ByteArray) → Prop := fun res =>
      res = some (ex0, iOut, mOut) →
      ∃ (hmem : mem.size < USize.size) (nU64 iEnd iOut' : UInt64),
        (Frame.set hi desc.sIdx iOut hsIdx hhi).size = hi.size ∧ mOut.size = mem.size ∧
        (∀ s : Slot, getSlotD (Frame.set hi desc.sIdx iOut hsIdx hhi) s =
          if s = desc.sIdx then iOut' else getSlotD hi s) ∧
        computeTripCount? (getSlotD hi desc.sIdx) (evalLimSlotD desc.lim hi)
          desc.inclusive desc.idx32 desc.isRotated = some (nU64, iEnd) ∧
        ((nU64 = 0 ∧ ex0 = .done ∧ iOut' = getSlotD hi desc.sIdx ∧ mOut = mem) ∨
         (0 < nU64.toNat ∧
          BitRemRel desc hi mem hmem (getSlotD hi desc.sIdx) nU64 iEnd ex0 iOut' mOut
            0 nU64.toNat mem rfl))
    have hN : Q none := fun h => by cases h
    suffices hQ : Q (runMemBitCore desc (getSlotHiD hi hhi) mem) from hQ hcore
    unfold runMemBitCore
    refine bit_dite_prop Q hN fun hmem =>
      memBitCore_hdr_prop Q hN fun i0 limVal hi0 hlim => ?_
    rw [hread desc.sIdx (hv.sIdxEq ▸ hv.sIdxLt)] at hi0; cases Option.some.inj hi0
    have hlimEq : limVal = evalLimSlotD desc.lim hi := by
      cases hl : desc.lim with
      | imm v => rw [hl] at hlim; exact (Option.some.inj hlim).symm
      | slot sL =>
        rw [hl] at hlim; dsimp only at hlim
        rw [hread sL (hv.limInv sL (hv.limEq ▸ hl)).1] at hlim
        exact (Option.some.inj hlim).symm
    subst hlimEq
    refine withTrip_prop Q hN fun nU64 iEnd htc =>
      bit_ite_prop Q
        (fun hn0 hEq => by
          obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hEq)
          exact ⟨hmem, nU64, iEnd, getSlotD hi desc.sIdx, hhi'Sz, rfl, hhi'Sl, htc,
            Or.inl ⟨beq_iff_eq.mp hn0, rfl, rfl, rfl⟩⟩)
        (fun hn0 => ?_)
    have hnPos : 0 < nU64.toNat := by
      have : nU64 ≠ 0 := fun h => by rw [beq_iff_eq.mpr h] at hn0; cases hn0
      exact Nat.pos_of_ne_zero fun h => this (UInt64.toNat.inj h)
    have hszEq := membitU64Size_eq hmem
    have hopI := hv.opInv; have hdstI := hv.dstInv
    cases hOp : desc.op with
    | bitScan pred arr arg fOff =>
      rw [hOp] at hopI; dsimp only
      refine bit_ba2 hopI fun hArrI hArgI => ?_
      cases hea : evalBitAddrSpec? (getSlotHiD hi hhi) mem hmem arr with
      | none => exact hN | some pA =>
      cases heg : evalInvExpr (getSlotHiD hi hhi) mem hmem arg with
      | none => exact hN | some argV =>
      dsimp only
      refine withCheck_prop Q hN fun arrStart hra hEq => ?_
      have hfitA := checkAddrRangeU64_fitU hmem hra; have hUszA := bit_start_toUSize hmem hfitA
      have hscEq :=
        (bit_scan_left_eq hmem hfitA hUszA (bit_rem_lt_usize hmem hfitA)).symm.trans hEq
      rw [evalBitAddrSpec_slots_agree (hreadAddr hArrI) hread] at hea
      rw [evalInvExpr_slots_agree (hreadInv hArgI) hread] at heg
      have hfin : (match membitScanLoopCore desc.width pred argV arrStart.toUSize 0 nU64.toNat
            mem hmem (hUszA.symm ▸ hfitA) with
          | some j => ex0 = .found ∧ iOut = getSlotD hi desc.sIdx + UInt64.ofNat j
          | none => ex0 = .done ∧ iOut = iEnd) ∧ mOut = mem := by
        cases hsc : membitScanLoopCore desc.width pred argV arrStart.toUSize 0 nU64.toNat
            mem hmem (hUszA.symm ▸ hfitA) with
        | some j =>
          rw [hsc] at hscEq; obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hscEq)
          exact ⟨⟨rfl, rfl⟩, rfl⟩
        | none =>
          rw [hsc] at hscEq; obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hscEq)
          exact ⟨⟨rfl, rfl⟩, rfl⟩
      obtain ⟨hsc, rfl⟩ := hfin
      refine ⟨hmem, nU64, iEnd, iOut, hhi'Sz, rfl, hhi'Sl, htc, Or.inr ⟨hnPos, ?_⟩⟩
      unfold BitRemRel; rw [hOp]
      exact ⟨argV, arrStart, hdstI.1 pred arr arg fOff hOp, rfl, rfl,
        ⟨pA.1, pA.2, hea, hszEq ▸ hra⟩, heg, arrStart.toUSize, hUszA.symm ▸ hfitA,
        hUszA.trans (bit_add_zero_mul ..), hsc⟩
    | memcpy src =>
      rw [hOp] at hopI; dsimp only
      cases hd : desc.dst? with | none => exact hN | some dst =>
      dsimp only
      cases hed : evalBitAddrSpec? (getSlotHiD hi hhi) mem hmem dst with
      | none => exact hN | some pD =>
      cases hes : evalBitAddrSpec? (getSlotHiD hi hhi) mem hmem src with
      | none => exact hN | some pS =>
      dsimp only
      refine withCheck_prop Q hN fun dS hrd => withCheck_prop Q hN fun sS hrs =>
        bit_ite_prop Q (fun hcond => ?_) (fun _ => hN)
      refine bit_ba3 hcond fun hno hdd hds => ?_
      have hD := hreadAddr (hdstI.2.1 dst hd); have hS := hreadAddr hopI
      rw [evalBitAddrSpec_slots_agree hD hread] at hed
      rw [evalBitAddrSpec_slots_agree hS hread] at hes
      rw [bitAddrDisjRange_slots_agree hD hread] at hdd
      rw [bitAddrDisjRange_slots_agree hS hread] at hds
      have hfitD := checkAddrRangeU64_fitU hmem hrd; have hfitS := checkAddrRangeU64_fitU hmem hrs
      have hcpy := bit_cpy_eq desc (getSlotD hi desc.sIdx) nU64 dS sS mem hmem hrd hrs hno
      have hseq := runMemCpy_eq_seq desc.width dS sS nU64.toNat mem hmem hfitD hfitS
        (bit_shl_ofNat hmem hfitD ▸ hno)
      have hmk : ∀ (m : ByteArray), m = runMemCpy desc.width dS sS nU64.toNat mem →
          Q (some (.done, iEnd, m)) := fun m hm hEq => by
        obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hEq)
        have hms : mOut = seqMemCpyBA desc.width dS.toNat sS.toNat nU64.toNat mem hmem
            hfitD hfitS := hm.trans hseq
        subst hms
        refine ⟨hmem, nU64, iOut, iOut, hhi'Sz, seqMemCpyBA_size .., hhi'Sl,
          htc, Or.inr ⟨hnPos, ?_⟩⟩
        unfold BitRemRel; rw [hOp]
        exact ⟨dst, dS, sS, hd, rfl, rfl, ⟨pD.1, pD.2, hed, hszEq ▸ hrd⟩,
          ⟨pS.1, pS.2, hes, hszEq ▸ hrs⟩, hdd, hds,
          by rw [Nat.zero_mul, Nat.add_zero]; exact hfitD,
          by rw [Nat.zero_mul, Nat.add_zero]; exact hfitS,
          seqMemCpyBA_congr (bit_add_zero_mul ..) (bit_add_zero_mul ..) rfl rfl⟩
      exact bit_ite_prop Q
        (fun heq => hmk _ (by rw [ite_eq_left heq] at hcpy; exact hcpy))
        (fun heq => hmk _
          (by rw [ite_eq_right (by rw [heq]; exact Bool.false_ne_true)] at hcpy; exact hcpy))
    | bitUnary bop src mask =>
      rw [hOp] at hopI; dsimp only
      refine bit_ba2 hopI fun hSrcI hMaskI => ?_
      cases hd : desc.dst? with | none => exact hN | some dst =>
      dsimp only
      cases hed : evalBitAddrSpec? (getSlotHiD hi hhi) mem hmem dst with
      | none => exact hN | some pD =>
      cases hes : evalBitAddrSpec? (getSlotHiD hi hhi) mem hmem src with
      | none => exact hN | some pS =>
      cases hem : evalInvExpr (getSlotHiD hi hhi) mem hmem mask with
      | none => exact hN | some mV =>
      dsimp only
      refine withCheck_prop Q hN fun dS hrd => withCheck_prop Q hN fun sS hrs =>
        bit_ite_prop Q (fun hcond hEq => ?_) (fun _ => hN)
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hEq)
      refine bit_ba3 hcond fun hdd hds hdm => ?_
      have hD := hreadAddr (hdstI.2.1 dst hd); have hS := hreadAddr hSrcI
      have hM := hreadInv hMaskI
      rw [evalBitAddrSpec_slots_agree hD hread] at hed
      rw [evalBitAddrSpec_slots_agree hS hread] at hes
      rw [evalInvExpr_slots_agree hM hread] at hem
      rw [bitAddrDisjRange_slots_agree hD hread] at hdd
      rw [bitAddrDisjRange_slots_agree hS hread] at hds
      rw [invExprDisjRange_slots_agree hM hread] at hdm
      have hfitD := checkAddrRangeU64_fitU hmem hrd; have hfitS := checkAddrRangeU64_fitU hmem hrs
      refine ⟨hmem, nU64, iOut, iOut, hhi'Sz,
        membitUnaryLoopCore_size desc.width bop mV dS.toUSize sS.toUSize nU64.toNat mem hmem
          (bit_fit_usz hmem hfitD) (bit_fit_usz hmem hfitS),
        hhi'Sl, htc, Or.inr ⟨hnPos, ?_⟩⟩
      unfold BitRemRel; rw [hOp]
      exact ⟨dst, mV, dS, sS, hd, rfl, rfl, ⟨pD.1, pD.2, hed, hszEq ▸ hrd⟩,
        ⟨pS.1, pS.2, hes, hszEq ▸ hrs⟩, hem, hdd, hds, hdm, dS.toUSize, sS.toUSize,
        bit_fit_usz hmem hfitD, bit_fit_usz hmem hfitS,
        (bit_start_toUSize hmem hfitD).trans (bit_add_zero_mul ..),
        (bit_start_toUSize hmem hfitS).trans (bit_add_zero_mul ..), rfl⟩
    | bitBinary bop srcA srcB =>
      rw [hOp] at hopI; dsimp only
      refine bit_ba2 hopI fun hAI hBI => ?_
      cases hd : desc.dst? with | none => exact hN | some dst =>
      dsimp only
      cases hed : evalBitAddrSpec? (getSlotHiD hi hhi) mem hmem dst with
      | none => exact hN | some pD =>
      cases hea : evalBitAddrSpec? (getSlotHiD hi hhi) mem hmem srcA with
      | none => exact hN | some pA =>
      cases heb : evalBitAddrSpec? (getSlotHiD hi hhi) mem hmem srcB with
      | none => exact hN | some pB =>
      dsimp only
      refine withCheck_prop Q hN fun dS hrd => withCheck_prop Q hN fun aS hra =>
        withCheck_prop Q hN fun bS hrb => bit_ite_prop Q (fun hcond hEq => ?_) (fun _ => hN)
      obtain ⟨rfl, rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hEq)
      refine bit_ba3 hcond fun hdd hda hdb => ?_
      have hD := hreadAddr (hdstI.2.1 dst hd); have hA := hreadAddr hAI; have hB := hreadAddr hBI
      rw [evalBitAddrSpec_slots_agree hD hread] at hed
      rw [evalBitAddrSpec_slots_agree hA hread] at hea
      rw [evalBitAddrSpec_slots_agree hB hread] at heb
      rw [bitAddrDisjRange_slots_agree hD hread] at hdd
      rw [bitAddrDisjRange_slots_agree hA hread] at hda
      rw [bitAddrDisjRange_slots_agree hB hread] at hdb
      have hfitD := checkAddrRangeU64_fitU hmem hrd; have hfitA := checkAddrRangeU64_fitU hmem hra
      have hfitB := checkAddrRangeU64_fitU hmem hrb
      refine ⟨hmem, nU64, iOut, iOut, hhi'Sz,
        membitBinaryLoopCore_size desc.width bop dS.toUSize aS.toUSize bS.toUSize nU64.toNat mem
          hmem (bit_fit_usz hmem hfitD) (bit_fit_usz hmem hfitA) (bit_fit_usz hmem hfitB),
        hhi'Sl, htc, Or.inr ⟨hnPos, ?_⟩⟩
      unfold BitRemRel; rw [hOp]
      exact ⟨dst, dS, aS, bS, hd, rfl, rfl, ⟨pD.1, pD.2, hed, hszEq ▸ hrd⟩,
        ⟨pA.1, pA.2, hea, hszEq ▸ hra⟩, ⟨pB.1, pB.2, heb, hszEq ▸ hrb⟩,
        hdd, hda, hdb, dS.toUSize, aS.toUSize, bS.toUSize,
        bit_fit_usz hmem hfitD, bit_fit_usz hmem hfitA, bit_fit_usz hmem hfitB,
        (bit_start_toUSize hmem hfitD).trans (bit_add_zero_mul ..),
        (bit_start_toUSize hmem hfitA).trans (bit_add_zero_mul ..),
        (bit_start_toUSize hmem hfitB).trans (bit_add_zero_mul ..), rfl⟩

private theorem checkMemBitKernelAt_localSteps_sound {P : Prog} {fn : FnInfo} {slice : Array Instr}
    {liveIn : Array (Array Bool)} {desc : MemBitKernelDesc}
    {pc : USize} {hi mem hi' mem' : ByteArray} {ex : MemBitExit} {hhi : hi.size < USize.size}
    (hwf : Prog.wf P = true) (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkMemBitKernelAt P.fns fn slice liveIn desc.headerOff = some desc)
    (hpc : pc.toNat = fn.entry.toNat + desc.headerOff) (hns : fn.numSlots.toNat * 8 ≤ hi.size)
    (hrun : execMemBitKernelHi desc hi mem hhi = .ok ex hi' mem') :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + desc.targetOff ex ∧
      LocalSteps P pc hi mem pcEnd hiEnd mem' ∧
      FrameLiveAgree fn.numSlots (liveIn.getD (desc.targetOff ex) #[]) hiEnd hi' ∧
      hiEnd.size = hi.size ∧ hi'.size = hi.size ∧ mem'.size = mem.size := by
  have mkAgree : ∀ (hiEnd : ByteArray), hiEnd.size = hi.size → hi'.size = hi.size →
      (liveIn.getD (desc.targetOff ex) #[]).size = fn.numSlots.toNat →
      (∀ s : Slot, s.toNat < fn.numSlots.toNat →
        (liveIn.getD (desc.targetOff ex) #[]).getD s.toNat false = true →
        getSlotD hiEnd s = getSlotD hi' s) →
      FrameLiveAgree fn.numSlots (liveIn.getD (desc.targetOff ex) #[]) hiEnd hi' :=
    fun hiEnd hESz hhi'Sz hRowSz hag =>
      ⟨hRowSz, hESz.symm ▸ hns, hESz.symm ▸ hhi, hhi'Sz.symm ▸ hns, hhi'Sz.symm ▸ hhi,
        fun s hs hlv ha hb hza hzb => by
          rw [← getSlotD_eq ha hza, ← getSlotD_eq hb hzb]; exact (hag s hs hlv).symm⟩
  have targetRowSz : ∀ {hdr bOff eOff sIdx lim incl isRot hCmp? stEnd},
      BitValProps fn liveIn hdr bOff eOff sIdx lim incl isRot hCmp? stEnd desc →
      (liveIn.getD (desc.targetOff ex) #[]).size = fn.numSlots.toNat := fun hv => by
    cases ex with
    | done => unfold MemBitKernelDesc.targetOff; dsimp only; rw [hv.exitEq]; exact hv.exitLiveSz
    | found =>
      unfold MemBitKernelDesc.targetOff; dsimp only
      cases hOp : desc.op with
      | bitScan pred arr arg fOff => exact (hv.scanLive pred arr arg fOff hOp).1
      | memcpy _ | bitUnary _ _ _ | bitBinary _ _ _ => rw [hv.exitEq]; exact hv.exitLiveSz
  rcases checkMemBitKernelAt_cases hchk with
    ⟨hinfo, stEnd, hmemL, heval, hv⟩ | ⟨latch, linfo, stBody, stEnd, hm, heval, hsym, hv⟩
  · obtain ⟨hmem, nU64, iEnd, iOut, hhi'Sz, hmem'Sz, hhi'Sl, htc, hcases⟩ :=
      execMemBitKernelHi_unpack hv hns hrun
    obtain ⟨_, _, hiEndEq, hstepI0, hUnrotTC, _⟩ := computeTripCount?_props htc
    rcases hcases with ⟨rfl, rfl, rfl, rfl⟩ | ⟨hnPos, hrem0⟩
    · obtain ⟨hcond0, _⟩ := (hUnrotTC hv.rotEq).1 rfl
      obtain ⟨_, _, _, pcE, hiE, hpcE, hsH, hESz, hagH⟩ := matchMemHeaders?_exec hwf
        (extractSlice_code_props hbound hslice) hns hhi hmem hmemL hv.sIdxLt
        (fun sL h => (hv.limInv sL h).1)
        (fun hc h => (hv.hCmpOk hc h).2.1) (hv.hdrEq ▸ hpc)
      rw [show loopCond hinfo.inclusive (getSlotD hi hinfo.sIdx) (evalLimSlotD hinfo.lim hi) =
          false from by rw [← hv.sIdxEq, ← hv.limEq, ← hv.inclEq]; exact hcond0,
        ite_eq_right Bool.false_ne_true, ← hv.exitEq] at hpcE
      have hcmpDead : ∀ hc, hinfo.hCmp? = some hc →
          (liveIn.getD desc.exitOff #[]).getD hc.toNat false = false := fun hc hC => by
        have hhcLt := (hv.hCmpOk hc hC).2.1
        have htr := evalBitBody_trace (ns := fn.numSlots.toNat)
          (initBitSymState_sz fn.numSlots.toNat hinfo.hCmp?)
          (fun h => by cases h) (fun h => by cases h) heval
        have hwr := htr.2.2.2.2.2.1 hc.toNat (hC ▸ initBitSymState_written_hCmp hhcLt)
        have hne : hc.toNat ≠ hinfo.sIdx.toNat := fun h => (hv.hCmpOk hc hC).1 (UInt16.toNat.inj h)
        exact hv.exitEq ▸ (hv.writtenDead hc.toNat hhcLt hwr hne).2
      refine ⟨pcE, hiE, hpcE, hsH,
        mkAgree hiE hESz hhi'Sz (targetRowSz hv) (fun s hs hlv => ?_), hESz, hhi'Sz, rfl⟩
      rw [hhi'Sl s]
      have hself : (if s = desc.sIdx then getSlotD hi desc.sIdx else getSlotD hi s) =
          getSlotD hi s := by
        by_cases h : s = desc.sIdx
        · subst h; rw [ite_eq_left rfl]
        · rw [ite_eq_right h]
      rw [hself]
      exact hagH s hs (fun h => by
        have := hcmpDead s h; unfold MemBitKernelDesc.targetOff at hlv; rw [this] at hlv; cases hlv)
    · obtain ⟨hcondT0, hcondF0⟩ := (hUnrotTC hv.rotEq).2 (fun h => by rw [h] at hnPos; cases hnPos)
      have ld : BitLoopData P fn slice desc hi mem (getSlotD hi desc.sIdx) nU64 iEnd :=
        ⟨hwf, hbound, hslice, hns, hhi, hmem, rfl, hstepI0, hnPos, hiEndEq⟩
      obtain ⟨pcE, hiE, hpcE, hsteps, hESz, hliveE⟩ := memBitKernel_unrot_loop ld hmemL heval hv
        (by rw [← hv.inclEq, ← hv.limEq]; exact hcondT0)
        (by rw [← hv.inclEq, ← hv.limEq, UInt64.ofNat_toNat, ← hiEndEq]; exact hcondF0)
        nU64.toNat 0 (Nat.zero_add _) pc hi mem (hv.hdrEq ▸ hpc) rfl rfl
        (by rw [hv.sIdxEq]; exact (UInt64.add_zero _).symm) (fun _ _ _ => rfl) hrem0
      exact ⟨pcE, hiE, hpcE, hsteps,
        mkAgree hiE hESz hhi'Sz (targetRowSz hv) (fun s hs hlv => by
          rw [hliveE s hs hlv, hhi'Sl s]), hESz, hhi'Sz, hmem'Sz⟩
  · obtain ⟨hmem, nU64, iEnd, iOut, hhi'Sz, hmem'Sz, hhi'Sl, htc, hcases⟩ :=
      execMemBitKernelHi_unpack hv hns hrun
    obtain ⟨_, _, hiEndEq, hstepI0, _, hRotTC⟩ := computeTripCount?_props htc
    obtain ⟨hnPos, hcondT0, hcondF0⟩ := hRotTC hv.rotEq
    rcases hcases with ⟨rfl, _, _, _⟩ | ⟨_, hrem0⟩
    · cases hnPos
    · have ld : BitLoopData P fn slice desc hi mem (getSlotD hi desc.sIdx) nU64 iEnd :=
        ⟨hwf, hbound, hslice, hns, hhi, hmem, rfl, hstepI0, hnPos, hiEndEq⟩
      obtain ⟨rem0, hrem0Eq⟩ : ∃ rem0, nU64.toNat = rem0 + 1 :=
        ⟨nU64.toNat - 1, (Nat.sub_add_cancel hnPos).symm⟩
      obtain ⟨pcE, hiE, hpcE, hsteps, hESz, hliveE⟩ := memBitKernel_rot_loop ld hm heval hsym hv
        (by rw [← hv.inclEq, ← hv.limEq]; exact hcondT0)
        (by rw [← hv.inclEq, ← hv.limEq, UInt64.ofNat_toNat, ← hiEndEq]; exact hcondF0)
        rem0 0 ((Nat.zero_add _).trans hrem0Eq.symm) pc hi mem (hv.hdrEq ▸ hpc) rfl rfl
        (by rw [hv.sIdxEq]; exact (UInt64.add_zero _).symm) (fun _ _ _ => rfl)
        (hrem0Eq ▸ hrem0)
      exact ⟨pcE, hiE, hpcE, hsteps,
        mkAgree hiE hESz hhi'Sz (targetRowSz hv) (fun s hs hlv => by
          rw [hliveE s hs hlv, hhi'Sl s]), hESz, hhi'Sz, hmem'Sz⟩

private theorem invLiveAndBounds {ns : Nat} {row : Array Bool} {e : InvExpr}
    (hb : invExprSlotsInBounds ns e) (hl : invExprSlotsLive row e = true) :
    InvSlotsP (fun s => s.toNat < ns ∧ row.getD s.toNat false = true) e := by
  induction e with
  | slot _ | load8 _ _ => exact ⟨hb, hl⟩
  | const _ => trivial
  | mulI _ _ _ ih | subI _ _ _ ih | addI _ _ _ ih => exact ih hb hl

private theorem addrLiveAndBounds {ns : Nat} {row : Array Bool} {a : BitAddrSpec}
    (hb : bitAddrSlotsInBounds ns a) (hl : bitAddrSlotsLive row a = true) :
    AddrSlotsP (fun s => s.toNat < ns ∧ row.getD s.toNat false = true) a := by
  unfold bitAddrSlotsLive at hl
  refine bit_ba2 hl fun h1 h2 => ⟨invLiveAndBounds hb.1 h1, fun e he => ?_⟩
  rw [he] at h2; exact invLiveAndBounds (hb.2 e he) h2

private theorem runMemBitCore_slots_agree {desc : MemBitKernelDesc} {ns : Nat} {row : Array Bool}
    {g1 g2 : Slot → Option UInt64} {mem : ByteArray}
    (hb : MemBitDescSlotsInBounds ns desc) (hl : memBitDescSlotsLive row desc = true)
    (hag : ∀ s : Slot, s.toNat < ns → row.getD s.toNat false = true → g1 s = g2 s) :
    runMemBitCore desc g1 mem = runMemBitCore desc g2 mem := by
  have hP : ∀ s, (s.toNat < ns ∧ row.getD s.toNat false = true) → g1 s = g2 s :=
    fun s h => hag s h.1 h.2
  rcases hb with ⟨hIdxB, hLimB, hDstB, hOpB⟩
  unfold memBitDescSlotsLive at hl
  refine bit_ba4 hl fun hIdxL hLimL hDstL hOpL => ?_
  unfold runMemBitCore
  by_cases hmem : mem.size < USize.size
  rotate_left
  · rw [dite_eq_right hmem, dite_eq_right hmem]
  rw [dite_eq_left hmem, dite_eq_left hmem]; dsimp only
  rw [hag desc.sIdx hIdxB hIdxL]
  cases g2 desc.sIdx with
  | none => rfl
  | some i0 =>
    dsimp only
    have hlimS : ∀ s, desc.lim = .slot s → g1 s = g2 s := fun s hs => by
      rw [hs] at hLimL; exact hag s (hLimB s hs) hLimL
    refine memLim_core_congr hlimS fun limVal => ?_
    refine congrArg (withComputeTripCount i0 limVal desc.inclusive desc.idx32
      desc.isRotated (fun _ => none)) (funext fun nU64 => funext fun iEnd => ?_)
    by_cases hn0 : (nU64 == 0) = true
    · rw [ite_eq_left hn0, ite_eq_left hn0]
    · rw [ite_eq_right hn0, ite_eq_right hn0]
      cases hOp : desc.op with
      | bitScan pred arr arg fOff =>
        dsimp only; rw [hOp] at hOpB hOpL
        exact bit_ba2 hOpL fun hArrL hArgL => by
          rw [evalBitAddrSpec_slots_agree (addrLiveAndBounds hOpB.1 hArrL) hP,
            evalInvExpr_slots_agree (invLiveAndBounds hOpB.2 hArgL) hP]
      | memcpy src =>
        dsimp only; rw [hOp] at hOpB hOpL
        cases hd : desc.dst? with | none => rfl | some dst =>
        dsimp only; rw [hd] at hDstL
        have hD := addrLiveAndBounds (hDstB dst hd) hDstL; have hS := addrLiveAndBounds hOpB hOpL
        rw [evalBitAddrSpec_slots_agree hD hP, evalBitAddrSpec_slots_agree hS hP]
        cases evalBitAddrSpec? g2 mem hmem dst with | none => rfl | some _ =>
        cases evalBitAddrSpec? g2 mem hmem src with | none => rfl | some _ =>
        dsimp only
        refine withCheck_congr fun _ _ => withCheck_congr fun _ _ => ?_
        rw [bitAddrDisjRange_slots_agree hD hP, bitAddrDisjRange_slots_agree hS hP]
      | bitUnary bop src mask =>
        dsimp only; rw [hOp] at hOpB hOpL
        refine bit_ba2 hOpL fun hSrcL hMaskL => ?_
        cases hd : desc.dst? with | none => rfl | some dst =>
        dsimp only; rw [hd] at hDstL
        have hD := addrLiveAndBounds (hDstB dst hd) hDstL
        have hS := addrLiveAndBounds hOpB.1 hSrcL; have hM := invLiveAndBounds hOpB.2 hMaskL
        rw [evalBitAddrSpec_slots_agree hD hP, evalBitAddrSpec_slots_agree hS hP,
          evalInvExpr_slots_agree hM hP]
        cases evalBitAddrSpec? g2 mem hmem dst with | none => rfl | some _ =>
        cases evalBitAddrSpec? g2 mem hmem src with | none => rfl | some _ =>
        cases evalInvExpr g2 mem hmem mask with | none => rfl | some _ =>
        dsimp only
        refine withCheck_congr fun _ _ => withCheck_congr fun _ _ => ?_
        rw [bitAddrDisjRange_slots_agree hD hP, bitAddrDisjRange_slots_agree hS hP,
          invExprDisjRange_slots_agree hM hP]
      | bitBinary bop srcA srcB =>
        dsimp only; rw [hOp] at hOpB hOpL
        refine bit_ba2 hOpL fun hAL hBL => ?_
        cases hd : desc.dst? with | none => rfl | some dst =>
        dsimp only; rw [hd] at hDstL
        have hD := addrLiveAndBounds (hDstB dst hd) hDstL
        have hA := addrLiveAndBounds hOpB.1 hAL; have hB := addrLiveAndBounds hOpB.2 hBL
        rw [evalBitAddrSpec_slots_agree hD hP, evalBitAddrSpec_slots_agree hA hP,
          evalBitAddrSpec_slots_agree hB hP]
        cases evalBitAddrSpec? g2 mem hmem dst with | none => rfl | some _ =>
        cases evalBitAddrSpec? g2 mem hmem srcA with | none => rfl | some _ =>
        cases evalBitAddrSpec? g2 mem hmem srcB with | none => rfl | some _ =>
        dsimp only
        refine withCheck_congr fun _ _ => withCheck_congr fun _ _ =>
          withCheck_congr fun _ _ => ?_
        rw [bitAddrDisjRange_slots_agree hD hP, bitAddrDisjRange_slots_agree hA hP,
          bitAddrDisjRange_slots_agree hB hP]

/-- Main Wave-2 soundness theorem directly against `BankCfg` / `stepBank` / `PackedStepRel`. -/
public theorem checkMemBitKernelAt_packedStepRel_sound {P : Prog} {fn : FnInfo}
    {slice : Array Instr} {liveIn : Array (Array Bool)} {desc : MemBitKernelDesc}
    {c : BankCfg} {ex : MemBitExit} {hi' mem' : ByteArray} {hhi : c.hi.size < USize.size}
    (hwf : Prog.wf P = true) (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkMemBitKernelAt P.fns fn slice liveIn desc.headerOff = some desc)
    (hpc : c.pc.toNat = fn.entry.toNat + desc.headerOff)
    (hns : fn.numSlots.toNat * 8 ≤ c.hi.size) (hbank : CallBankOk c.bank)
    (hrun : execMemBitKernelHi desc c.hi c.mem hhi = .ok ex hi' mem') :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + desc.targetOff ex ∧
      PackedStepRel P c (.next pcEnd hiEnd mem' c.bank) ∧
      FrameLiveAgree fn.numSlots (liveIn.getD (desc.targetOff ex) #[]) hiEnd hi' ∧
      hiEnd.size = c.hi.size ∧ hi'.size = c.hi.size ∧ mem'.size = c.mem.size := by
  obtain ⟨pcEnd, hiEnd, hpcEnd, hloc, hag, hESz, hhi'Sz, hmem'Sz⟩ :=
    checkMemBitKernelAt_localSteps_sound hwf hbound hslice hchk hpc hns hrun
  exact ⟨pcEnd, hiEnd, hpcEnd, hloc.toPackedStepRel hbank, hag, hESz, hhi'Sz, hmem'Sz⟩

/-- Direct multi-step `VM.stepSafe` soundness theorem for `MemBitKernel`. -/
public theorem checkMemBitKernelAt_vmStepSafe_sound {P : Prog} {fn : FnInfo}
    {slice : Array Instr} {liveIn : Array (Array Bool)} {desc : MemBitKernelDesc}
    {s : VM.State} {ex : MemBitExit} {hi' mem' : ByteArray} {hhi : s.hi.size < USize.size}
    (hwf : Prog.wf P = true) (hbound : fn.entry.toNat + fn.codeLen.toNat ≤ P.code.size)
    (hslice : slice = extractSlice P.code fn)
    (hchk : checkMemBitKernelAt P.fns fn slice liveIn desc.headerOff = some desc)
    (hpc : s.pc.toNat = fn.entry.toNat + desc.headerOff)
    (hns : fn.numSlots.toNat * 8 ≤ s.hi.size)
    (hrun : execMemBitKernelHi desc s.hi s.mem hhi = .ok ex hi' mem') :
    ∃ pcEnd hiEnd, pcEnd.toNat = fn.entry.toNat + desc.targetOff ex ∧
      VMSafeSteps P s ⟨pcEnd, hiEnd, mem', s.stk, s.retCount⟩ ∧
      FrameLiveAgree fn.numSlots (liveIn.getD (desc.targetOff ex) #[]) hiEnd hi' ∧
      hiEnd.size = s.hi.size ∧ hi'.size = s.hi.size ∧ mem'.size = s.mem.size := by
  obtain ⟨pcEnd, hiEnd, hpcEnd, hloc, hag, hESz, hhi'Sz, hmem'Sz⟩ :=
    checkMemBitKernelAt_localSteps_sound hwf hbound hslice hchk hpc hns hrun
  exact ⟨pcEnd, hiEnd, hpcEnd, hloc.toVMSafeSteps s.stk s.retCount, hag, hESz, hhi'Sz, hmem'Sz⟩

/-- Side-table validator soundness (matching `checkMemSideTable_sound`). -/
public theorem checkMemBitSideTable_sound {P : Prog} {entries : Array (Nat × MemBitKernelDesc)}
    (hchk : checkMemBitSideTable P entries = true) {i : Nat} {fnIdx : Nat}
    {desc : MemBitKernelDesc} (hget : entries[i]? = some (fnIdx, desc)) :
    ∃ fn, P.fns[fnIdx]? = some fn ∧
      let slice := extractSlice P.code fn
      let liveIn := computeLiveHints P.fns fn slice
      checkFnLive P.fns fn slice liveIn = true ∧
      checkMemBitKernelAt P.fns fn slice liveIn desc.headerOff = some desc ∧
      memBitDescSlotsLive (liveIn.getD desc.headerOff #[]) desc = true :=
  checkKernelSideTable_sound_of memBitDesc_eq_of_beq
    (fun fn slice liveIn d => checkMemBitKernelAt P.fns fn slice liveIn d.headerOff)
    (fun _ _ liveIn d => memBitDescSlotsLive (liveIn.getD d.headerOff #[]) d) hchk hget

/-- Flat-`ByteArray` `execMemBitKernelHi` refines `execMemBitKernelFrame` under dirty
`FrameLiveRel` (matching `execMemKernelHi_refines_frame`). -/
public theorem execMemBitKernelHi_refines_frame {ns : UInt16} {hdrRow exitRow : Array Bool}
    {desc : MemBitKernelDesc} {af : List UInt64} {hi mem hi' mem' : ByteArray} {ex : MemBitExit}
    (hhi : hi.size < USize.size) (hrel : FrameLiveRel ns hdrRow af hi)
    (hbounds : MemBitDescSlotsInBounds ns.toNat desc)
    (hlive : memBitDescSlotsLive hdrRow desc = true)
    (hexitSz : exitRow.size = ns.toNat)
    (hprop : ∀ u, u < ns.toNat → exitRow.getD u false = true →
      u ≠ desc.sIdx.toNat → hdrRow.getD u false = true)
    (hrun : execMemBitKernelHi desc hi mem hhi = .ok ex hi' mem') :
    ∃ f', execMemBitKernelFrame desc af mem = some (ex, f', mem') ∧
      hi'.size = hi.size ∧ FrameLiveRel ns exitRow f' hi' := by
  rw [execMemBitKernelHi_eq] at hrun
  by_cases hsIdx : desc.sIdx.toNat * 8 + 7 < hi.size
  rotate_left
  · rw [dite_eq_right hsIdx] at hrun; cases hrun
  rw [dite_eq_left hsIdx] at hrun
  have hag : ∀ s : Slot, s.toNat < ns.toNat → hdrRow.getD s.toNat false = true →
      getSlotHiD hi hhi s = some (AVM.frameGet af s) := fun s hs hlv => by
    have hok : s.toNat * 8 + 7 < hi.size := hrel.slotOk hs
    unfold getSlotHiD; rw [dite_eq_left hok]
    exact congrArg some (hrel.get hs hlv hok hhi)
  cases hcore0 : runMemBitCore desc (getSlotHiD hi hhi) mem with
  | none => rw [hcore0] at hrun; cases hrun
  | some r =>
    rcases r with ⟨ex0, iOut, mOut⟩
    rw [hcore0] at hrun; dsimp only at hrun
    obtain ⟨rfl, rfl, rfl⟩ := KernelLinOut.ok.inj hrun
    have hcore : runMemBitCore desc (fun s => some (AVM.frameGet af s)) mem =
        some (ex0, iOut, mOut) := by
      rw [← runMemBitCore_slots_agree hbounds hlive hag]; exact hcore0
    have hsz' : (Frame.set hi desc.sIdx iOut hsIdx hhi).size = hi.size := Frame.set_size ..
    refine ⟨AVM.frameSet af desc.sIdx iOut, by unfold execMemBitKernelFrame; rw [hcore],
      hsz', by unfold AVM.frameSet; rw [List.length_set, hrel.1],
      hexitSz, hsz'.symm ▸ hrel.2.2.1, hsz'.symm ▸ hhi, fun s hs hlv hok hsz => ?_⟩
    rw [← getSlotD_eq hok hsz, getSlotD_set hsIdx hhi, frameGet_frameSet hrel.1 hbounds.1]
    by_cases hsi : s = desc.sIdx
    · rw [ite_eq_left hsi, ite_eq_left hsi]
    · rw [ite_eq_right hsi, ite_eq_right hsi]
      have hok0 := hrel.slotOk hs
      rw [getSlotD_eq hok0 hhi]
      exact hrel.get hs (hprop s.toNat hs hlv (fun h => hsi (UInt16.toNat.inj h))) hok0 hhi

end LeanQbe.T.FastInterp
