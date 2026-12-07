module

public import LeanQbe.T.Native.CtMem
public import LeanQbe.T.Examples.Native.Curve25519Limbs
import LeanQbe.T.Logic.MemLemmas
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared Arch-Free Constant-Time Test Helpers (`CtByteSemCommon`)

ISA-independent (`0` `Kraken.X64`/`Kraken.AArch64` imports, `<= std3`) ABIs, 256-bit secret input
builders, and separation-logic buffer-swapping lemmas shared by `CtByteSemX64`, `CtByteSemArm64`,
and `CtByteSemTest`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.Common.CtByteSemCommon

open Std Std.ExtHashMap LeanQbe.T LeanQbe.T.Native
open LeanQbe.T.Examples.Native.Curve25519Limbs

/-- Canonical 3-pointer bignum ABI `(out, pa, pb)` with `outBytes`-byte output scratch buffer and
two secret input buffers `[pa]` and `[pb]`. -/
@[expose] public def bignum3Abi (outBytes : Nat) : NativeAbi :=
  NativeAbi.ofArgs #[.scratchPtr 0, .ptr 0, .ptr 1] #[outBytes] #[(0, outBytes)]

/-- Pack two 256-bit integers `(a, b)` as 32-byte little-endian `NativeInputs`. -/
@[expose] public def sized32Inputs (a b : Nat) : NativeInputs :=
  sizedInputs #[SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b]

public theorem sized32Inputs_size (a b : Nat) : (sized32Inputs a b).size = 2 := by
  simp [sized32Inputs, sizedInputs]
#assert_std3 sized32Inputs_size

public theorem sized32Inputs_lengths (a b : Nat) :
    (sized32Inputs a b).toList.map List.length = [32, 32] := by
  simp [sized32Inputs, sizedInputs, SizedBytes.toList_length, SizedBytes.ofNat]
#assert_std3 sized32Inputs_lengths

public theorem bignum3Dom_sized32 (outBytes a b : Nat) (hw : outBytes ≤ 1024) :
    nativeArenaDom (bignum3Abi outBytes) maxNativeArenaBytes (sized32Inputs a b) = true := by
  rw [sized32Inputs, nativeArenaDom_sizedInputs]
  have hsum : (#[SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b].toList.map SizedBytes.len).sum =
      64 := rfl
  have hsz : (#[SizedBytes.ofNat 32 a, SizedBytes.ofNat 32 b] : Array SizedBytes).size = 2 := rfl
  simp only [nativeArenaDomSized, bignum3Abi, NativeAbi.ofArgs, NativeAbi.wellFormed,
    NativeAbi.outsWellFormed, maxNativeArenaBytes, hsum, hsz, Bool.and_eq_true, decide_eq_true_eq,
    List.all_cons, List.all_nil, List.sum_cons, List.sum_nil]
  simp
  omega
#assert_std3 bignum3Dom_sized32

/-- Replace the byte contents of `inBufs` with `bss` while keeping identical base pointers. -/
@[expose] public def swapBufBytes :
    List (BitVec 64 × List UInt8) → List (List UInt8) → List (BitVec 64 × List UInt8)
  | (p, _) :: r1, bs :: r2 => (p, bs) :: swapBufBytes r1 r2
  | _, _ => []

public theorem swapBufBytes_sameLayout :
    ∀ (b₁ : List (BitVec 64 × List UInt8)) (bss : List (List UInt8)),
      bss.map List.length = b₁.map (fun p => p.2.length) →
      SameBufLayout b₁ (swapBufBytes b₁ bss)
  | [], [], _ => rfl
  | _ :: _, [], h | [], _ :: _, h => by simp at h
  | (p, s₁) :: r₁, s₂ :: r₂, hlen => by
    simp only [List.map_cons, List.cons.injEq] at hlen
    simp only [SameBufLayout, swapBufBytes, List.map_cons, List.cons.injEq, Prod.mk.injEq]
    exact ⟨⟨trivial, hlen.1.symm⟩, swapBufBytes_sameLayout r₁ r₂ hlen.2⟩
#assert_std3 swapBufBytes_sameLayout

public theorem swapBufBytes_length :
    ∀ (b₁ : List (BitVec 64 × List UInt8)) (bss : List (List UInt8)),
      bss.length = b₁.length → (swapBufBytes b₁ bss).length = bss.length
  | [], [], _ => rfl
  | _ :: _, [], h | [], _ :: _, h => by simp at h
  | _ :: r₁, _ :: r₂, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp [swapBufBytes, swapBufBytes_length r₁ r₂ h]
#assert_std3 swapBufBytes_length

public theorem swapBufBytes_getElem_snd :
    ∀ (b₁ : List (BitVec 64 × List UInt8)) (bss : List (List UInt8))
      (hlen : bss.length = b₁.length) (i : Nat) (hi : i < bss.length),
      ((swapBufBytes b₁ bss)[i]'(by rw [swapBufBytes_length b₁ bss hlen]; exact hi)).2 = bss[i]
  | [], [], _, _, hi => nomatch hi
  | _ :: _, [], h, _, _ | [], _ :: _, h, _, _ => by simp at h
  | _ :: r₁, _ :: r₂, h, 0, _ => rfl
  | _ :: r₁, _ :: r₂, h, i + 1, hi => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    exact swapBufBytes_getElem_snd r₁ r₂ h i (Nat.lt_of_succ_lt_succ hi)
#assert_std3 swapBufBytes_getElem_snd

public theorem arenaMatchesInputs_swapBufBytes {inBufs₁ : List (BitVec 64 × List UInt8)}
    {ins₁ ins₂ : NativeInputs} (hm₁ : ArenaMatchesInputs inBufs₁ ins₁)
    (hlenEq : ins₂.toList.map List.length = ins₁.toList.map List.length) :
    SameBufLayout inBufs₁ (swapBufBytes inBufs₁ ins₂.toList) ∧
      ArenaMatchesInputs (swapBufBytes inBufs₁ ins₂.toList) ins₂ := by
  obtain ⟨hl₁, hget₁⟩ := hm₁
  have hb₁Map : inBufs₁.map (fun p => p.2.length) = ins₁.toList.map List.length := by
    apply List.ext_getElem (by simp [hl₁])
    intro i hi1 hi2
    simp only [List.getElem_map, Array.getElem_toList]
    rw [hget₁ i (by simpa using hi2)]
  have hlay := swapBufBytes_sameLayout inBufs₁ ins₂.toList (hlenEq.trans hb₁Map.symm)
  have hcnt : ins₂.toList.length = inBufs₁.length := by
    have := congrArg List.length (hlenEq.trans hb₁Map.symm); simpa using this
  refine ⟨hlay, ⟨(swapBufBytes_length inBufs₁ ins₂.toList hcnt).trans Array.length_toList, ?_⟩⟩
  intro i hi
  exact (swapBufBytes_getElem_snd inBufs₁ ins₂.toList hcnt i (by simpa using hi)).trans
    (Array.getElem_toList (xs := ins₂) hi)
#assert_std3 arenaMatchesInputs_swapBufBytes

public theorem arenaNoWrap_of_sameLayout :
    ∀ {b₁ b₂ : List (BitVec 64 × List UInt8)},
      SameBufLayout b₁ b₂ → ArenaNoWrap b₁ → ArenaNoWrap b₂
  | [], [], _, _ => fun _ h => nomatch h
  | _ :: _, [], h, _ | [], _ :: _, h, _ => by simp [SameBufLayout] at h
  | (p₁, s₁) :: r₁, (p₂, s₂) :: r₂, hlay, hnw => by
    simp only [SameBufLayout, List.map_cons, List.cons.injEq, Prod.mk.injEq] at hlay
    obtain ⟨⟨rfl, hlen⟩, hrest⟩ := hlay
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hmem
    · have h0 := hnw (p₁, s₁) List.mem_cons_self
      dsimp only at h0 ⊢; omega
    · exact arenaNoWrap_of_sameLayout hrest
        (fun x hx => hnw x (List.mem_cons_of_mem _ hx)) b hmem
#assert_std3 arenaNoWrap_of_sameLayout

public theorem evalNativeArg_eq_of_sameLayout {inBufs₁ inBufs₂ scrBufs :
    List (BitVec 64 × List UInt8)} (hlay : SameBufLayout inBufs₁ inBufs₂) (arg : NativeArg) :
    evalNativeArg inBufs₂ scrBufs arg = evalNativeArg inBufs₁ scrBufs arg := by
  have hget : ∀ k : Nat,
      (inBufs₂.getD k (0#64, [])).1 = (inBufs₁.getD k (0#64, [])).1 ∧
      (inBufs₂.getD k (0#64, [])).2.length = (inBufs₁.getD k (0#64, [])).2.length := by
    intro k
    have hm := congrArg (fun l => l[k]?) hlay
    simp only [List.getElem?_map, List.getD_eq_getElem?_getD] at hm ⊢
    cases h1 : inBufs₁[k]? <;> cases h2 : inBufs₂[k]? <;> simp [h1, h2] at hm ⊢
    exact ⟨hm.1.symm, hm.2.symm⟩
  cases arg with
  | imm _ | scratchPtr _ | scratchLen _ => rfl
  | ptr k => exact (hget k).1
  | len k => exact congrArg (BitVec.ofNat 64) (hget k).2
#assert_std3 evalNativeArg_eq_of_sameLayout

private theorem inter_empty_of_domEq {a₁ a₂ b₁ b₂ : Mem 64}
    (ha : MemDomEq a₂ a₁) (hb : MemDomEq b₂ b₁) (hd : a₁.inter b₁ = ∅) :
    a₂.inter b₂ = ∅ := by
  rw [ExtHashMap.eq_empty_iff_forall_not_mem]
  intro k hk
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
  exact not_mem_both_of_inter_empty hd ((ha k).mp hk.1) ((hb k).mp hk.2)

public theorem arenaMem_exists_of_sameLayout :
    ∀ {b₁ b₂ : List (BitVec 64 × List UInt8)},
      SameBufLayout b₁ b₂ → ∀ {m₁ : Mem 64}, arenaMem b₁ m₁ →
        ∃ m₂ : Mem 64, arenaMem b₂ m₂ ∧ MemDomEq m₂ m₁
  | [], [], _, m₁, hm₁ => by
    rw [arenaMem, emp_iff] at hm₁; subst hm₁
    exact ⟨∅, emp_iff.mpr rfl, fun _ => Iff.rfl⟩
  | _ :: _, [], h, _, _ | [], _ :: _, h, _, _ => by simp [SameBufLayout] at h
  | (p₁, s₁) :: r₁, (p₂, s₂) :: r₂, hlay, m₁, hm₁ => by
    simp only [SameBufLayout, List.map_cons, List.cons.injEq, Prod.mk.injEq] at hlay
    obtain ⟨⟨rfl, hlen⟩, hrest⟩ := hlay
    obtain ⟨mL₁, mR₁, rfl, hd₁, hmL₁, hmR₁⟩ := sep_iff.mp hm₁
    obtain ⟨mR₂, hmR₂, hdomR⟩ := arenaMem_exists_of_sameLayout hrest hmR₁
    have hdomL : MemDomEq (s₂.At p₁) mL₁ := fun k => by
      rw [← hmL₁, mem_At_iff, mem_At_iff, hlen]
    refine ⟨(s₂.At p₁).union mR₂,
      sep_iff.mpr ⟨s₂.At p₁, mR₂, rfl, inter_empty_of_domEq hdomL hdomR hd₁, rfl, hmR₂⟩,
      fun k => ?_⟩
    rw [mem_union_iff_or, mem_union_iff_or, hdomL k, hdomR k]
#assert_std3 arenaMem_exists_of_sameLayout

public theorem sep_swap_inBufs {inBufs₁ inBufs₂ scrBufs : List (BitVec 64 × List UInt8)}
    {F R : Mem 64 → Prop} {m₁ : Mem 64} (hlay : SameBufLayout inBufs₁ inBufs₂)
    (hm₁ : ((arenaMem inBufs₁ ⋆ arenaMem scrBufs) ⋆ F ⋆ R) m₁) :
    ∃ m₂ : Mem 64, ((arenaMem inBufs₂ ⋆ arenaMem scrBufs) ⋆ F ⋆ R) m₂ := by
  obtain ⟨mfR₁, mR, rfl, hd1, hmfR₁, hmR⟩ := sep_iff.mp hm₁
  obtain ⟨ma₁, mF, rfl, hd2, hma₁, hmF⟩ := sep_iff.mp hmfR₁
  obtain ⟨mIn₁, mScr, rfl, hd3, hmIn₁, hmScr⟩ := sep_iff.mp hma₁
  obtain ⟨mIn₂, hmIn₂, hdomIn⟩ := arenaMem_exists_of_sameLayout hlay hmIn₁
  have hdomA : MemDomEq (mIn₂.union mScr) (mIn₁.union mScr) := fun k => by
    rw [mem_union_iff_or, mem_union_iff_or, hdomIn k]
  have hdomAF : MemDomEq ((mIn₂.union mScr).union mF) ((mIn₁.union mScr).union mF) := fun k => by
    rw [mem_union_iff_or (m₁ := mIn₂.union mScr), mem_union_iff_or (m₁ := mIn₁.union mScr), hdomA k]
  refine ⟨((mIn₂.union mScr).union mF).union mR,
    sep_iff.mpr ⟨_, mR, rfl, inter_empty_of_domEq hdomAF (fun _ => Iff.rfl) hd1,
      sep_iff.mpr ⟨_, mF, rfl, inter_empty_of_domEq hdomA (fun _ => Iff.rfl) hd2,
        sep_iff.mpr ⟨mIn₂, mScr, rfl, inter_empty_of_domEq hdomIn (fun _ => Iff.rfl) hd3,
          hmIn₂, hmScr⟩, hmF⟩, hmR⟩⟩
#assert_std3 sep_swap_inBufs

public theorem entry_pc_ne_ra {baseAddr ra : Int64} {sz off : Nat}
    (hfit : baseAddr.toUInt64.toNat + sz < 2 ^ 64) (hoff : off < sz)
    (hra : RaOutsideImage baseAddr sz ra) :
    baseAddr + Int64.ofNat off ≠ ra := by
  intro heq
  have hnat : (baseAddr + Int64.ofNat off).toUInt64.toNat =
      baseAddr.toUInt64.toNat + off := by
    have hadd : (baseAddr + Int64.ofNat off).toBitVec.toNat =
        (baseAddr.toBitVec.toNat + (Int64.ofNat off).toBitVec.toNat) % 2 ^ 64 := by
      simp [Int64.toBitVec_add, BitVec.toNat_add]
    change (baseAddr + Int64.ofNat off).toBitVec.toNat = _
    rw [hadd, Int64.toBitVec_ofNat', BitVec.toNat_ofNat]
    have hb : baseAddr.toBitVec.toNat = baseAddr.toUInt64.toNat := rfl
    omega
  have hn := congrArg (fun v => v.toUInt64.toNat) heq
  rw [hnat] at hn
  rcases hra with hlt | hgt <;> omega
#assert_std3 entry_pc_ne_ra

end LeanQbeTest.T.Common.CtByteSemCommon
