module

public import LeanQbe.T.Native.Spec
public import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.OpsLemmas

/-!
# Arch-Free Native Call Arena & Domain Helpers (`LeanQbe.T.Native.Arena`)

Pure, ISA-independent (`0` `Kraken.X64`/`Kraken.AArch64` imports, `0` `@[extern]`, `0` `unsafe`,
`0` custom axioms, `<= std3`) separation-logic arena definitions and lemmas shared by both
`LeanQbe.T.Amd64.NativeBridge` and `LeanQbe.T.Arm64.NativeBridge`:
- `maxNativeStack` (`32768` B) and `maxNativeArenaBytes` (`2^40` B, matching native `Code.call`).
- `evalNativeArg`, `arenaMem`, `arenaMem_append`, `ArenaMatchesInputs`, `ArenaMatchesScratch`,
  `ArenaNoWrap`, `RaOutsideImage`, and `nativeArenaDom`.
- Contiguous arena builder `layoutBufs` with length, element, non-wraparound, and separation-logic
  (`layoutBufs_arenaMem`) lemmas, plus stack-region splitting (`region_split_bound`).
-/

set_option autoImplicit false
set_option compiler.extract_closed false
set_option backward.match.sparseCases false

namespace LeanQbe.T.Native

open Std Std.ExtHashMap
open LeanQbe.T

/-- Default stack reservation budget matching LeanQbe's `LinkedCert` stack bound (`32768` B). -/
@[expose] public def maxNativeStack : Nat := 32768

/-- Default maximum combined arena size (`2^40` B, matching `LeanQbe.Native.Code.call`). -/
@[expose] public def maxNativeArenaBytes : Nat := 2 ^ 40

/-- Evaluate a `NativeArg` against concrete input (`inBufs`) and scratch (`scrBufs`) tables. -/
@[expose] public def evalNativeArg (inBufs scrBufs : List (BitVec 64 × List UInt8))
    (a : NativeArg) : BitVec 64 :=
  NativeArg.casesOn a
    (fun v => v.toBitVec)
    (fun i => (inBufs.getD i (0#64, [])).1)
    (fun i => BitVec.ofNat 64 (inBufs.getD i (0#64, [])).2.length)
    (fun j => (scrBufs.getD j (0#64, [])).1)
    (fun j => BitVec.ofNat 64 (scrBufs.getD j (0#64, [])).2.length)

/-- Disjoint separation-logic heap occupied by all buffers in `bufs`. -/
@[expose] public def arenaMem : List (BitVec 64 × List UInt8) → Mem 64 → Prop
  | [] => emp
  | (ptr, bs) :: rest => Eq (bs.At ptr) ⋆ arenaMem rest

public theorem arenaMem_append (a b : List (BitVec 64 × List UInt8)) :
    arenaMem (a ++ b) = (arenaMem a ⋆ arenaMem b) := by
  induction a with
  | nil => exact (Std.ExtHashMap.emp_sep (arenaMem b)).symm
  | cons p rest ih =>
    rcases p with ⟨ptr, bs⟩
    dsimp only [List.cons_append, arenaMem]
    rw [ih, sep_assoc]

/-- Exact input buffer agreement: `inBufs` mirrors `ins` verbatim in length and contents. -/
@[expose] public def ArenaMatchesInputs (inBufs : List (BitVec 64 × List UInt8))
    (ins : NativeInputs) : Prop :=
  ∃ hlen : inBufs.length = ins.size,
    ∀ (i : Nat) (hi : i < ins.size), (inBufs[i]'(hlen ▸ hi)).2 = ins[i]

/-- Exact mutable scratch buffer agreement: `scrBufs` mirrors `scratch` as zero-filled buffers. -/
@[expose] public def ArenaMatchesScratch (scrBufs : List (BitVec 64 × List UInt8))
    (scratch : ScratchSpec) : Prop :=
  ∃ hlen : scrBufs.length = scratch.size,
    ∀ (j : Nat) (hj : j < scratch.size),
      (scrBufs[j]'(hlen ▸ hj)).2 = List.replicate scratch[j] 0

/-- No 64-bit address wraparound for any buffer in `bufs` (O3). -/
@[expose] public def ArenaNoWrap (bufs : List (BitVec 64 × List UInt8)) : Prop :=
  ∀ b ∈ bufs, b.1.toNat + b.2.length < 2 ^ 64

/-- Return address `ra` lies strictly outside the mapped code image `[baseAddr, baseAddr + sz]`. -/
@[expose] public def RaOutsideImage (baseAddr : Int64) (textSize : Nat) (ra : Int64) : Prop :=
  ra.toUInt64.toNat < baseAddr.toUInt64.toNat ∨
  baseAddr.toUInt64.toNat + textSize < ra.toUInt64.toNat

/-- Decidable arena domain guard: `abi.wellFormed ins.size` plus combined input + scratch byte
length `≤ maxBytes` (default `2^40`, matching `LeanQbe.Native.Code.call`). -/
@[expose] public def nativeArenaDom (abi : NativeAbi) (maxBytes : Nat := maxNativeArenaBytes) :
    NativeDom :=
  abi.guardDom fun ins =>
    decide ((ins.toList.map List.length).sum + abi.scratch.toList.sum ≤ maxBytes)

public theorem bv64_sub_add_sub (rsp : BitVec 64) {b M : Nat} (hb : b ≤ M) :
    (rsp - BitVec.ofNat 64 M) + BitVec.ofNat 64 (M - b) = rsp - BitVec.ofNat 64 b := by
  have hsum : BitVec.ofNat 64 b + BitVec.ofNat 64 (M - b) = BitVec.ofNat 64 M := by
    rw [← BitVec.ofNat_add, Nat.add_sub_of_le hb]
  rw [← BitVec.add_sub_cancel ((rsp - BitVec.ofNat 64 M) + BitVec.ofNat 64 (M - b))
      (BitVec.ofNat 64 b),
    BitVec.add_assoc, BitVec.add_comm (BitVec.ofNat 64 (M - b)), hsum, BitVec.sub_add_cancel]

/-- Split a stack `region (rsp - M) M` into a low caller-frame prefix `(M - b)` and a top
`b`-byte entry frame for any `b ≤ M < 2^64`. -/
public theorem region_split_bound (rsp : BitVec 64) {b M : Nat}
    (hb : b ≤ M) (hM : M < 2 ^ 64) {m : Mem 64}
    (hreg : region (rsp - BitVec.ofNat 64 M) M m) :
    (region (rsp - BitVec.ofNat 64 M) (M - b) ⋆
     region (rsp - BitVec.ofNat 64 b) b) m := by
  rcases hreg with ⟨bs, hlen, rfl⟩
  let lo := bs.take (M - b)
  let hi := bs.drop (M - b)
  have hloLen : lo.length = M - b := by
    rw [List.length_take, hlen, Nat.min_eq_left (Nat.sub_le M b)]
  have hhiLen : hi.length = b := by
    rw [List.length_drop, hlen, Nat.sub_sub_self hb]
  have hcat : bs = lo ++ hi := (List.take_append_drop (M - b) bs).symm
  have htot : lo.length + hi.length ≤ 2 ^ 64 := by
    rw [hloLen, hhiLen, Nat.sub_add_cancel hb]
    exact Nat.le_of_lt hM
  have hsep := Mem.At_append_sep lo hi (rsp - BitVec.ofNat 64 M) htot
  rw [hloLen, bv64_sub_add_sub rsp hb] at hsep
  have hmemEq : (Eq (lo.At (rsp - BitVec.ofNat 64 M)) ⋆
      Eq (hi.At (rsp - BitVec.ofNat 64 b))) (bs.At (rsp - BitVec.ofNat 64 M)) := by
    rw [hcat, ← hsep]
  exact sep_mono (fun _ heq => ⟨lo, hloLen, heq.symm⟩)
    (sep_mono_r (fun _ heq => ⟨hi, hhiLen, heq.symm⟩) hmemEq)

/-- Contiguous byte-buffer layout starting at `p` for constructing conforming initial arenas. -/
@[expose] public def layoutBufs (p : BitVec 64) :
    List (List UInt8) → List (BitVec 64 × List UInt8)
  | [] => []
  | bs :: rest => (p, bs) :: layoutBufs (p + BitVec.ofNat 64 bs.length) rest

public theorem layoutBufs_length (p : BitVec 64) (bss : List (List UInt8)) :
    (layoutBufs p bss).length = bss.length := by
  induction bss generalizing p with
  | nil => rfl
  | cons bs rest ih =>
    dsimp only [layoutBufs, List.length_cons]
    exact congrArg Nat.succ (ih (p + BitVec.ofNat 64 bs.length))

public theorem layoutBufs_getElem_snd (p : BitVec 64) (bss : List (List UInt8))
    (i : Nat) (hi : i < bss.length) :
    ((layoutBufs p bss)[i]'(by rw [layoutBufs_length]; exact hi)).2 = bss[i] := by
  induction bss generalizing p i with
  | nil => cases hi
  | cons bs rest ih =>
    cases i with
    | zero => rfl
    | succ k => exact ih (p + BitVec.ofNat 64 bs.length) k (Nat.lt_of_succ_lt_succ hi)

public theorem list_flatten_length_eq_sum (bss : List (List UInt8)) :
    bss.flatten.length = (bss.map List.length).sum := by
  induction bss with
  | nil => rfl
  | cons bs rest ih =>
    rw [List.flatten_cons, List.length_append, List.map_cons, List.sum_cons, ih]

public theorem layoutBufs_append (p : BitVec 64) (xs ys : List (List UInt8)) :
    layoutBufs p (xs ++ ys) =
      layoutBufs p xs ++ layoutBufs (p + BitVec.ofNat 64 xs.flatten.length) ys := by
  induction xs generalizing p with
  | nil =>
    change layoutBufs p ys = layoutBufs (p + 0#64) ys
    rw [BitVec.add_zero]
  | cons bs rest ih =>
    dsimp only [List.cons_append, layoutBufs]
    rw [List.flatten_cons, List.length_append, ih (p + BitVec.ofNat 64 bs.length),
      BitVec.add_assoc, ← BitVec.ofNat_add]

public theorem layoutBufs_noWrap (p : BitVec 64) (bss : List (List UInt8))
    (hfit : p.toNat + bss.flatten.length < 2 ^ 64) :
    ArenaNoWrap (layoutBufs p bss) := by
  induction bss generalizing p with
  | nil => intro _ hb; cases hb
  | cons bs rest ih =>
    rw [List.flatten_cons, List.length_append] at hfit
    have hbs : p.toNat + bs.length < 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_add_right bs.length _) p.toNat) hfit
    intro b hb
    dsimp only [layoutBufs] at hb
    rcases List.mem_cons.mp hb with rfl | hmem
    · exact hbs
    · have hp' : (p + BitVec.ofNat 64 bs.length).toNat = p.toNat + bs.length := by
        rw [BitVec.toNat_add, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left bs.length p.toNat) hbs),
          Nat.mod_eq_of_lt hbs]
      have hfit' : (p + BitVec.ofNat 64 bs.length).toNat + rest.flatten.length < 2 ^ 64 := by
        rw [hp', Nat.add_assoc]
        exact hfit
      exact ih (p + BitVec.ofNat 64 bs.length) hfit' b hmem

public theorem layoutBufs_arenaMem (p : BitVec 64) (bss : List (List UInt8))
    (hlen : bss.flatten.length ≤ 2 ^ 64) :
    arenaMem (layoutBufs p bss) (bss.flatten.At p) := by
  induction bss generalizing p with
  | nil =>
    dsimp only [layoutBufs, arenaMem]
    rw [emp_iff, ExtHashMap.eq_empty_iff_forall_not_mem]
    intro k hk
    rw [mem_At_iff] at hk
    rcases hk with ⟨_, hi, _⟩
    cases hi
  | cons bs rest ih =>
    rw [List.flatten_cons, List.length_append] at hlen
    rw [List.flatten_cons]
    have hsep := Mem.At_append_sep bs rest.flatten p hlen
    have hmem : (Eq (bs.At p) ⋆ Eq (rest.flatten.At (p + BitVec.ofNat 64 bs.length)))
        ((bs ++ rest.flatten).At p) := by
      rw [← hsep]
    exact sep_mono_r
      (fun _ heq => heq ▸ ih (p + BitVec.ofNat 64 bs.length)
        (Nat.le_trans (Nat.le_add_left _ bs.length) hlen))
      hmem

/-! ## Output Buffer Read-Back (`ArenaReadsOuts`) -/

/-- Exact read-back of `outsSpec : Array (Nat × Nat)` from `m : Mem 64` using the scratch buffer
base addresses in `scrBufs`. Each `(j, len)` entry in `outsSpec` reads `len` bytes starting at
`(scrBufs.getD j (0#64, [])).1`. -/
@[expose] public def ArenaReadsOuts (m : Mem 64)
    (scrBufs : List (BitVec 64 × List UInt8))
    (outsSpec : Array (Nat × Nat)) (outs : NativeOutputs) : Prop :=
  ∃ hlen : outs.size = outsSpec.size,
    ∀ (k : Nat) (hk : k < outsSpec.size),
      m.loadBytes (scrBufs.getD outsSpec[k].1 (0#64, [])).1 outsSpec[k].2 =
        some (outs[k]'(hlen ▸ hk))

public theorem ArenaReadsOuts.empty {m : Mem 64} {scrBufs : List (BitVec 64 × List UInt8)} :
    ArenaReadsOuts m scrBufs #[] #[] :=
  ⟨rfl, fun _ hk => nomatch hk⟩

public theorem ArenaReadsOuts.singleton {m : Mem 64} {scrBufs : List (BitVec 64 × List UInt8)}
    {j len : Nat} {bs : List UInt8}
    (h : m.loadBytes (scrBufs.getD j (0#64, [])).1 len = some bs) :
    ArenaReadsOuts m scrBufs #[(j, len)] #[bs] :=
  ⟨rfl, fun k hk => by
    cases Nat.lt_one_iff.mp hk
    exact h⟩

public theorem ArenaReadsOuts.unique {m : Mem 64} {scrBufs : List (BitVec 64 × List UInt8)}
    {outsSpec : Array (Nat × Nat)} {o₁ o₂ : NativeOutputs}
    (h₁ : ArenaReadsOuts m scrBufs outsSpec o₁)
    (h₂ : ArenaReadsOuts m scrBufs outsSpec o₂) : o₁ = o₂ := by
  obtain ⟨hl₁, hg₁⟩ := h₁
  obtain ⟨hl₂, hg₂⟩ := h₂
  apply Array.ext
  · exact hl₁.trans hl₂.symm
  · intro k hk₁ _
    have hk : k < outsSpec.size := hl₁ ▸ hk₁
    have eq1 := hg₁ k hk
    have eq2 := hg₂ k hk
    rw [eq1] at eq2
    exact Option.some.inj eq2

public theorem loadBytes_mono_sep {m mBig : Mem 64} {F : Mem 64 → Prop}
    {a : BitVec 64} {n : Nat} {bs : List UInt8}
    (hsep : (Eq m ⋆ F) mBig) (hload : m.loadBytes a n = some bs) :
    mBig.loadBytes a n = some bs := by
  obtain ⟨m₁, f, rfl, hd, rfl, _⟩ := sep_iff.mp hsep
  rw [← hload, mem_loadBytes_def, mem_loadBytes_def]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hmem : a + BitVec.ofNat 64 i ∈ m := Mem.mem_of_loadBytes hload (List.mem_range.mp hi)
  have hnf : a + BitVec.ofNat 64 i ∉ f := fun hf =>
    (ExtHashMap.eq_empty_iff_forall_not_mem.mp hd _)
      (by rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff]; exact ⟨hmem, hf⟩)
  rw [ExtHashMap.get?_eq_getElem?, ExtHashMap.get?_eq_getElem?,
    ExtHashMap.union_eq, ExtHashMap.getElem?_union, ExtHashMap.getElem?_eq_none hnf]
  rfl

public theorem ArenaReadsOuts.mono_sep {m mBig : Mem 64} {F : Mem 64 → Prop}
    {scrBufs : List (BitVec 64 × List UInt8)} {outsSpec : Array (Nat × Nat)}
    {outs : NativeOutputs}
    (hsep : (Eq m ⋆ F) mBig) (h : ArenaReadsOuts m scrBufs outsSpec outs) :
    ArenaReadsOuts mBig scrBufs outsSpec outs :=
  ⟨h.1, fun k hk => loadBytes_mono_sep hsep (h.2 k hk)⟩

end LeanQbe.T.Native
