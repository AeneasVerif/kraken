module

public import LeanQbe.T.Examples.Crypto.Blake3.Proofs
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.InterpCodec
public import LeanQbe.T.Native.ExecConfig
public import LeanQbe.T.FastInterp.Entry
public import LeanQbe.T.FastInterp.SlotAllocLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.FastInterp.LayoutLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# Arch-Free Native, Dual-Arch `Realization` Lift, & `FastInterp` Certificate for `blake3_compress`

Strictly `<= std3` (`0` sorry, `0` unsafe, `0` warnings, `0` arch imports):
1. **`blake3Unit` & `blake3InterpReal`**: verified `QbeUnit` and `InterpRealization` for the
   branch-free 7-round `blake3_compress(out, cv, block, meta) -> 0` module.
2. **32-bit LE byte marshaling bridges**: exact correspondence between `bytesOf (t := i32)`,
   `array (t := i32)`, and `Spec.wordsToLEBytes` / `Spec.leBytesToWords`.
3. **`blake3Proc` (`NativeProc`) & `blake3_callSpec`**: arch-free byte-buffer contract
   (`blake3Abi`, `blake3Dom`, `blake3Post`) over `blake3Unit` with zero wrapper branches.
4. **Dual-Arch `Realization sem blake3Unit` Parametric Soundness**: `blake3_realization_spec`,
   `blake3_realization_consistent`, `blake3_realization_exists_returns`, and closed byte-exact
   official BLAKE3 vector corollaries valid for BOTH `Amd64.Native.byteSem` and
   `Arm64.Native.byteSem`.
5. **Verified Fuel-Free `FastInterp` (`Verified6` + `SlotAlloc` + `Fuse` + `Pack64`)**:
   `blake3_spec6At`, `blake3Verified6`, and `blake3_fastinterp_eq_spec`.
6. **Strict `#assert_std3` Axiom Audits** across all `Spec`, `Program`, `Proofs`, and `Cert`
   theorems.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.Blake3

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.FastInterp LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Crypto.Blake3.Spec

/-! ## 1. Verified `QbeUnit` & `InterpRealization` -/

/-- Verified single-function `QbeUnit` for `blake3_compress`. -/
@[expose] public def blake3Unit : QbeUnit :=
  ⟨blake3Module, blake3Env, blake3_moduleOk⟩

/-- Verified interpreter realization of `blake3Unit`. -/
@[expose, interp_realization] public def blake3InterpReal : InterpRealization blake3Unit :=
  InterpRealization.ofUnit blake3Unit rfl

public theorem blake3FiModule_externs : blake3FiModule.externs = [] := rfl

public theorem blake3CompressFiFn_mem : blake3CompressFiFn ∈ blake3FiModule.fns := by
  simp [blake3FiModule]

/-! ## 2. 32-Bit Little-Endian Byte Marshaling Bridges (`array i32` <-> `Spec.wordsToLEBytes`) -/

private theorem int_toBytes4_word (w : Word) :
    Int.toBytes 4 w.toInt = wordToLEBytes w := by
  rw [← Int.toBytes_emod 4 w.toInt]
  have htake : w.toInt.take 32 = (w.toNat : Int) := by
    simp only [Int.take, BitVec.toInt_eq_msb_cond]
    have hlt : w.toNat < 2 ^ 32 := w.isLt
    cases w.msb
    · simp only [Bool.false_eq_true, ↓reduceIte]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
    · simp only [↓reduceIte]
      have hsub : (w.toNat : Int) - ((2 : Nat) ^ 32 : Nat) =
          (w.toNat : Int) + (-1 : Int) * (2 : Int) ^ 32 := by
        change (w.toNat : Int) - (2 : Int) ^ 32 = _
        omega
      rw [hsub, Int.add_mul_emod_self_right]
      exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (by omega)
  rw [htake]
  have hlt : w.toNat < 2 ^ 32 := w.isLt
  dsimp only [Int.toBytes, Int.take, wordToLEBytes, Nat.toUInt8]
  have hb0 : UInt8.ofNat (((w.toNat : Int) % (2 : Int) ^ 8).toNat) =
      UInt8.ofNat (w.toNat % 256) := by
    apply congrArg UInt8.ofNat; omega
  have hb1 : UInt8.ofNat (((((w.toNat : Int) / 256) % (2 : Int) ^ 8).toNat)) =
      UInt8.ofNat ((w.toNat / 256) % 256) := by
    apply congrArg UInt8.ofNat; omega
  have hb2 : UInt8.ofNat ((((((w.toNat : Int) / 256) / 256) % (2 : Int) ^ 8).toNat)) =
      UInt8.ofNat ((w.toNat / 65536) % 256) := by
    apply congrArg UInt8.ofNat; omega
  have hb3 : UInt8.ofNat (((((((w.toNat : Int) / 256) / 256) / 256) % (2 : Int) ^ 8).toNat)) =
      UInt8.ofNat ((w.toNat / 16777216) % 256) := by
    apply congrArg UInt8.ofNat; omega
  rw [hb0, hb1, hb2, hb3]

/-- Exact equality between `bytesOf (t := i32)` and `Spec.wordsToLEBytes`. -/
public theorem bytesOf_i32_eq_wordsToLEBytes (ws : List Word) :
    bytesOf (t := i32) ws = wordsToLEBytes ws := by
  induction ws with
  | nil => rfl
  | cons w rest ih =>
    change Int.toBytes 4 ((toBits i32 w).setWidth 32).toInt ++ bytesOf (t := i32) rest =
      wordToLEBytes w ++ wordsToLEBytes rest
    have hw : ((toBits i32 w).setWidth 32) = w := rfl
    rw [hw, int_toBytes4_word w, ih]

public theorem wordsToLEBytes_length (ws : List Word) :
    (wordsToLEBytes ws).length = 4 * ws.length := by
  rw [← bytesOf_i32_eq_wordsToLEBytes, bytesOf_length]
  rfl

private theorem wordToLEBytes_leBytesToWord {bs : List UInt8} (hlen : bs.length = 4) :
    wordToLEBytes (leBytesToWord bs) = bs := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, _ | _⟩⟩⟩⟩ <;> simp at hlen
  have h0 := b0.toNat_lt
  have h1 := b1.toNat_lt
  have h2 := b2.toNat_lt
  have h3 := b3.toNat_lt
  dsimp only [leBytesToWord, wordToLEBytes, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]
  have hsum : b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat < 2 ^ 32 := by
    omega
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsum]
  have e0 : UInt8.ofNat
      ((b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat) % 256) = b0 := by
    rw [show (b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat) % 256 =
      b0.toNat by omega]
    exact UInt8.ofNat_toNat
  have e1 : UInt8.ofNat
      (((b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat) / 256) % 256) =
      b1 := by
    rw [show ((b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat) / 256) % 256 =
      b1.toNat by omega]
    exact UInt8.ofNat_toNat
  have e2 : UInt8.ofNat
      (((b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat) / 65536) % 256) =
      b2 := by
    rw [show ((b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat) / 65536) %
      256 = b2.toNat by omega]
    exact UInt8.ofNat_toNat
  have e3 : UInt8.ofNat
      (((b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat) / 16777216) % 256) =
      b3 := by
    rw [show ((b0.toNat + 256 * b1.toNat + 65536 * b2.toNat + 16777216 * b3.toNat) / 16777216) %
      256 = b3.toNat by omega]
    exact UInt8.ofNat_toNat
  rw [e0, e1, e2, e3]

private theorem leBytesToWord_take4 (bs : List UInt8) (h : 4 ≤ bs.length) :
    leBytesToWord bs = leBytesToWord (bs.take 4) := by
  rcases bs with _ | ⟨b0, _ | ⟨b1, _ | ⟨b2, _ | ⟨b3, rest⟩⟩⟩⟩ <;> simp at h
  rfl

public theorem leBytesToWords_length : ∀ (k : Nat) (bs : List UInt8),
    (leBytesToWords k bs).length = k
  | 0, _ => rfl
  | k + 1, bs => by simp [leBytesToWords, leBytesToWords_length k]

public theorem wordsToLEBytes_leBytesToWords :
    ∀ (k : Nat) (bs : List UInt8), bs.length = 4 * k →
      wordsToLEBytes (leBytesToWords k bs) = bs
  | 0, bs, hlen => by
    have hnil : bs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil; rfl
  | k + 1, bs, hlen => by
    have h4 : 4 ≤ bs.length := by omega
    change wordToLEBytes (leBytesToWord bs) ++
      wordsToLEBytes (leBytesToWords k (bs.drop 4)) = bs
    rw [leBytesToWord_take4 bs h4,
      wordToLEBytes_leBytesToWord (List.length_take_of_le h4),
      wordsToLEBytes_leBytesToWords k (bs.drop 4) (by rw [List.length_drop, hlen]; omega),
      List.take_append_drop 4 bs]

public theorem array_i32_eq_wordsToLEBytes_At (p : BitVec 64) (ws : List Word)
    (h : 4 * ws.length ≤ 2 ^ 64) :
    array (t := i32) p ws = Eq ((wordsToLEBytes ws).At p) := by
  funext m
  apply propext
  constructor
  · intro hm
    have heq := array_eq_bytesOf (t := i32) p ws (by simpa [Ty.bytes, Ty.size] using h) hm
    rw [bytesOf_i32_eq_wordsToLEBytes] at heq
    exact heq.symm
  · intro hm
    rw [← hm, ← bytesOf_i32_eq_wordsToLEBytes]
    exact array_bytes (t := i32) p ws (by simpa [Ty.bytes, Ty.size] using h)

private theorem bytesToCV_toList (bs : List UInt8) :
    (bytesToCV bs).toList = leBytesToWords 8 bs := by
  dsimp only [bytesToCV, wordsToCV, CV.toList, leBytesToWords, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]

private theorem bytesToBlock_toList (bs : List UInt8) :
    (bytesToBlock bs).toList = leBytesToWords 16 bs := by
  dsimp only [bytesToBlock, wordsToBlock, Block.toList, leBytesToWords, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]

private theorem bytesToMeta_toList (bs : List UInt8) :
    (bytesToMeta bs).toList = leBytesToWords 4 bs := by
  dsimp only [bytesToMeta, wordsToMeta, Meta.toList, leBytesToWords, List.getD,
    List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some]

private theorem wordsToLEBytes_rep16_zero :
    wordsToLEBytes (List.replicate 16 0#32) = List.replicate 64 0 := by
  decide +kernel

public theorem compressBytes_length (cvB blkB mtB : List UInt8) :
    (compressBytes cvB blkB mtB).length = 64 := by
  simp [compressBytes, wordsToLEBytes_length, State.toList]

/-! ## 3. Byte-Buffer ABI, Domain, Postcondition, & `NativeProc` -/

/-- Native byte-buffer C ABI for `blake3_compress(out, cv, block, meta) -> 0`:
- `scrBufs[0]` = 64-byte zeroed output buffer (`out`)
- `ins[0]` = 32-byte chaining value (`cv`)
- `ins[1]` = 64-byte message block (`block`)
- `ins[2]` = 16-byte metadata (`meta` = `[counterLo, counterHi, blockLen, flags]`). -/
@[expose] public def blake3Abi : NativeAbi :=
  NativeAbi.ofArgs #[.scratchPtr 0, .ptr 0, .ptr 1, .ptr 2] #[64] #[(0, 64)]

/-- Exact-size arena domain for `blake3_compress` (`32B cv`, `64B block`, `16B meta`). -/
@[expose] public def blake3Dom : NativeDom :=
  blake3Abi.guardDom fun ins =>
    decide (ins.size = 3 ∧
      (ins.toList.getD 0 []).length = 32 ∧
      (ins.toList.getD 1 []).length = 64 ∧
      (ins.toList.getD 2 []).length = 16 ∧
      (ins.toList.map List.length).sum + blake3Abi.scratch.toList.sum ≤ maxNativeArenaBytes)

/-- Functional byte-level postcondition for `blake3_compress`: returns `rc = 0#64` and writes the
exact 64-byte XOF block `Spec.compressBytes cvB blkB mtB` into `obs.outs[0]`. -/
@[expose] public def blake3Post : NativePost := fun ins obs =>
  obs.rc = 0#64 ∧
  obs.outs.size = 1 ∧
  obs.outs[0]! =
    compressBytes (ins.toList.getD 0 []) (ins.toList.getD 1 []) (ins.toList.getD 2 [])

/-- Any `(32B, 64B, 16B)` input triple lies in `blake3Dom`. -/
public theorem blake3Dom_of_sizes {cvB blkB mtB : List UInt8}
    (hcv : cvB.length = 32) (hblk : blkB.length = 64) (hmt : mtB.length = 16) :
    blake3Dom #[cvB, blkB, mtB] = true := by
  simp only [blake3Dom, NativeAbi.guardDom, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨by simp [blake3Abi, NativeAbi.ofArgs, NativeAbi.wellFormed, NativeAbi.outsWellFormed],
    rfl, ?_⟩
  simp [hcv, hblk, hmt, blake3Abi, NativeAbi.ofArgs, maxNativeArenaBytes]

/-- Arch-free `QbeCallSpec` contract for `blake3_compress` over `blake3Unit`. -/
public theorem blake3_callSpec :
    QbeCallSpec blake3Unit "blake3_compress" blake3Abi blake3Dom blake3Post := by
  refine ⟨blake3Compress, ?_, rfl, ?_, ?_⟩
  · simp [blake3Unit, blake3Module, blake3CompressFn, nativeSig, blake3Abi, NativeAbi.ofArgs]
  · intro ins hdom
    simp only [blake3Dom, nativeArenaDom, NativeAbi.guardDom, Bool.and_eq_true,
      decide_eq_true_eq] at hdom ⊢
    exact ⟨hdom.1, hdom.2.2.2.2.2⟩
  · intro ins hdom inBufs scrBufs ⟨hinLen, hinEq⟩ ⟨hscrLen, hscrEq⟩ _ _ m hm
    have hextra := of_decide_eq_true (NativeAbi.extra_of_guardDom hdom)
    rcases hextra with ⟨hsz3, hl0, hl1, hl2, _⟩
    have hin3 : inBufs.length = 3 := by omega
    have hscr1 : scrBufs.length = 1 := by simpa [blake3Abi, NativeAbi.ofArgs] using hscrLen
    rcases inBufs with _ | ⟨⟨cvP, cvB⟩, _ | ⟨⟨blkP, blkB⟩, _ | ⟨⟨mtP, mtB⟩, _ | _⟩⟩⟩
    all_goals (try simp at hin3)
    rcases scrBufs with _ | ⟨⟨outP, outB⟩, _ | _⟩
    all_goals (try simp at hscr1)
    have hcvEq : cvB = ins[0]'(by omega) := hinEq 0 (by omega)
    have hblkEq : blkB = ins[1]'(by omega) := hinEq 1 (by omega)
    have hmtEq : mtB = ins[2]'(by omega) := hinEq 2 (by omega)
    have houtEq : outB = List.replicate 64 0 := by
      simpa [blake3Abi, NativeAbi.ofArgs] using hscrEq 0 (by simp [blake3Abi, NativeAbi.ofArgs])
    rcases ins with ⟨insList⟩
    rcases insList with _ | ⟨i0, _ | ⟨i1, _ | ⟨i2, _ | _⟩⟩⟩ <;> simp at hsz3
    simp only [List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some] at hl0 hl1 hl2
    simp only [List.getElem_toArray, List.getElem_cons_zero, List.getElem_cons_succ]
      at hcvEq hblkEq hmtEq
    subst cvB; subst blkB; subst mtB; subst outB
    have hOutArr : Eq ((List.replicate 64 0).At outP) =
        array (t := i32) outP (List.replicate 16 0#32) := by
      rw [← wordsToLEBytes_rep16_zero,
        ← array_i32_eq_wordsToLEBytes_At outP (List.replicate 16 0#32) (by decide)]
    have hCvArr : Eq (i0.At cvP) = array (t := i32) cvP (bytesToCV i0).toList := by
      rw [array_i32_eq_wordsToLEBytes_At cvP _ (by simp [CV.toList]),
        bytesToCV_toList i0, wordsToLEBytes_leBytesToWords 8 i0 hl0]
    have hBlkArr : Eq (i1.At blkP) = array (t := i32) blkP (bytesToBlock i1).toList := by
      rw [array_i32_eq_wordsToLEBytes_At blkP _ (by simp [Block.toList]),
        bytesToBlock_toList i1, wordsToLEBytes_leBytesToWords 16 i1 hl1]
    have hMtArr : Eq (i2.At mtP) = array (t := i32) mtP (bytesToMeta i2).toList := by
      rw [array_i32_eq_wordsToLEBytes_At mtP _ (by simp [Meta.toList]),
        bytesToMeta_toList i2, wordsToLEBytes_leBytesToWords 4 i2 hl2]
    dsimp only [arenaMem] at hm
    rw [hCvArr, hBlkArr, hMtArr, hOutArr] at hm
    have hmTyped :
        (array (t := i32) outP (List.replicate 16 0#32) ⋆
          array (t := i32) cvP (bytesToCV i0).toList ⋆
          array (t := i32) blkP (bytesToBlock i1).toList ⋆
          array (t := i32) mtP (bytesToMeta i2).toList ⋆ emp) m := sep_ac hm
    dsimp only [blake3Unit, blake3Abi, NativeAbi.ofArgs, List.toList_toArray,
      nativeArgs, evalNativeArg, List.getD, List.getElem?_cons_zero, List.getElem?_cons_succ,
      Option.getD_some]
    refine blake3Compress_correct blake3Env (outP, cvP, blkP, mtP, ()) m _ _
      ⟨bytesToCV i0, bytesToBlock i1, bytesToMeta i2, List.replicate 16 0#32, emp,
        by simp, hmTyped, fun (m' : Mem 64) hm' => ?_⟩
    have hOutRes : array (t := i32) outP
        (compress (bytesToCV i0) (bytesToBlock i1) (bytesToMeta i2)).toList =
        Eq ((compressBytes i0 i1 i2).At outP) := by
      rw [array_i32_eq_wordsToLEBytes_At outP _ (by simp [State.toList])]
      rfl
    rw [hOutRes] at hm'
    have hlen64 := compressBytes_length i0 i1 i2
    have hmSep : (Eq ((compressBytes i0 i1 i2).At outP) ⋆
        (array (t := i32) cvP (bytesToCV i0).toList ⋆
          array (t := i32) blkP (bytesToBlock i1).toList ⋆
          array (t := i32) mtP (bytesToMeta i2).toList ⋆ emp)) m' := sep_ac hm'
    have hld0 := loadBytes_sep_At (a := outP) (bs := compressBytes i0 i1 i2)
      (by rw [hlen64]; decide) hmSep
    have hld : Mem.loadBytes m' outP 64 = some (compressBytes i0 i1 i2) := by
      rwa [hlen64] at hld0
    refine ⟨#[compressBytes i0 i1 i2], ?_, rfl, rfl, ?_⟩
    · exact ArenaReadsOuts.singleton (by simpa [List.getD] using hld)
    · simp [List.getD]

/-- Arch-free verified `NativeProc` for `blake3_compress`. -/
@[expose] public def blake3Proc : NativeProc where
  unit := blake3Unit
  fn   := "blake3_compress"
  abi  := blake3Abi
  dom  := blake3Dom
  post := blake3Post
  spec := blake3_callSpec

/-! ## 4. Parametric Dual-Arch `Realization sem blake3Unit` Lifting Theorems -/

/-- Lift any closed `Realization sem blake3Unit` (`x86-64` or `AArch64` `byteSem`) to
`CodeImage.Spec sem blake3Dom "blake3_compress" blake3Abi blake3Post`. -/
public theorem blake3_realization_spec {sem : NativeSem} (R : Realization sem blake3Unit)
    (hmem : "blake3_compress" ∈ R.exports) :
    R.image.Spec sem blake3Dom "blake3_compress" blake3Abi blake3Post :=
  R.lift hmem blake3_callSpec

/-- Non-vacuity / consistency on any `(32B, 64B, 16B)` input for any
`Realization sem blake3Unit`. -/
public theorem blake3_realization_consistent {sem : NativeSem} (R : Realization sem blake3Unit)
    (hmem : "blake3_compress" ∈ R.exports)
    {cvB blkB mtB : List UInt8}
    (hcv : cvB.length = 32) (hblk : blkB.length = 64) (hmt : mtB.length = 16) :
    ¬ QbeCallSpec blake3Unit "blake3_compress" blake3Abi blake3Dom (fun _ _ => False) :=
  R.consistent (P := blake3Proc) (ins := #[cvB, blkB, mtB]) hmem
    (blake3Dom_of_sizes hcv hblk hmt)

/-- Totality & exact byte output under `sem` for any `Realization sem blake3Unit` (`x86-64` or
`AArch64` `byteSem`). -/
public theorem blake3_realization_exists_returns {sem : NativeSem} (R : Realization sem blake3Unit)
    (hmem : "blake3_compress" ∈ R.exports)
    {cvB blkB mtB : List UInt8}
    (hcv : cvB.length = 32) (hblk : blkB.length = 64) (hmt : mtB.length = 16) :
    ∃ obs, R.image.Returns sem "blake3_compress" blake3Abi #[cvB, blkB, mtB] obs ∧
      blake3Proc.Returns #[cvB, blkB, mtB] obs ∧
      obs.rc = 0#64 ∧ obs.outs.size = 1 ∧
      obs.outs[0]! = compressBytes cvB blkB mtB := by
  obtain ⟨obs, hret, hproc, hpost⟩ :=
    R.exists_returns (P := blake3Proc) (ins := #[cvB, blkB, mtB]) hmem
      (blake3Dom_of_sizes hcv hblk hmt)
  refine ⟨obs, hret, hproc, hpost.1, hpost.2.1, ?_⟩
  simpa [List.getD] using hpost.2.2

/-- Single-block (`≤ 64`-byte) input helper for `blake3_compress`. -/
@[expose] public def singleBlockInputs (msg : List UInt8) : NativeInputs :=
  let flags := CHUNK_START ||| CHUNK_END ||| ROOT
  let mt := Meta.ofU64 0#64 (BitVec.ofNat 32 msg.length) flags
  #[wordsToLEBytes ivCV.toList, padBlock msg, wordsToLEBytes mt.toList]

public theorem singleBlockInputs_dom {msg : List UInt8} (hlen : msg.length ≤ 64) :
    blake3Dom (singleBlockInputs msg) = true := by
  refine blake3Dom_of_sizes ?_ ?_ ?_
  · decide +kernel
  · simp [padBlock]; omega
  · simp [wordsToLEBytes_length, Meta.toList]

private theorem leBytesToWord_wordToLEBytes (w : Word) :
    leBytesToWord (wordToLEBytes w) = w := by
  have hw : w.toNat < 2 ^ 32 := w.isLt
  dsimp only [wordToLEBytes, leBytesToWord, List.getD, List.getElem?_cons_zero,
    List.getElem?_cons_succ, Option.getD_some]
  simp only [UInt8.toNat_ofNat', show 2 ^ 8 = 256 by rfl, Nat.mod_mod]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat]
  omega

private theorem bytesToCV_ivCV : bytesToCV (wordsToLEBytes ivCV.toList) = ivCV := by
  decide +kernel

private theorem bytesToMeta_wordsToLEBytes (mt : Meta) :
    bytesToMeta (wordsToLEBytes mt.toList) = mt := by
  rcases mt with ⟨cLo, cHi, bLen, flg⟩
  change Meta.mk
    (leBytesToWord (wordToLEBytes cLo))
    (leBytesToWord (wordToLEBytes cHi))
    (leBytesToWord (wordToLEBytes bLen))
    (leBytesToWord (wordToLEBytes flg)) = _
  simp [leBytesToWord_wordToLEBytes]

private theorem compressBytes_singleBlock_eq (msg : List UInt8) :
    compressBytes (wordsToLEBytes ivCV.toList) (padBlock msg)
      (wordsToLEBytes
        (Meta.ofU64 0#64 (BitVec.ofNat 32 msg.length)
          (CHUNK_START ||| CHUNK_END ||| ROOT)).toList) =
      hashSingleBlock64 msg := by
  unfold compressBytes hashSingleBlock64
  rw [bytesToCV_ivCV, bytesToMeta_wordsToLEBytes]

/-- Official BLAKE3 empty-input test vector certified on ANY `Realization sem blake3Unit`. -/
public theorem blake3_realization_empty_vector {sem : NativeSem} (R : Realization sem blake3Unit)
    (hmem : "blake3_compress" ∈ R.exports) :
    ∃ obs, R.image.Returns sem "blake3_compress" blake3Abi (singleBlockInputs []) obs ∧
      obs.rc = 0#64 ∧ obs.outs[0]! = blake3_empty_expected64 := by
  obtain ⟨obs, hret, _, hrc, _, hout⟩ :=
    blake3_realization_exists_returns R hmem
      (cvB := wordsToLEBytes ivCV.toList)
      (blkB := padBlock [])
      (mtB := wordsToLEBytes (Meta.ofU64 0#64 0#32 (CHUNK_START ||| CHUNK_END ||| ROOT)).toList)
      (by decide) (by decide) (by decide)
  refine ⟨obs, hret, hrc, ?_⟩
  exact hout.trans ((compressBytes_singleBlock_eq []).trans blake3_empty_vector_ok)

/-- Official BLAKE3 `"abc"` test vector certified on ANY `Realization sem blake3Unit`. -/
public theorem blake3_realization_abc_vector {sem : NativeSem} (R : Realization sem blake3Unit)
    (hmem : "blake3_compress" ∈ R.exports) :
    ∃ obs, R.image.Returns sem "blake3_compress" blake3Abi (singleBlockInputs abcBytes) obs ∧
      obs.rc = 0#64 ∧ obs.outs[0]! = blake3_abc_expected64 := by
  obtain ⟨obs, hret, _, hrc, _, hout⟩ :=
    blake3_realization_exists_returns R hmem
      (cvB := wordsToLEBytes ivCV.toList)
      (blkB := padBlock abcBytes)
      (mtB := wordsToLEBytes (Meta.ofU64 0#64 3#32 (CHUNK_START ||| CHUNK_END ||| ROOT)).toList)
      (by decide) (by decide) (by decide)
  refine ⟨obs, hret, hrc, ?_⟩
  exact hout.trans ((compressBytes_singleBlock_eq abcBytes).trans blake3_abc_vector_ok)

/-- Official BLAKE3 64-byte `[0..63]` test vector certified on ANY `Realization sem blake3Unit`. -/
public theorem blake3_realization_len64_vector {sem : NativeSem} (R : Realization sem blake3Unit)
    (hmem : "blake3_compress" ∈ R.exports) :
    ∃ obs, R.image.Returns sem "blake3_compress" blake3Abi (singleBlockInputs blockSeq64) obs ∧
      obs.rc = 0#64 ∧ obs.outs[0]! = blake3_len64_expected64 := by
  obtain ⟨obs, hret, _, hrc, _, hout⟩ :=
    blake3_realization_exists_returns R hmem
      (cvB := wordsToLEBytes ivCV.toList)
      (blkB := padBlock blockSeq64)
      (mtB := wordsToLEBytes (Meta.ofU64 0#64 64#32 (CHUNK_START ||| CHUNK_END ||| ROOT)).toList)
      (by decide) (by simp [padBlock, blockSeq64]) (by decide)
  refine ⟨obs, hret, hrc, ?_⟩
  exact hout.trans ((compressBytes_singleBlock_eq blockSeq64).trans blake3_len64_vector_ok)

/-- Official BLAKE3 65-byte `[0..64]` 2-block chained test vector (`CHUNK_START` ->
`CHUNK_END | ROOT`) certified on ANY `Realization sem blake3Unit`. -/
public theorem blake3_realization_len65_chained {sem : NativeSem} (R : Realization sem blake3Unit)
    (hmem : "blake3_compress" ∈ R.exports) :
    let cv0 := wordsToLEBytes ivCV.toList
    let mt0 := wordsToLEBytes (Meta.ofU64 0#64 64#32 CHUNK_START).toList
    let mt1 := wordsToLEBytes (Meta.ofU64 0#64 1#32 (CHUNK_END ||| ROOT)).toList
    ∃ obs0 obs1,
      R.image.Returns sem "blake3_compress" blake3Abi #[cv0, blockSeq64, mt0] obs0 ∧
      R.image.Returns sem "blake3_compress" blake3Abi
        #[(obs0.outs[0]!).take 32, padBlock [64], mt1] obs1 ∧
      obs0.rc = 0#64 ∧ obs1.rc = 0#64 ∧
      (obs1.outs[0]!).take 32 = blake3_len65_expected32 := by
  let cv0 := wordsToLEBytes ivCV.toList
  let mt0 := wordsToLEBytes (Meta.ofU64 0#64 64#32 CHUNK_START).toList
  let mt1 := wordsToLEBytes (Meta.ofU64 0#64 1#32 (CHUNK_END ||| ROOT)).toList
  obtain ⟨obs0, hret0, _, hrc0, _, hout0⟩ :=
    blake3_realization_exists_returns R hmem
      (cvB := cv0) (blkB := blockSeq64) (mtB := mt0)
      (by decide) (by simp [blockSeq64]) (by decide)
  have hcv1Len : ((obs0.outs[0]!).take 32).length = 32 := by
    rw [hout0, List.length_take_of_le (by rw [compressBytes_length]; decide)]
  obtain ⟨obs1, hret1, _, hrc1, _, hout1⟩ :=
    blake3_realization_exists_returns R hmem
      (cvB := (obs0.outs[0]!).take 32) (blkB := padBlock [64]) (mtB := mt1)
      hcv1Len (by decide) (by decide)
  refine ⟨obs0, obs1, hret0, hret1, hrc0, hrc1, ?_⟩
  rw [hout1, hout0]
  exact blake3_len65_chained_vector_ok

/-! ## 5. Verified Fuel-Free `FastInterp` (`Verified6` + `SlotAlloc` + `Fuse` + `Pack64`) -/

/-- Base-0 `FastInterp` precondition: `blkB` is `64` bytes, `ctxB = cvB ++ mtB` is `48` bytes, and
`outLen = 64` bytes. -/
@[expose] public def Blake3FiPre (blkB ctxB : List UInt8) (outLen : Nat) : Prop :=
  blkB.length = 64 ∧ ctxB.length = 48 ∧ outLen = 64

/-- Base-0 `FastInterp` postcondition: returns `rc = 1#64` and writes the exact 64-byte XOF output
`compressBytes (ctxB.take 32) blkB (ctxB.drop 32)` at `po 64 48 = 112#64`. -/
@[expose] public def Blake3FiPost (blkB ctxB : List UInt8) (outLen : Nat)
    (rc : BitVec 64) (m' : Mem 64) : Prop :=
  rc = 1#64 ∧
  m'.loadBytes (po blkB.length ctxB.length) outLen =
    some (compressBytes (ctxB.take 32) blkB (ctxB.drop 32))

/-- `Spec6At` contract for `blake3_compress_fi` at canonical base-0 addresses. -/
public theorem blake3_spec6At :
    Spec6At blake3FiEnv blake3FiModule blake3CompressFiFn Blake3FiPre Blake3FiPost := by
  refine ⟨⟨rfl, rfl⟩, fun blkB ctxB n ⟨hblk, hctx, hout⟩ hfit => ?_⟩
  subst hout
  let pBlk := p1
  let pCtx := p2 blkB.length
  let pOut := po blkB.length ctxB.length
  have hm : (bytes pBlk blkB ⋆ bytes pCtx ctxB ⋆ region pOut 64)
      ((blkB ++ ctxB ++ List.replicate 64 0).At 0#64) := by
    simpa [pBlk, pCtx, pOut, p1] using layout_sep blkB ctxB 64 (by omega)
  let cvB := ctxB.take 32
  let mtB := ctxB.drop 32
  have hcvLen : cvB.length = 32 := List.length_take_of_le (by omega)
  have hmtLen : mtB.length = 16 := by simp [mtB, hctx]
  have hctxCat : ctxB = cvB ++ mtB := (List.take_append_drop 32 ctxB).symm
  have hCtxSplit : bytes pCtx ctxB = (Eq (cvB.At pCtx) ⋆ Eq (mtB.At (pCtx + 32#64))) := by
    change Eq (ctxB.At pCtx) = _
    rw [hctxCat, Mem.At_append_sep cvB mtB pCtx (by rw [hcvLen, hmtLen]; omega), hcvLen]
  have hreg : (region pOut 64 ⋆ (bytes pBlk blkB ⋆ bytes pCtx ctxB))
      ((blkB ++ ctxB ++ List.replicate 64 0).At 0#64) := sep_ac hm
  obtain ⟨outB, houtLen, hmOut⟩ := region_sep_elim hreg
  have hOutArr : Eq (outB.At pOut) = array (t := i32) pOut (leBytesToWords 16 outB) := by
    rw [array_i32_eq_wordsToLEBytes_At pOut _ (by rw [leBytesToWords_length]; decide),
      wordsToLEBytes_leBytesToWords 16 outB houtLen]
  have hCvArr : Eq (cvB.At pCtx) = array (t := i32) pCtx (bytesToCV cvB).toList := by
    rw [array_i32_eq_wordsToLEBytes_At pCtx _ (by simp [CV.toList]),
      bytesToCV_toList cvB, wordsToLEBytes_leBytesToWords 8 cvB hcvLen]
  have hBlkArr : bytes pBlk blkB = array (t := i32) pBlk (bytesToBlock blkB).toList := by
    change Eq (blkB.At pBlk) = _
    rw [array_i32_eq_wordsToLEBytes_At pBlk _ (by simp [Block.toList]),
      bytesToBlock_toList blkB, wordsToLEBytes_leBytesToWords 16 blkB hblk]
  have hMtArr : Eq (mtB.At (pCtx + 32#64)) =
      array (t := i32) (pCtx + 32#64) (bytesToMeta mtB).toList := by
    rw [array_i32_eq_wordsToLEBytes_At (pCtx + 32#64) _ (by simp [Meta.toList]),
      bytesToMeta_toList mtB, wordsToLEBytes_leBytesToWords 4 mtB hmtLen]
  rw [hCtxSplit, hOutArr, hBlkArr, hCvArr, hMtArr] at hmOut
  have hmTyped :
      (array (t := i32) pOut (leBytesToWords 16 outB) ⋆
        array (t := i32) pCtx (bytesToCV cvB).toList ⋆
        array (t := i32) pBlk (bytesToBlock blkB).toList ⋆
        array (t := i32) (pCtx + 32#64) (bytesToMeta mtB).toList ⋆ emp)
      ((blkB ++ ctxB ++ List.replicate 64 0).At 0#64) := sep_ac hmOut
  exact blake3Fi_moduleOk.ofModule.wp_mem blake3CompressFiFn_mem
    ⟨List.mem_append_left _ (List.mem_map_of_mem blake3CompressFiFn_mem),
      bytesToCV cvB, bytesToBlock blkB, bytesToMeta mtB, leBytesToWords 16 outB, emp,
      leBytesToWords_length 16 outB, hmTyped, fun (m' : Mem 64) hm' => by
        have hOutRes : array (t := i32) pOut
            (compress (bytesToCV cvB) (bytesToBlock blkB) (bytesToMeta mtB)).toList =
            Eq ((compressBytes cvB blkB mtB).At pOut) := by
          rw [array_i32_eq_wordsToLEBytes_At pOut _ (by simp [State.toList])]
          rfl
        rw [hOutRes] at hm'
        have hlen64 := compressBytes_length cvB blkB mtB
        have hmSep : (Eq ((compressBytes cvB blkB mtB).At pOut) ⋆
            (array (t := i32) pCtx (bytesToCV cvB).toList ⋆
              array (t := i32) pBlk (bytesToBlock blkB).toList ⋆
              array (t := i32) (pCtx + 32#64) (bytesToMeta mtB).toList ⋆ emp)) m' := sep_ac hm'
        have hld0 := loadBytes_sep_At (a := pOut) (bs := compressBytes cvB blkB mtB)
          (by rw [hlen64]; decide) hmSep
        have hld : Mem.loadBytes m' pOut 64 = some (compressBytes cvB blkB mtB) := by
          rwa [hlen64] at hld0
        exact ⟨rfl, hld⟩⟩

/-- Raw fuel-free `Verified6` bundle for `blake3FiModule`. -/
@[expose] public def blake3Verified6Raw {P : Prog}
    (hc : FastInterp.compile blake3FiModule = .ok P) : Verified6 :=
  Verified6.ofSpec blake3Fi_moduleOk blake3FiModule_externs blake3CompressFiFn_mem blake3_spec6At hc

/-- Slot-allocated and superinstruction-fused `Verified6` bundle for `blake3FiModule`
(`<= std3`). -/
@[expose] public def blake3Verified6 {P : Prog}
    (hc : FastInterp.compile blake3FiModule = .ok P) : Verified6 :=
  (blake3Verified6Raw hc).slotAlloc.fuse

/-- Exact bit-for-bit functional parity of `runFastInterp` and `runFastInterpPacked` (`Pack64` +
`SlotAlloc` + `Fuse`) with `Spec.compressBytes` (`<= std3`). -/
public theorem blake3_fastinterp_eq_spec {P : Prog}
    (hc : FastInterp.compile blake3FiModule = .ok P)
    (blkBA ctxBA : ByteArray)
    (hPre : Blake3FiPre blkBA.data.toList ctxBA.data.toList 64)
    (hFit : blkBA.size + ctxBA.size + 64 < USize.size) :
    let V := blake3Verified6 hc
    let exp := compressBytes (ctxBA.data.toList.take 32) blkBA.data.toList
      (ctxBA.data.toList.drop 32)
    runFastInterp V blkBA ctxBA 64 hPre hFit = (1, ⟨exp.toArray⟩) ∧
    runFastInterpPacked V V.pack64 blkBA ctxBA 64 hPre hFit = (1, ⟨exp.toArray⟩) := by
  let V := blake3Verified6 hc
  have hl1 : blkBA.data.toList.length = blkBA.size := Array.length_toList
  have hl2 : ctxBA.data.toList.length = ctxBA.size := Array.length_toList
  have h1 : runFastInterp V blkBA ctxBA 64 hPre hFit =
      (1, ⟨(compressBytes (ctxBA.data.toList.take 32) blkBA.data.toList
        (ctxBA.data.toList.drop 32)).toArray⟩) := by
    have he := runFastInterp_eq_expected V blkBA ctxBA 64 hPre hFit
      (expected := fun b c _ => (1#64, compressBytes (c.take 32) b (c.drop 32)))
      (fun r m' hm' => by
        change Blake3FiPost blkBA.data.toList ctxBA.data.toList 64 r m' at hm'
        rcases hm' with ⟨rfl, hld⟩
        rw [hl1, hl2] at hld
        exact ⟨_, hld, rfl⟩)
    simpa using he
  have h2 : runFastInterpPacked V V.pack64 blkBA ctxBA 64 hPre hFit =
      (1, ⟨(compressBytes (ctxBA.data.toList.take 32) blkBA.data.toList
        (ctxBA.data.toList.drop 32)).toArray⟩) := by
    change runFastInterpPackedWith V V.pack64 blkBA ctxBA 64 hPre hFit
        (fun rc mem' => (rc, extractOut blkBA.size ctxBA.size 64 mem')) = _
    rw [runFastInterpPackedWith_eq V V.pack64 blkBA ctxBA 64 hPre hFit]
    exact h1
  exact ⟨h1, h2⟩

/-! ## 6. Strict `<= std3` Axiom Audits (`Spec`, `Program`, `Proofs`, `Cert`) -/

#assert_std3 blake3_empty_vector_ok
#assert_std3 blake3_len1_vector_ok
#assert_std3 blake3_abc_vector_ok
#assert_std3 blake3_len64_vector_ok
#assert_std3 blake3_len65_chained_vector_ok
#assert_std3 blake3Compress_correct
#assert_std3 blake3CompressFi_correct
#assert_std3 blake3Compress_wf
#assert_std3 blake3_moduleOk
#assert_std3 blake3Fi_moduleOk
#assert_std3 blake3Compress_isDoitSafe
#assert_std3 blake3Compress_isCT
#assert_std3 blake3Compress_noninterference
#assert_std3 blake3Compress_functional_and_ct
#assert_std3 blake3Unit
#assert_std3 blake3InterpReal
#assert_std3 blake3_callSpec
#assert_std3 blake3Proc
#assert_std3 blake3_realization_spec
#assert_std3 blake3_realization_consistent
#assert_std3 blake3_realization_exists_returns
#assert_std3 blake3_realization_empty_vector
#assert_std3 blake3_realization_abc_vector
#assert_std3 blake3_realization_len64_vector
#assert_std3 blake3_realization_len65_chained
#assert_std3 blake3_spec6At

end LeanQbe.T.Examples.Crypto.Blake3
