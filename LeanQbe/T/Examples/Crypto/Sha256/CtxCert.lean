/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Sha256.CtxProofs
public import LeanQbe.T.Native.Portable
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules

/-!
# Arch-Free `QbeUnit`, `NativeProc`, & `#assert_std3` Bundle for 112-Byte `SHA256_CTX` (`CtxCert`)

Packages `sha256CtxUnit : QbeUnit` (`0` ISA imports, `<= std3`) with:
- `sha256CtxExports`: `["SHA256_Init", "SHA256_Update", "SHA256_Final", "SHA256_bssl"]`.
- `sha256BsslAbi`, `sha256BsslDom`, `sha256BsslPost`, `sha256Bssl_callSpec`, `sha256BsslProc`.
- Parametric `Realization sem sha256CtxUnit` lift & totality theorems.
- `#assert_std3` audits across `Ctx`, `CtxProofs`, and `CtxCert`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.Sha256

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.SemExt LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto.HmacHkdf

/-! ## 1. Portable `QbeUnit` & Exports -/

@[expose] public def sha256CtxUnit : QbeUnit :=
  ⟨sha256CtxMod, sha256CtxEnv, sha256CtxMod_ok⟩

@[expose] public def sha256CtxExports : List Sym :=
  ["SHA256_Init", "SHA256_Update", "SHA256_Final", "SHA256_bssl"]

private theorem ctx_maxArena_lt_maxSha : maxNativeArenaBytes < maxSha256Bytes := by decide
private theorem ctx_maxArena_lt_pow64 : maxNativeArenaBytes < 2 ^ 64 := by decide

private theorem ctx_sep_rep_to_reg {a : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (h : (Eq ((List.replicate n 0).At a) ⋆ R) m) : (region a n ⋆ R) m :=
  sep_bytes_to_region (a := a) (bs := List.replicate n 0) List.length_replicate h

private theorem ctx_bv_len_of_le_arena {bs : List UInt8} (h : bs.length ≤ maxNativeArenaBytes) :
    (BitVec.ofNat 64 bs.length).toNat = bs.length ∧
    (BitVec.ofNat 64 bs.length).toNat < maxSha256Bytes := by
  have hbv : (BitVec.ofNat 64 bs.length).toNat = bs.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h ctx_maxArena_lt_pow64)]
  exact ⟨hbv, by rw [hbv]; exact Nat.lt_of_le_of_lt h ctx_maxArena_lt_maxSha⟩

/-! ## 2. `SHA256_bssl` ABI, Domain, Postcondition, `QbeCallSpec`, & `NativeProc` -/

/-- BoringSSL-order C ABI for `SHA256_bssl(data, len, out, work) -> 1 | 0`:
- `in[0]` (`data`, `len`): arbitrary input message bytes
- `scratch[0]` (`out`): 32-byte big-endian digest read back as `outs[0]`
- `scratch[1]` (`work`): 432-byte workspace (`256B K256 + 64B W + 112B SHA256_CTX`), cleansed. -/
@[expose] public def sha256BsslAbi : NativeAbi :=
  NativeAbi.ofArgs #[.ptr 0, .len 0, .scratchPtr 0, .scratchPtr 1]
    #[32, sha256BsslWorkBytes] #[(0, 32)]

@[expose] public def sha256BsslDom : NativeDom :=
  nativeArenaDom sha256BsslAbi maxNativeArenaBytes

@[expose] public def sha256BsslPost : NativePost := fun ins obs =>
  obs.rc = 1#64 ∧ obs.outs.size = 1 ∧ obs.outs[0]!.length = 32 ∧
  obs.outs[0]! = sha256Digest ins[0]!

public theorem sha256Bssl_callSpec :
    QbeCallSpec sha256CtxUnit "SHA256_bssl" sha256BsslAbi sha256BsslDom sha256BsslPost := by
  refine ⟨sha256BsslBody, by simp [sha256CtxUnit, sha256CtxMod, sha256CtxFns, sha256BsslFn,
    nativeSig, sha256BsslAbi, NativeAbi.ofArgs], rfl, fun _ h => h, ?_⟩
  intro ins hdom inBufs scrBufs hin hscr _ _ m hm
  have hdom' : sha256BsslAbi.guardDom (fun ins => decide ((ins.toList.map List.length).sum +
      sha256BsslAbi.scratch.toList.sum ≤ maxNativeArenaBytes)) ins = true := hdom
  have hsum : (ins.toList.map List.length).sum + (32 + sha256BsslWorkBytes) ≤
      maxNativeArenaBytes := by
    simpa [sha256BsslAbi, NativeAbi.ofArgs] using
      of_decide_eq_true (NativeAbi.extra_of_guardDom hdom')
  have hwfAbi := NativeAbi.wellFormed_of_guardDom hdom'
  have hins1 : 1 ≤ ins.size := by
    simp [NativeAbi.wellFormed, sha256BsslAbi, NativeAbi.ofArgs] at hwfAbi; omega
  have htl1 : 1 ≤ ins.toList.length := by rw [Array.length_toList]; omega
  rcases hin with ⟨hinLen, hinEq⟩; rcases hscr with ⟨hscrLen, hscrEq⟩
  have hscr2 : scrBufs.length = 2 := by simpa [sha256BsslAbi, NativeAbi.ofArgs] using hscrLen
  rcases inBufs with _ | ⟨⟨p0, b0⟩, inRest⟩
  · simp at hinLen; omega
  · rcases scrBufs with _ | ⟨⟨pOut, bOut⟩, _ | ⟨⟨pWk, bWk⟩, _ | _⟩⟩
    · simp at hscr2
    · simp at hscr2
    · have hb0 : b0 = ins[0]'(by omega) := hinEq 0 (by omega)
      have hi0 : ins[0]! = b0 := by rw [hb0, getElem!_pos ins 0 (by omega)]
      have hOut : bOut = List.replicate 32 0 := by
        simpa [sha256BsslAbi, NativeAbi.ofArgs] using hscrEq 0 (by decide)
      have hWk : bWk = List.replicate sha256BsslWorkBytes 0 := by
        simpa [sha256BsslAbi, NativeAbi.ofArgs] using hscrEq 1 (by decide)
      have h1 := list_sum1_le (xs := ins.toList) htl1
      have ⟨hbv0, hok0⟩ := ctx_bv_len_of_le_arena (bs := b0)
        (by rw [hb0]; change (ins.toList[0]'htl1).length ≤ _; omega)
      have hm0 : (Eq ((List.replicate 32 0).At pOut) ⋆
          (Eq ((List.replicate sha256BsslWorkBytes 0).At pWk) ⋆
          (Eq (b0.At p0) ⋆ arenaMem inRest))) m := by
        dsimp only [arenaMem] at hm; rw [sep_emp, hOut, hWk] at hm; fperm hm
      have hr2 := ctx_sep_rep_to_reg (by fperm (ctx_sep_rep_to_reg hm0) :
        (Eq ((List.replicate sha256BsslWorkBytes 0).At pWk) ⋆
        (region pOut 32 ⋆ Eq (b0.At p0) ⋆ arenaMem inRest)) m)
      refine sha256Bssl_wp sha256CtxUnit.env (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) _ m _ _ ?_
      dsimp only [sha256BsslAbi, NativeAbi.ofArgs, nativeArgs, evalNativeArg, List.getD,
        List.getElem?_cons_zero, List.getElem?_cons_succ, Option.getD_some, sha256BsslSpec]
      rw [ite_eq_left hok0]
      refine ⟨b0, arenaMem inRest, hbv0, by fperm hr2, fun m' hmOut => ?_⟩
      have hlenD : (sha256Digest b0).length = 32 := sha256Digest_length b0
      have hmLoad : (Eq ((sha256Digest b0).At pOut) ⋆
          (Eq (b0.At p0) ⋆ Eq ((List.replicate sha256BsslWorkBytes 0).At pWk) ⋆
            arenaMem inRest)) m' := by fperm hmOut
      have hro : ArenaReadsOuts m' [(pOut, bOut), (pWk, bWk)] #[(0, 32)] #[sha256Digest b0] :=
        ArenaReadsOuts.singleton (by
          simpa [List.getD, hlenD] using loadBytes_sep_At (by rw [hlenD]; decide) hmLoad)
      exact ⟨#[sha256Digest b0], hro, rfl, rfl, hlenD, by rw [hi0]; rfl⟩
    · simp at hscr2

@[expose] public def sha256BsslProc : NativeProc where
  unit := sha256CtxUnit
  fn := "SHA256_bssl"
  abi := sha256BsslAbi
  dom := sha256BsslDom
  post := sha256BsslPost
  spec := sha256Bssl_callSpec

/-! ## 3. Parametric Realization Lift & `#assert_std3` Audits -/

public theorem sha256BsslReal_spec {sem : NativeSem} (R : Realization sem sha256CtxUnit)
    (hfn : "SHA256_bssl" ∈ R.exports) :
    R.image.Spec sem sha256BsslDom "SHA256_bssl" sha256BsslAbi sha256BsslPost :=
  R.lift hfn sha256Bssl_callSpec

public theorem sha256BsslReal_exists_returns {sem : NativeSem} (R : Realization sem sha256CtxUnit)
    (hfn : "SHA256_bssl" ∈ R.exports) {msg : List UInt8}
    (hdom : sha256BsslDom #[msg] = true) :
    ∃ obs,
      R.image.Returns sem "SHA256_bssl" sha256BsslAbi #[msg] obs ∧
      sha256BsslProc.Returns #[msg] obs ∧
      obs.rc = 1#64 ∧ obs.outs[0]! = sha256Digest msg := by
  obtain ⟨obs, hret, hproc, hpost⟩ :=
    R.exists_returns (P := sha256BsslProc) (ins := #[msg]) hfn hdom
  exact ⟨obs, hret, hproc, hpost.1, by simpa using hpost.2.2.2⟩

#assert_std3 sha256Ctx_sizeof_eq
#assert_std3 k256RodataBytes_words
#assert_std3 sha256CtxMod_doitSafe
#assert_std3 sha256CtxMod_ok
#assert_std3 sha256CtxMod_ct_ok
#assert_std3 sha256Bssl_wp_and_ct
#assert_std3 sha256CtxUnit
#assert_std3 sha256Bssl_callSpec
#assert_std3 sha256BsslReal_exists_returns

end LeanQbe.T.Examples.Crypto.Sha256
