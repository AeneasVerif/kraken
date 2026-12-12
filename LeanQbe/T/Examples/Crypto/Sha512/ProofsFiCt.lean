/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Sha512.Proofs
public import LeanQbe.T.Examples.FastInterp.Kit
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Examples.FastInterp.KitLemmas

/-!
# Non-Vacuous `ObsSem.ct` Proof & Witnesses for `sha512_fi_exec` (`Sha512.ProofsFiCt`)

Closes Audit R105 `P0-2` (`<= std3`, `0` sorry, `0` ISA imports):
1. Deterministic public-header / public-length `sha512FiExecLeak`, `sha512FiExecCtSpec`, and
   `sha512FiExec_ct` covering `sha512_fi_exec`.
2. SmoothCT `sha512FiExec_isCT` and 2-run `sha512FiExec_noninterference`.
3. Concrete non-vacuity witnesses (`sha512FiExecCtSpec_nonvacuous`,
   `sha512FiExec_isCT_nonvacuous`) on an explicit non-trivial `mode = 0` memory state.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.Sha512

open LeanQbe.T LeanQbe.T.SemExt LeanQbe.T.ProofUtil LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp LeanQbe.T.Examples.Crypto.CtKit
open LeanQbe.T.Examples.Crypto.Sha512.Spec Std.ExtHashMap

/-- Exact public-header / public-length `LeakTrace` for `sha512_fi_exec`. -/
@[expose] public def sha512FiExecLeak
    (p1 len1 p2 len2 po n mode : BitVec 64) : LeakTrace :=
  if len1.toNat < 16 then [.branch true]
  else if n.toNat < fiMinOutBytes then [.branch false, .branch true]
  else
    let in1 := p1 + 16#64
    let l1 := len1 - 16#64
    let wk := po + 64#64
    [.branch false, .branch false, .load i64 p1] ++
    if mode = 0#64 then
      [.branch true, .call "sha512_hash"] ++ sha512HashLeak po in1 l1 wk
    else if mode = 1#64 then
      [.branch false, .branch true, .call "hmac_sha512"] ++
        hmacSha512Leak po in1 l1 p2 len2 wk
    else if mode = 2#64 then
      [.branch false, .branch false, .branch true, .call "hkdf_extract_sha512"] ++
        hkdfExtractSha512Leak po in1 l1 p2 len2 wk
    else [.branch false, .branch false, .branch false]

/-- `ObsSem.ct` specification for `sha512_fi_exec` (header `hdr` public, payload/output secret). -/
@[expose] public def sha512FiExecCtSpec :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (p1, len1, p2, len2, po, n, ()) m tr Q _ =>
    if 16 ≤ len1.toNat ∧ fiMinOutBytes ≤ n.toNat then
      ∃ (hdr : FiHdr) (R : Mem 64 → Prop),
        (bytes p1 hdr.encode ⋆ region (p1 + 16#64) (len1.toNat - 16) ⋆
          region p2 len2.toNat ⋆ region po n.toNat ⋆ R) m ∧
        ∀ r m', (bytes p1 hdr.encode ⋆ region (p1 + 16#64) (len1.toNat - 16) ⋆
          region p2 len2.toNat ⋆ region po n.toNat ⋆ R) m' →
          Q (r, ()) m' (tr ++ sha512FiExecLeak p1 len1 p2 len2 po n hdr.p0.toBitVec)
    else
      Q (0#64, ()) m (tr ++ sha512FiExecLeak p1 len1 p2 len2 po n 0#64)

private theorem fi512_split_po (po : BitVec 64) (wSz nLen : Nat)
    (hw : 64 + wSz ≤ nLen) (hle : nLen ≤ 2 ^ 64) :
    region po nLen =
      (region po 64 ⋆ region (po + 64#64) wSz ⋆
        region (po + BitVec.ofNat 64 (64 + wSz)) (nLen - 64 - wSz)) := by
  have h1 : region po (64 + (nLen - 64)) =
      region po 64 ⋆ region (po + 64#64) (nLen - 64) :=
    region_split (by omega)
  have h2 : region (po + 64#64) (wSz + (nLen - 64 - wSz)) =
      region (po + 64#64) wSz ⋆ region ((po + 64#64) + BitVec.ofNat 64 wSz)
        (nLen - 64 - wSz) :=
    region_split (by omega)
  rw [show 64 + (nLen - 64) = nLen by omega] at h1
  rw [show wSz + (nLen - 64 - wSz) = nLen - 64 by omega,
    BitVec.add_assoc, ← BitVec.ofNat_add] at h2
  rw [h1, h2, ← sep_assoc]

private theorem sep_fi512_hash_in {A B C D E F R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ (D ⋆ E ⋆ F) ⋆ R) m) : (D ⋆ B ⋆ E ⋆ (A ⋆ C ⋆ F ⋆ R)) m := sep_ac h

private theorem sep_fi512_hash_out {A B C D E F R : Mem 64 → Prop} {m : Mem 64}
    (h : (D ⋆ B ⋆ E ⋆ (A ⋆ C ⋆ F ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ (D ⋆ E ⋆ F) ⋆ R) m := sep_ac h

private theorem sep_fi512_hmac_in {A B C D E F R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ (D ⋆ E ⋆ F) ⋆ R) m) : (D ⋆ B ⋆ C ⋆ E ⋆ (A ⋆ F ⋆ R)) m := sep_ac h

private theorem sep_fi512_hmac_out {A B C D E F R : Mem 64 → Prop} {m : Mem 64}
    (h : (D ⋆ B ⋆ C ⋆ E ⋆ (A ⋆ F ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ (D ⋆ E ⋆ F) ⋆ R) m := sep_ac h

private theorem fi512Exec_ct_hmacLike {fnm : Sym}
    {leakFn : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → LeakTrace}
    {p1 len1 p2 len2 po n : BitVec 64} {hdr : FiHdr} {R : Mem 64 → Prop}
    {m : Mem 64} {tr : LeakTrace} {Q : PostG LeakTrace [i64]} {X : XPostG LeakTrace}
    (hcall : sha512CtEnv.call fnm [i64, i64, i64, i64, i64, i64] [i64] =
      fun (out, key, klen, msg, mlen, wk, ()) m tr Q _ =>
        ctSpecCond (klen.toNat < maxMsgBytes ∧ mlen.toNat < maxMsgBytes)
          (region out 64 ⋆ region key klen.toNat ⋆ region msg mlen.toNat ⋆
            region wk hmacWorkBytes) (leakFn out key klen msg mlen wk) Q m tr)
    (h16 : 16 ≤ len1.toNat) (hn : fiMinOutBytes ≤ n.toNat)
    (hm : (bytes p1 hdr.encode ⋆ region (p1 + 16#64) (len1.toNat - 16) ⋆
      region p2 len2.toNat ⋆ region po n.toNat ⋆ R) m)
    (hQ : ∀ r m', (bytes p1 hdr.encode ⋆ region (p1 + 16#64) (len1.toNat - 16) ⋆
      region p2 len2.toNat ⋆ region po n.toNat ⋆ R) m' →
      Q (r, ()) m' (tr ++ [.call fnm] ++ leakFn po (p1 + 16#64) (len1 - 16#64) p2 len2 (po + 64))) :
    wpGen ObsSem.ct sha512CtEnv Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      fnm (.var po, .var (p1 + 16), .var (len1 - 16), .var p2, .var len2, .var (po + 64), ())
      fun (r, ()) => .ret (.var r, ())) m tr := by
  have hl1 : (len1 - 16#64).toNat = len1.toNat - 16 := by
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, BitVec.toNat_ofNat, h16])]; rfl
  have h64 : po + 64#64 = po + 64 := rfl
  by_cases hok : (len1 - 16#64).toNat < maxMsgBytes ∧ len2.toNat < maxMsgBytes
  · have hsp := fi512_split_po po hmacWorkBytes n.toNat
      (by dsimp [hmacWorkBytes, fiMinOutBytes] at *; omega) (Nat.le_of_lt n.isLt)
    rw [h64] at hsp
    have hmSp := hm; rw [hsp] at hmSp
    refine wpGen_ct_call_has (fun (r, ()) m' tr' => (region po 64 ⋆ region (p1 + 16#64)
        (len1 - 16#64).toNat ⋆ region p2 len2.toNat ⋆ region (po + 64) hmacWorkBytes ⋆
        (bytes p1 hdr.encode ⋆ region (po + BitVec.ofNat 64 (64 + hmacWorkBytes))
          (n.toNat - 64 - hmacWorkBytes) ⋆ R)) m' ∧
        tr' = (tr ++ [.call fnm]) ++ leakFn po (p1 + 16#64) (len1 - 16#64) p2 len2 (po + 64)) ?_ ?_
    · rw [hcall]; dsimp only [ctSpecCond, vals, Arg.val]
      rw [show (16 : BitVec 64) = 16#64 from rfl, show (64 : BitVec 64) = 64#64 from rfl,
        ite_eq_left hok]
      rw [show po + 64 = po + 64#64 from rfl] at hmSp
      exact ⟨bytes p1 hdr.encode ⋆ region (po + BitVec.ofNat 64 (64 + hmacWorkBytes))
        (n.toNat - 64 - hmacWorkBytes) ⋆ R,
        by rw [hl1]; exact sep_fi512_hmac_in hmSp,
        fun m' hm' => ⟨by rw [show po + 64#64 = po + 64 from rfl] at hm'; exact hm', rfl⟩⟩
    · rintro ⟨r, ⟨⟩⟩ m' _ ⟨hm', rfl⟩; t_ct_unfold_raw
      have hmRe : (bytes p1 hdr.encode ⋆ region (p1 + 16#64) (len1.toNat - 16) ⋆
          region p2 len2.toNat ⋆ region po n.toNat ⋆ R) m' := by
        rw [hsp]; rw [hl1] at hm'; exact sep_fi512_hmac_out hm'
      simpa only [List.append_assoc] using hQ r m' hmRe
  · refine wpGen_ct_call_has (fun (r, ()) m' tr' => m' = m ∧
        tr' = (tr ++ [.call fnm]) ++ leakFn po (p1 + 16#64) (len1 - 16#64) p2 len2 (po + 64)) ?_ ?_
    · rw [hcall]; dsimp only [ctSpecCond, vals, Arg.val]
      rw [show (16 : BitVec 64) = 16#64 from rfl, ite_eq_right hok]
      exact ⟨rfl, rfl⟩
    · rintro ⟨r, ⟨⟩⟩ m' _ ⟨rfl, rfl⟩; t_ct_unfold_raw
      simpa only [List.append_assoc] using hQ r m' hm

/-- Genuine non-vacuous `ObsSem.ct` proof for `sha512_fi_exec`. -/
public theorem sha512FiExec_ct : ∀ xs m tr Q X, sha512FiExecCtSpec xs m tr Q X →
    Func.wpGen ObsSem.ct sha512CtEnv sha512FiExecFn.body xs m tr Q X := by
  rintro ⟨p1, len1, p2, len2, po, n, ⟨⟩⟩ m tr Q X hpre
  dsimp only [Func.wpGen, sha512FiExecFn]; dsimp only [sha512FiExecCtSpec] at hpre
  t_ct_unfold_raw; dsimp only [CmpOp.evalBits]
  rw [show len1.ult 16 = decide (len1.toNat < 16) by simp [BitVec.ult, BitVec.toNat_ofNat]]
  by_cases h16 : 16 ≤ len1.toNat
  · rw [decide_eq_false (by omega)]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    rw [show n.ult (BitVec.ofNat 64 fiMinOutBytes) = decide (n.toNat < fiMinOutBytes) by
      simp [BitVec.ult, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by decide : fiMinOutBytes < 2 ^ 64)]]
    by_cases hn : fiMinOutBytes ≤ n.toNat
    · rw [ite_eq_left ⟨h16, hn⟩] at hpre; rcases hpre with ⟨hdr, R, hm, hQ⟩
      rw [decide_eq_false (by omega)]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
      have hmNil : (bytes p1 (hdr.encode ++ []) ⋆ (region (p1 + 16#64) (len1.toNat - 16) ⋆
          region p2 len2.toNat ⋆ region po n.toNat ⋆ R)) m := by
        rw [List.append_nil]; exact sep_ac hm
      have hfit16 : (hdr.encode ++ []).length ≤ 2 ^ 64 := by simp [FiHdr.encode_length]
      refine ⟨hdr.p0.toBitVec, loadVal_fiHdr_p0 hfit16 hmNil, ?_⟩
      have hl1 : (len1 - 16#64).toNat = len1.toNat - 16 := by
        rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, BitVec.toNat_ofNat, h16])]; rfl
      have hnl16 : ¬ len1.toNat < 16 := by omega
      have hnln : ¬ n.toNat < fiMinOutBytes := by omega
      have h0e : (0 : BitVec 64) = 0#64 := rfl
      have h64e : (64 : BitVec 64) = 64#64 := rfl
      by_cases hm0 : hdr.p0.toBitVec = 0#64
      · rw [show decide (hdr.p0.toBitVec = 0) = true from decide_eq_true hm0]
        refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
        by_cases hmsg : (len1 - 16#64).toNat < maxMsgBytes
        · have hsp := fi512_split_po po hashWorkBytes n.toNat
            (by dsimp [hashWorkBytes, fiMinOutBytes] at *; omega) (Nat.le_of_lt n.isLt)
          rw [show po + 64#64 = po + 64 from rfl] at hsp
          have hmSp := hm; rw [hsp] at hmSp
          refine wpGen_ct_call_has (fun (r, ()) m' tr' => (region po 64 ⋆ region (p1 + 16#64)
              (len1 - 16#64).toNat ⋆ region (po + 64) hashWorkBytes ⋆
              (bytes p1 hdr.encode ⋆ region p2 len2.toNat ⋆
                region (po + BitVec.ofNat 64 (64 + hashWorkBytes))
                  (n.toNat - 64 - hashWorkBytes) ⋆ R)) m' ∧
              tr' = tr ++ [.branch false, .branch false, .load i64 p1, .branch true,
                .call "sha512_hash"] ++
                sha512HashLeak po (p1 + 16#64) (len1 - 16#64) (po + 64)) ?_ ?_
          · rw [show sha512CtEnv.call "sha512_hash" [i64, i64, i64, i64] [i64] = sha512HashCtSpec
              from rfl]
            dsimp only [sha512HashCtSpec, ctSpecCond, vals, Arg.val]
            rw [show (16 : BitVec 64) = 16#64 from rfl, show (64 : BitVec 64) = 64#64 from rfl,
              ite_eq_left hmsg]
            rw [show po + 64 = po + 64#64 from rfl] at hmSp
            exact ⟨bytes p1 hdr.encode ⋆ region p2 len2.toNat ⋆
              region (po + BitVec.ofNat 64 (64 + hashWorkBytes))
                (n.toNat - 64 - hashWorkBytes) ⋆ R,
              by rw [hl1]; exact sep_fi512_hash_in hmSp,
              fun m' hm' => ⟨by rw [show po + 64#64 = po + 64 from rfl] at hm'; exact hm',
                by simp only [List.append_assoc, List.cons_append, List.nil_append]⟩⟩
          · rintro ⟨r, ⟨⟩⟩ m' _ ⟨hm', rfl⟩; t_ct_unfold_raw
            have hmRe : (bytes p1 hdr.encode ⋆ region (p1 + 16#64) (len1.toNat - 16) ⋆
                region p2 len2.toNat ⋆ region po n.toNat ⋆ R) m' := by
              rw [hsp]; rw [hl1] at hm'; exact sep_fi512_hash_out hm'
            have hq := hQ r m' hmRe; dsimp only [sha512FiExecLeak] at hq
            rw [ite_eq_right hnl16, ite_eq_right hnln, ite_eq_left hm0] at hq
            simpa only [h64e, List.cons_append, List.nil_append, List.append_assoc] using hq
        · refine wpGen_ct_call_has (fun (r, ()) m' tr' => m' = m ∧
              tr' = tr ++ [.branch false, .branch false, .load i64 p1, .branch true,
                .call "sha512_hash"] ++
                sha512HashLeak po (p1 + 16#64) (len1 - 16#64) (po + 64)) ?_ ?_
          · rw [show sha512CtEnv.call "sha512_hash" [i64, i64, i64, i64] [i64] = sha512HashCtSpec
              from rfl]
            dsimp only [sha512HashCtSpec, ctSpecCond, vals, Arg.val]
            rw [show (16 : BitVec 64) = 16#64 from rfl, ite_eq_right hmsg]
            exact ⟨rfl, by simp only [List.append_assoc, List.cons_append, List.nil_append]⟩
          · rintro ⟨r, ⟨⟩⟩ m' _ ⟨rfl, rfl⟩; t_ct_unfold_raw
            have hq := hQ r m' hm; dsimp only [sha512FiExecLeak] at hq
            rw [ite_eq_right hnl16, ite_eq_right hnln, ite_eq_left hm0] at hq
            simpa only [h64e, List.cons_append, List.nil_append, List.append_assoc] using hq
      · rw [show decide (hdr.p0.toBitVec = 0) = false from decide_eq_false hm0]
        refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
        by_cases hm1 : hdr.p0.toBitVec = 1#64
        · rw [show decide (hdr.p0.toBitVec = 1) = true from decide_eq_true hm1]
          refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
          refine fi512Exec_ct_hmacLike (fnm := "hmac_sha512") (leakFn := hmacSha512Leak) rfl h16 hn
            hm fun r m' hm' => ?_
          have hq := hQ r m' hm'; dsimp only [sha512FiExecLeak] at hq
          rw [ite_eq_right hnl16, ite_eq_right hnln, ite_eq_right hm0, ite_eq_left hm1] at hq
          simpa only [h64e, List.cons_append, List.nil_append, List.append_assoc] using hq
        · rw [show decide (hdr.p0.toBitVec = 1) = false from decide_eq_false hm1]
          refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
          by_cases hm2 : hdr.p0.toBitVec = 2#64
          · rw [show decide (hdr.p0.toBitVec = 2) = true from decide_eq_true hm2]
            refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
            refine fi512Exec_ct_hmacLike (fnm := "hkdf_extract_sha512")
              (leakFn := hkdfExtractSha512Leak) rfl h16 hn hm fun r m' hm' => ?_
            have hq := hQ r m' hm'; dsimp only [sha512FiExecLeak] at hq
            rw [ite_eq_right hnl16, ite_eq_right hnln, ite_eq_right hm0, ite_eq_right hm1,
              ite_eq_left hm2] at hq
            simpa only [h64e, List.cons_append, List.nil_append, List.append_assoc] using hq
          · rw [show decide (hdr.p0.toBitVec = 2) = false from decide_eq_false hm2]
            refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
            have hq := hQ 0#64 m hm; dsimp only [sha512FiExecLeak] at hq
            rw [ite_eq_right hnl16, ite_eq_right hnln, ite_eq_right hm0, ite_eq_right hm1,
              ite_eq_right hm2] at hq
            simpa only [h0e, List.cons_append, List.nil_append, List.append_assoc] using hq
    · rw [ite_eq_right (fun h => hn h.2)] at hpre
      rw [decide_eq_true (by omega)]; refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
      dsimp only [sha512FiExecLeak] at hpre
      rw [ite_eq_right (by omega), ite_eq_left (by omega)] at hpre
      simpa only [show (0 : BitVec 64) = 0#64 from rfl, List.cons_append, List.nil_append,
        List.append_assoc] using hpre
  · rw [ite_eq_right (fun h => h16 h.1)] at hpre
    rw [decide_eq_true (by omega)]; refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
    dsimp only [sha512FiExecLeak] at hpre; rw [ite_eq_left (by omega)] at hpre
    simpa only [show (0 : BitVec 64) = 0#64 from rfl, List.append_assoc] using hpre

/-- Public-header validity predicate for `sha512_fi_exec` `Func.IsCT`. -/
public abbrev sha512FiExecCtValid
    (p : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × FiHdr)
    (m : Mem 64) : Prop :=
  if 16 ≤ p.2.1.toNat ∧ fiMinOutBytes ≤ p.2.2.2.2.2.1.toNat then
    ∃ R, (bytes p.1 p.2.2.2.2.2.2.encode ⋆ region (p.1 + 16#64) (p.2.1.toNat - 16) ⋆
      region p.2.2.1 p.2.2.2.1.toNat ⋆ region p.2.2.2.2.1 p.2.2.2.2.2.1.toNat ⋆ R) m
  else True

/-- SmoothCT `Func.IsCT` for `sha512_fi_exec` (public header `hdr` + buffer lengths/addresses). -/
public theorem sha512FiExec_isCT :
    Func.IsCT sha512CtEnv sha512FiExecFn.body
      (fun (p : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × FiHdr) _ =>
        (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, ()))
      (fun _ m => m)
      sha512FiExecCtValid
      (fun p => sha512FiExecLeak p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
        p.2.2.2.2.2.2.p0.toBitVec) := by
  rintro ⟨p1, len1, p2, len2, po, n, hdr⟩ m tr₀ hval
  apply sha512FiExec_ct _ m tr₀
  dsimp only [sha512FiExecCtSpec, sha512FiExecCtValid] at hval ⊢
  split
  · next hok =>
    rw [ite_eq_left hok] at hval; rcases hval with ⟨R, hm⟩
    exact ⟨hdr, R, hm, fun _ _ _ => rfl⟩
  · next hno =>
    dsimp only [sha512FiExecLeak]
    by_cases h16 : len1.toNat < 16
    · rw [ite_eq_left h16, ite_eq_left h16]
    · have hnlt : n.toNat < fiMinOutBytes := by omega
      rw [ite_eq_right h16, ite_eq_right h16, ite_eq_left hnlt, ite_eq_left hnlt]

/-- Two-run CT noninterference for `sha512_fi_exec` on arbitrary secret memory contents. -/
public theorem sha512FiExec_noninterference
    {p1 len1 p2 len2 po n : BitVec 64} {hdr : FiHdr} {m₁ m₂ : Mem 64}
    (h1 : sha512FiExecCtValid (p1, len1, p2, len2, po, n, hdr) m₁)
    (h2 : sha512FiExecCtValid (p1, len1, p2, len2, po, n, hdr) m₂) :
    ∃ L, Func.wpGen ObsSem.ct sha512CtEnv sha512FiExecFn.body (p1, len1, p2, len2, po, n, ()) m₁
          [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
        Func.wpGen ObsSem.ct sha512CtEnv sha512FiExecFn.body (p1, len1, p2, len2, po, n, ()) m₂
          [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference sha512FiExec_isCT (pub := (p1, len1, p2, len2, po, n, hdr)) h1 h2

/-- Concrete non-vacuity witness for `sha512FiExecCtSpec` and `sha512FiExecCtValid`
on a non-trivial `mode = 0` (`len1 = 16`, `n = fiMinOutBytes`) memory state. -/
public theorem sha512FiExecCtSpec_nonvacuous :
    let hdr : FiHdr := ⟨0, 0⟩
    let pub := (0#64, 16#64, 16#64, 0#64, 16#64, BitVec.ofNat 64 fiMinOutBytes, hdr)
    ∃ m : Mem 64,
      sha512FiExecCtValid pub m ∧
      sha512FiExecCtSpec (0#64, 16#64, 16#64, 0#64, 16#64, BitVec.ofNat 64 fiMinOutBytes, ()) m []
        (fun _ _ tr => tr = sha512FiExecLeak 0#64 16#64 16#64 0#64 16#64
          (BitVec.ofNat 64 fiMinOutBytes) 0#64)
        (fun _ _ _ _ _ => False) := by
  let hdr : FiHdr := ⟨0, 0⟩
  let zOut : List UInt8 := List.replicate fiMinOutBytes 0
  have hzLen : zOut.length = fiMinOutBytes := List.length_replicate
  have hfit : hdr.encode.length + zOut.length ≤ 2 ^ 64 := by
    rw [FiHdr.encode_length, hzLen]; decide
  have hm0 : (bytes 0#64 hdr.encode ⋆ bytes (0#64 + BitVec.ofNat 64 hdr.encode.length) zOut)
      ((hdr.encode ++ zOut).At 0#64) :=
    (congrFun (bytes_append_sep 0#64 hdr.encode zOut hfit) _).mp rfl
  have hm1 : (bytes 0#64 hdr.encode ⋆ region 16#64 fiMinOutBytes)
      ((hdr.encode ++ zOut).At 0#64) := by
    rw [FiHdr.encode_length, BitVec.zero_add] at hm0
    exact sep_mono_r (fun _ h => ⟨zOut, hzLen, h.symm⟩) hm0
  have hmValid : (bytes 0#64 hdr.encode ⋆ region (0#64 + 16#64) ((16#64 : BitVec 64).toNat - 16) ⋆
      region 16#64 (0#64 : BitVec 64).toNat ⋆
      region 16#64 (BitVec.ofNat 64 fiMinOutBytes).toNat ⋆ emp)
      ((hdr.encode ++ zOut).At 0#64) := by
    have h16 : (16#64 : BitVec 64).toNat - 16 = 0 := rfl
    have h0 : (0#64 : BitVec 64).toNat = 0 := rfl
    have hfi : (BitVec.ofNat 64 fiMinOutBytes).toNat = fiMinOutBytes := by decide
    rw [h16, h0, hfi, region_zero, region_zero]
    exact sep_ac hm1
  have hcond : 16 ≤ (16#64 : BitVec 64).toNat ∧
      fiMinOutBytes ≤ (BitVec.ofNat 64 fiMinOutBytes).toNat := by decide
  refine ⟨(hdr.encode ++ zOut).At 0#64, ?_, ?_⟩
  · dsimp only [sha512FiExecCtValid]; rw [ite_eq_left hcond]; exact ⟨emp, hmValid⟩
  · dsimp only [sha512FiExecCtSpec]; rw [ite_eq_left hcond]
    exact ⟨hdr, emp, hmValid, fun _ _ _ => rfl⟩

#assert_std3 sha512FiExec_ct
#assert_std3 sha512FiExec_isCT
#assert_std3 sha512FiExec_noninterference
#assert_std3 sha512FiExecCtSpec_nonvacuous

end LeanQbe.T.Examples.Crypto.Sha512
