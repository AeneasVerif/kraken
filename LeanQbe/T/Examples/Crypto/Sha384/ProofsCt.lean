/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Sha384.Proofs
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
# Closed 21/21 `ModuleOkG ObsSem.ct` Bundle for `sha384Mod` (`Sha384.ProofsCt`)

Completes dynamic DOIT constant-time verification (`<= std3`, `0` sorry, `0` ISA imports) over
`ObsSem.ct` for ALL `21/21` functions in `sha384Mod`:
1. `ModuleOkG` and `moduleOkG_of_checkAcyclic`.
2. Deterministic public-header / public-length `sha384FiExecLeak`, `sha384FiExecCtSpec`, and
   `sha384FiExec_ct` covering `sha384_fi_exec`.
3. `sha384CtxUpdate_isCT`, `sha384CtxFinal_isCT`, `sha384FiExec_isCT`, and closed
   `sha384Mod_ct_ok : ModuleOkG ObsSem.ct sha384CtEnvFull sha384Mod`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.Sha384

open LeanQbe.T LeanQbe.T.SemExt LeanQbe.T.ProofUtil LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp LeanQbe.T.Examples.Crypto.CtKit
open LeanQbe.T.Examples.Crypto.Sha512 LeanQbe.T.Examples.Crypto.Sha512.Spec
open LeanQbe.T.Examples.Crypto.Sha384.Spec Std.ExtHashMap

/-! ## 1. Generalized Acyclic `ModuleOkG` -/

/-- Generalized `ModuleOk` over an arbitrary observable semantics `S : ObsSem W` and
specification environment `Γ : WpEnvG W`. -/
public structure ModuleOkG {W : Type} (S : ObsSem W) (Γ : WpEnvG W) (M : Module) : Prop where
  nodup : M.namesNodup
  fnsOk : ∀ pre fn post, M.fns = pre ++ fn :: post →
    fn.Wf ∧ fn.callsOk (pre.map Fn.sig ++ M.externs.map Extern.sig) M.exits ∧
      ∀ xs m w Q X, Γ.call fn.name fn.as fn.rs xs m w Q X →
        Func.wpGen S Γ fn.body xs m w Q X

/-- Construct `ModuleOkG S Γ M` from `M.checkAcyclic = true` plus per-function well-formedness
and `Func.wpGen S Γ` soundness. -/
public theorem moduleOkG_of_checkAcyclic {W : Type} {S : ObsSem W} {Γ : WpEnvG W} {M : Module}
    (hcheck : M.checkAcyclic = true) (hwf : ∀ fn ∈ M.fns, fn.Wf)
    (hwp : ∀ fn ∈ M.fns, ∀ xs m w Q X,
      Γ.call fn.name fn.as fn.rs xs m w Q X → Func.wpGen S Γ fn.body xs m w Q X) :
    ModuleOkG S Γ M := by
  simp only [Module.checkAcyclic, Bool.and_eq_true] at hcheck
  refine ⟨Module.namesNodup_of_checkNamesNodup hcheck.1, fun pre fn post hsplit => ?_⟩
  have hmem : fn ∈ M.fns := hsplit ▸ by simp
  refine ⟨hwf fn hmem, ?_, hwp fn hmem⟩
  simpa using Module.checkFnsCallsOk_ok M.exits (M.externs.map Extern.sig)
    [] M.fns pre fn post hcheck.2 hsplit

/-! ## 2. `sha384_fi_exec` CT Spec, Proof, & Full 21-Function `sha384CtEnvFull` -/

/-- Exact public-header / public-length `LeakTrace` for `sha384_fi_exec`. -/
@[expose] public def sha384FiExecLeak
    (p1 len1 p2 len2 po n mode param : BitVec 64) : LeakTrace :=
  if len1.toNat < 16 then [.branch true]
  else
    let in1 := p1 + 16#64
    let l1 := len1 - 16#64
    let wk48 := po + 48#64
    [.branch false, .load i64 p1, .load i64 (p1 + 8#64)] ++
    if mode = 0#64 then
      if n.toNat < 1008 then [.branch true, .branch true]
      else [.branch true, .branch false, .call "sha384_hash"] ++
        sha384HashLeak po in1 l1 wk48
    else if mode = 1#64 then
      if n.toNat < 1200 then [.branch false, .branch true, .branch true]
      else [.branch false, .branch true, .branch false, .call "hmac_sha384"] ++
        hmacSha384Leak po in1 l1 p2 len2 wk48
    else if mode = 2#64 then
      if n.toNat < 1200 then [.branch false, .branch false, .branch true, .branch true]
      else [.branch false, .branch false, .branch true, .branch false,
        .call "hkdf_extract_sha384"] ++ hkdfExtractSha384Leak po in1 l1 p2 len2 wk48
    else if mode = 3#64 then
      if 12240 < param.toNat then
        [.branch false, .branch false, .branch false, .branch true, .branch true]
      else if n.toNat < param.toNat + 1360 then
        [.branch false, .branch false, .branch false, .branch true, .branch false, .branch true]
      else
        [.branch false, .branch false, .branch false, .branch true, .branch false, .branch false,
          .call "hkdf_expand_sha384"] ++ hkdfExpandSha384Leak po param in1 l1 p2 len2
    else [.branch false, .branch false, .branch false, .branch false]

/-- `ObsSem.ct` specification for `sha384_fi_exec` (header `hdr` public, payload/output secret). -/
@[expose] public def sha384FiExecCtSpec :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (p1, len1, p2, len2, po, n, ()) m tr Q _ =>
    if 16 ≤ len1.toNat then
      ∃ (hdr : FiHdr) (R : Mem 64 → Prop),
        (bytes p1 hdr.encode ⋆ region (p1 + 16#64) (len1.toNat - 16) ⋆
          region p2 len2.toNat ⋆ region po n.toNat ⋆ R) m ∧
        ∀ r m', (bytes p1 hdr.encode ⋆ region (p1 + 16#64) (len1.toNat - 16) ⋆
          region p2 len2.toNat ⋆ region po n.toNat ⋆ R) m' →
          Q (r, ()) m' (tr ++ sha384FiExecLeak p1 len1 p2 len2 po n
            hdr.p0.toBitVec hdr.p1.toBitVec)
    else
      Q (0#64, ()) m (tr ++ sha384FiExecLeak p1 len1 p2 len2 po n 0#64 0#64)

/-- Complete 21/21 `ObsSem.ct` specification environment for `sha384Mod`. -/
@[expose] public def sha384CtEnvFull : WpEnvG LeakTrace where
  call f as bs := match f, as, bs with
    | "sha384_fi_exec",
        [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64],
        [Ty.bits 64] => sha384FiExecCtSpec
    | f', as', bs' => sha384CtEnv.call f' as' bs'

private theorem sha384CtEnv_refines_full : sha384CtEnv.Refines sha384CtEnvFull := by
  intro f as bs xs m tr Q X h
  dsimp only [sha384CtEnvFull]
  split
  · exact False.elim h
  · exact h

private theorem sep_fi_hmac_in {A B C D E F R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ (D ⋆ E ⋆ F) ⋆ R) m) : (D ⋆ B ⋆ C ⋆ E ⋆ (A ⋆ F ⋆ R)) m := sep_ac h

private theorem sep_fi_hmac_out {A B C D E F R : Mem 64 → Prop} {m : Mem 64}
    (h : (D ⋆ B ⋆ C ⋆ E ⋆ (A ⋆ F ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ (D ⋆ E ⋆ F) ⋆ R) m := sep_ac h

private theorem sep_fi_hash_in {A B C D E F R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ (D ⋆ E ⋆ F) ⋆ R) m) : (D ⋆ B ⋆ E ⋆ (A ⋆ C ⋆ F ⋆ R)) m := sep_ac h

private theorem sep_fi_hash_out {A B C D E F R : Mem 64 → Prop} {m : Mem 64}
    (h : (D ⋆ B ⋆ E ⋆ (A ⋆ C ⋆ F ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ (D ⋆ E ⋆ F) ⋆ R) m := sep_ac h

private theorem sep_fi_exp_in {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ (D ⋆ E) ⋆ R) m) : (D ⋆ B ⋆ C ⋆ (A ⋆ E ⋆ R)) m := sep_ac h

private theorem sep_fi_exp_out {A B C D E R : Mem 64 → Prop} {m : Mem 64}
    (h : (D ⋆ B ⋆ C ⋆ (A ⋆ E ⋆ R)) m) : (A ⋆ B ⋆ C ⋆ (D ⋆ E) ⋆ R) m := sep_ac h

private theorem fiExec_ct_hmacLike {fnm : Sym}
    {leakFn : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → LeakTrace}
    {p1 len1 p2 len2 po n : BitVec 64} {hdr : FiHdr} {R : Mem 64 → Prop}
    {m : Mem 64} {tr : LeakTrace} {Q : PostG LeakTrace [i64]} {X : XPostG LeakTrace}
    (hcall : sha384CtEnv.call fnm [i64, i64, i64, i64, i64, i64] [i64] =
      fun (out, key, klen, msg, mlen, wk, ()) m tr Q _ =>
        ctSpecCond (klen.toNat < maxMsgBytes ∧ mlen.toNat < maxMsgBytes)
          (region out 48 ⋆ region key klen.toNat ⋆ region msg mlen.toNat ⋆
            region wk hmacSha384WorkBytes) (leakFn out key klen msg mlen wk) Q m tr)
    (h16 : 16 ≤ len1.toNat) (hn : ¬ n.toNat < 1200)
    (hm : (bytes p1 hdr.encode ⋆ region (p1 + 16#64) (len1.toNat - 16) ⋆
      region p2 len2.toNat ⋆ region po n.toNat ⋆ R) m)
    (hQ : ∀ r m', (bytes p1 hdr.encode ⋆ region (p1 + 16#64) (len1.toNat - 16) ⋆
      region p2 len2.toNat ⋆ region po n.toNat ⋆ R) m' →
      Q (r, ()) m' (tr ++ [.call fnm] ++ leakFn po (p1 + 16#64) (len1 - 16#64) p2 len2 (po + 48))) :
    wpGen ObsSem.ct sha384CtEnv Q X (.call (as := [i64, i64, i64, i64, i64, i64]) (bs := [i64])
      fnm (.var po, .var (p1 + 16), .var (len1 - 16), .var p2, .var len2, .var (po + 48), ())
      fun (r, ()) => .ret (.var r, ())) m tr := by
  have hl1 : (len1 - 16#64).toNat = len1.toNat - 16 := by
    rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, BitVec.toNat_ofNat, h16])]; rfl
  have h48 : po + 48#64 = po + 48 := rfl
  by_cases hok : (len1 - 16#64).toNat < maxMsgBytes ∧ len2.toNat < maxMsgBytes
  · have hsp := Detail.fi_split_po po 48 hmacSha384WorkBytes n.toNat
      (by dsimp [hmacSha384WorkBytes]; omega) (Nat.le_of_lt n.isLt)
    rw [h48] at hsp
    have hmSp := hm; rw [hsp] at hmSp
    refine wpGen_ct_call_has (fun (r, ()) m' tr' => (region po 48 ⋆ region (p1 + 16#64)
        (len1 - 16#64).toNat ⋆ region p2 len2.toNat ⋆ region (po + 48) hmacSha384WorkBytes ⋆
        (bytes p1 hdr.encode ⋆ region (po + BitVec.ofNat 64 (48 + hmacSha384WorkBytes))
          (n.toNat - 48 - hmacSha384WorkBytes) ⋆ R)) m' ∧
        tr' = (tr ++ [.call fnm]) ++ leakFn po (p1 + 16#64) (len1 - 16#64) p2 len2 (po + 48)) ?_ ?_
    · rw [hcall]; dsimp only [ctSpecCond, vals, Arg.val]
      rw [show (16 : BitVec 64) = 16#64 from rfl, show (48 : BitVec 64) = 48#64 from rfl,
        ite_eq_left hok]
      rw [show po + 48 = po + 48#64 from rfl] at hmSp
      exact ⟨bytes p1 hdr.encode ⋆ region (po + BitVec.ofNat 64 (48 + hmacSha384WorkBytes))
        (n.toNat - 48 - hmacSha384WorkBytes) ⋆ R,
        by rw [hl1]; exact sep_fi_hmac_in hmSp,
        fun m' hm' => ⟨by rw [show po + 48#64 = po + 48 from rfl] at hm'; exact hm', rfl⟩⟩
    · rintro ⟨r, ⟨⟩⟩ m' _ ⟨hm', rfl⟩; t_ct_unfold_raw
      have hmRe : (bytes p1 hdr.encode ⋆ region (p1 + 16#64) (len1.toNat - 16) ⋆
          region p2 len2.toNat ⋆ region po n.toNat ⋆ R) m' := by
        rw [hsp]; rw [hl1] at hm'; exact sep_fi_hmac_out hm'
      simpa only [List.append_assoc] using hQ r m' hmRe
  · refine wpGen_ct_call_has (fun (r, ()) m' tr' => m' = m ∧
        tr' = (tr ++ [.call fnm]) ++ leakFn po (p1 + 16#64) (len1 - 16#64) p2 len2 (po + 48)) ?_ ?_
    · rw [hcall]; dsimp only [ctSpecCond, vals, Arg.val]
      rw [show (16 : BitVec 64) = 16#64 from rfl, ite_eq_right hok]
      exact ⟨rfl, rfl⟩
    · rintro ⟨r, ⟨⟩⟩ m' _ ⟨rfl, rfl⟩; t_ct_unfold_raw
      simpa only [List.append_assoc] using hQ r m' hm

/-- `ObsSem.ct` soundness for `sha384_fi_exec`. -/
public theorem sha384FiExec_ct : ∀ xs m tr Q X, sha384FiExecCtSpec xs m tr Q X →
    Func.wpGen ObsSem.ct sha384CtEnv sha384FiExecFn.body xs m tr Q X := by
  rintro ⟨p1, len1, p2, len2, po, n, ⟨⟩⟩ m tr Q X hpre
  dsimp only [Func.wpGen, sha384FiExecFn]; dsimp only [sha384FiExecCtSpec] at hpre
  t_ct_unfold_raw; dsimp only [CmpOp.evalBits]
  rw [show len1.ult 16 = decide (len1.toNat < 16) by simp [BitVec.ult, BitVec.toNat_ofNat]]
  by_cases h16 : 16 ≤ len1.toNat
  · rw [ite_eq_left h16] at hpre; rcases hpre with ⟨hdr, R, hm, hQ⟩
    rw [decide_eq_false (by omega)]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
    have hmNil : (bytes p1 (hdr.encode ++ []) ⋆ (region (p1 + 16#64) (len1.toNat - 16) ⋆
        region p2 len2.toNat ⋆ region po n.toNat ⋆ R)) m := by
      rw [List.append_nil]; exact sep_ac hm
    have hfit16 : (hdr.encode ++ []).length ≤ 2 ^ 64 := by simp [FiHdr.encode_length]
    refine ⟨hdr.p0.toBitVec, loadVal_fiHdr_p0 hfit16 hmNil,
      hdr.p1.toBitVec, loadVal_fiHdr_p1 hfit16 hmNil, ?_⟩
    have hl1 : (len1 - 16#64).toNat = len1.toNat - 16 := by
      rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def, BitVec.toNat_ofNat, h16])]; rfl
    have hnl16 : ¬ len1.toNat < 16 := by omega
    have h0e : (0 : BitVec 64) = 0#64 := rfl
    have h8e : (8 : BitVec 64) = 8#64 := rfl
    have h48e : (48 : BitVec 64) = 48#64 := rfl
    have hp1n : hdr.p1.toBitVec.toNat = hdr.p1.toNat := UInt64.toNat_toBitVec hdr.p1
    by_cases hm0 : hdr.p0.toBitVec = 0#64
    · rw [show decide (hdr.p0.toBitVec = 0) = true from decide_eq_true hm0]
      refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
      rw [show n.ult 1008 = decide (n.toNat < 1008) by simp [BitVec.ult, BitVec.toNat_ofNat]]
      by_cases hnlt : n.toNat < 1008
      · rw [decide_eq_true hnlt]; refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
        have hq := hQ 0#64 m hm
        dsimp only [sha384FiExecLeak] at hq
        rw [ite_eq_right hnl16, ite_eq_left hm0, ite_eq_left hnlt] at hq
        simpa only [h0e, h8e, List.cons_append, List.nil_append, List.append_assoc] using hq
      · rw [decide_eq_false hnlt]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
        by_cases hmsg : (len1 - 16#64).toNat < maxMsgBytes
        · have hsp := Detail.fi_split_po po 48 sha384HashWorkBytes n.toNat
            (by dsimp [sha384HashWorkBytes]; omega) (Nat.le_of_lt n.isLt)
          rw [show po + 48#64 = po + 48 from rfl] at hsp
          have hmSp := hm; rw [hsp] at hmSp
          refine wpGen_ct_call_has (fun (r, ()) m' tr' => (region po 48 ⋆ region (p1 + 16#64)
              (len1 - 16#64).toNat ⋆ region (po + 48) sha384HashWorkBytes ⋆
              (bytes p1 hdr.encode ⋆ region p2 len2.toNat ⋆
                region (po + BitVec.ofNat 64 (48 + sha384HashWorkBytes))
                  (n.toNat - 48 - sha384HashWorkBytes) ⋆ R)) m' ∧
              tr' = tr ++ [.branch false, .load i64 p1, .load i64 (p1 + 8), .branch true,
                .branch false, .call "sha384_hash"] ++
                sha384HashLeak po (p1 + 16#64) (len1 - 16#64) (po + 48)) ?_ ?_
          · rw [show sha384CtEnv.call "sha384_hash" [i64, i64, i64, i64] [i64] = sha384HashCtSpec
              from rfl]
            dsimp only [sha384HashCtSpec, ctSpecCond, vals, Arg.val]
            rw [show (16 : BitVec 64) = 16#64 from rfl, show (48 : BitVec 64) = 48#64 from rfl,
              ite_eq_left hmsg]
            rw [show po + 48 = po + 48#64 from rfl] at hmSp
            exact ⟨bytes p1 hdr.encode ⋆ region p2 len2.toNat ⋆
              region (po + BitVec.ofNat 64 (48 + sha384HashWorkBytes))
                (n.toNat - 48 - sha384HashWorkBytes) ⋆ R,
              by rw [hl1]; exact sep_fi_hash_in hmSp,
              fun m' hm' => ⟨by rw [show po + 48#64 = po + 48 from rfl] at hm'; exact hm',
                by simp [List.append_assoc]⟩⟩
          · rintro ⟨r, ⟨⟩⟩ m' _ ⟨hm', rfl⟩; t_ct_unfold_raw
            have hmRe : (bytes p1 hdr.encode ⋆ region (p1 + 16#64) (len1.toNat - 16) ⋆
                region p2 len2.toNat ⋆ region po n.toNat ⋆ R) m' := by
              rw [hsp]; rw [hl1] at hm'
              exact sep_fi_hash_out hm'
            have hq := hQ r m' hmRe; dsimp only [sha384FiExecLeak] at hq
            rw [ite_eq_right hnl16, ite_eq_left hm0, ite_eq_right hnlt] at hq
            simpa only [h8e, h48e, List.cons_append, List.nil_append, List.append_assoc] using hq
        · refine wpGen_ct_call_has (fun (r, ()) m' tr' => m' = m ∧
              tr' = tr ++ [.branch false, .load i64 p1, .load i64 (p1 + 8), .branch true,
                .branch false, .call "sha384_hash"] ++
                sha384HashLeak po (p1 + 16#64) (len1 - 16#64) (po + 48)) ?_ ?_
          · rw [show sha384CtEnv.call "sha384_hash" [i64, i64, i64, i64] [i64] = sha384HashCtSpec
              from rfl]
            dsimp only [sha384HashCtSpec, ctSpecCond, vals, Arg.val]
            rw [show (16 : BitVec 64) = 16#64 from rfl, ite_eq_right hmsg]
            exact ⟨rfl, by simp [List.append_assoc]⟩
          · rintro ⟨r, ⟨⟩⟩ m' _ ⟨rfl, rfl⟩; t_ct_unfold_raw
            have hq := hQ r m' hm; dsimp only [sha384FiExecLeak] at hq
            rw [ite_eq_right hnl16, ite_eq_left hm0, ite_eq_right hnlt] at hq
            simpa only [h8e, h48e, List.cons_append, List.nil_append, List.append_assoc] using hq
    · rw [show decide (hdr.p0.toBitVec = 0) = false from decide_eq_false hm0]
      refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
      by_cases hm1 : hdr.p0.toBitVec = 1#64
      · rw [show decide (hdr.p0.toBitVec = 1) = true from decide_eq_true hm1]
        refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
        rw [show n.ult 1200 = decide (n.toNat < 1200) by simp [BitVec.ult, BitVec.toNat_ofNat]]
        by_cases hnlt : n.toNat < 1200
        · rw [decide_eq_true hnlt]; refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
          have hq := hQ 0#64 m hm; dsimp only [sha384FiExecLeak] at hq
          rw [ite_eq_right hnl16, ite_eq_right hm0, ite_eq_left hm1, ite_eq_left hnlt] at hq
          simpa only [h0e, h8e, List.cons_append, List.nil_append, List.append_assoc] using hq
        · rw [decide_eq_false hnlt]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
          refine fiExec_ct_hmacLike (fnm := "hmac_sha384") (leakFn := hmacSha384Leak) rfl h16 hnlt
            hm fun r m' hm' => ?_
          have hq := hQ r m' hm'; dsimp only [sha384FiExecLeak] at hq
          rw [ite_eq_right hnl16, ite_eq_right hm0, ite_eq_left hm1, ite_eq_right hnlt] at hq
          simpa only [h8e, h48e, List.cons_append, List.nil_append, List.append_assoc] using hq
      · rw [show decide (hdr.p0.toBitVec = 1) = false from decide_eq_false hm1]
        refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
        by_cases hm2 : hdr.p0.toBitVec = 2#64
        · rw [show decide (hdr.p0.toBitVec = 2) = true from decide_eq_true hm2]
          refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
          rw [show n.ult 1200 = decide (n.toNat < 1200) by simp [BitVec.ult, BitVec.toNat_ofNat]]
          by_cases hnlt : n.toNat < 1200
          · rw [decide_eq_true hnlt]; refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
            have hq := hQ 0#64 m hm; dsimp only [sha384FiExecLeak] at hq
            rw [ite_eq_right hnl16, ite_eq_right hm0, ite_eq_right hm1, ite_eq_left hm2,
              ite_eq_left hnlt] at hq
            simpa only [h0e, h8e, List.cons_append, List.nil_append, List.append_assoc] using hq
          · rw [decide_eq_false hnlt]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
            refine fiExec_ct_hmacLike (fnm := "hkdf_extract_sha384")
              (leakFn := hkdfExtractSha384Leak) rfl h16 hnlt hm fun r m' hm' => ?_
            have hq := hQ r m' hm'; dsimp only [sha384FiExecLeak] at hq
            rw [ite_eq_right hnl16, ite_eq_right hm0, ite_eq_right hm1, ite_eq_left hm2,
              ite_eq_right hnlt] at hq
            simpa only [h8e, h48e, List.cons_append, List.nil_append, List.append_assoc] using hq
        · rw [show decide (hdr.p0.toBitVec = 2) = false from decide_eq_false hm2]
          refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
          by_cases hm3 : hdr.p0.toBitVec = 3#64
          · rw [show decide (hdr.p0.toBitVec = 3) = true from decide_eq_true hm3]
            refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
            rw [show (12240 : BitVec 64).ult hdr.p1.toBitVec = decide (12240 < hdr.p1.toNat) by
              simp [BitVec.ult, BitVec.toNat_ofNat]]
            by_cases hpbad : 12240 < hdr.p1.toNat
            · rw [decide_eq_true hpbad]; refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
              have hq := hQ 0#64 m hm; dsimp only [sha384FiExecLeak] at hq
              rw [ite_eq_right hnl16, ite_eq_right hm0, ite_eq_right hm1, ite_eq_right hm2,
                ite_eq_left hm3, hp1n, ite_eq_left hpbad] at hq
              simpa only [h0e, h8e, List.cons_append, List.nil_append, List.append_assoc] using hq
            · rw [decide_eq_false hpbad]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
              have hneed : (hdr.p1.toBitVec + 1360#64).toNat = hdr.p1.toNat + 1360 := by
                rw [BitVec.toNat_add]; simp [BitVec.toNat_ofNat]; omega
              rw [show n.ult (hdr.p1.toBitVec + 1360) = decide (n.toNat < hdr.p1.toNat + 1360) by
                simp [BitVec.ult, hneed]]
              by_cases hnlt : n.toNat < hdr.p1.toNat + 1360
              · rw [decide_eq_true hnlt]; refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
                have hq := hQ 0#64 m hm; dsimp only [sha384FiExecLeak] at hq
                rw [ite_eq_right hnl16, ite_eq_right hm0, ite_eq_right hm1, ite_eq_right hm2,
                  ite_eq_left hm3, hp1n, ite_eq_right hpbad, ite_eq_left hnlt] at hq
                simpa only [h0e, h8e, List.cons_append, List.nil_append, List.append_assoc] using hq
              · rw [decide_eq_false hnlt]; refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
                by_cases hexp : hkdfExpandValid384 hdr.p1.toBitVec (len1 - 16#64) len2
                · have hsp := region_split (a := po) (n1 := hdr.p1.toNat + hkdfExpandWorkBytes384)
                    (n2 := n.toNat - (hdr.p1.toNat + hkdfExpandWorkBytes384))
                    (by dsimp [hkdfExpandWorkBytes384]; omega)
                  rw [show hdr.p1.toNat + hkdfExpandWorkBytes384 +
                    (n.toNat - (hdr.p1.toNat + hkdfExpandWorkBytes384)) = n.toNat by
                      dsimp [hkdfExpandWorkBytes384]; omega] at hsp
                  have hmSp := hm; rw [hsp] at hmSp
                  refine wpGen_ct_call_has (fun (r, ()) m' tr' => (region po (hdr.p1.toNat +
                      hkdfExpandWorkBytes384) ⋆ region (p1 + 16#64) (len1 - 16#64).toNat ⋆
                      region p2 len2.toNat ⋆ (bytes p1 hdr.encode ⋆
                        region (po + BitVec.ofNat 64 (hdr.p1.toNat + hkdfExpandWorkBytes384))
                          (n.toNat - (hdr.p1.toNat + hkdfExpandWorkBytes384)) ⋆ R)) m' ∧
                      tr' = tr ++ [.branch false, .load i64 p1, .load i64 (p1 + 8),
                        .branch false, .branch false, .branch false, .branch true, .branch false,
                        .branch false, .call "hkdf_expand_sha384"] ++
                        hkdfExpandSha384Leak po hdr.p1.toBitVec (p1 + 16#64) (len1 - 16#64)
                          p2 len2) ?_ ?_
                  · rw [show sha384CtEnv.call "hkdf_expand_sha384"
                        [i64, i64, i64, i64, i64, i64] [i64] = hkdfExpandSha384CtSpec from rfl]
                    dsimp only [hkdfExpandSha384CtSpec, ctSpecCond, vals, Arg.val]
                    rw [show (16 : BitVec 64) = 16#64 from rfl, ite_eq_left hexp]
                    exact ⟨bytes p1 hdr.encode ⋆
                      region (po + BitVec.ofNat 64 (hdr.p1.toNat + hkdfExpandWorkBytes384))
                        (n.toNat - (hdr.p1.toNat + hkdfExpandWorkBytes384)) ⋆ R,
                      by rw [hl1, hp1n]; exact sep_fi_exp_in hmSp,
                      fun m' hm' => ⟨by rw [hp1n] at hm'; exact hm', by simp [List.append_assoc]⟩⟩
                  · rintro ⟨r, ⟨⟩⟩ m' _ ⟨hm', rfl⟩; t_ct_unfold_raw
                    have hmRe : (bytes p1 hdr.encode ⋆ region (p1 + 16#64) (len1.toNat - 16) ⋆
                        region p2 len2.toNat ⋆ region po n.toNat ⋆ R) m' := by
                      rw [hsp]; rw [hl1] at hm'; exact sep_fi_exp_out hm'
                    have hq := hQ r m' hmRe; dsimp only [sha384FiExecLeak] at hq
                    rw [ite_eq_right hnl16, ite_eq_right hm0, ite_eq_right hm1, ite_eq_right hm2,
                      ite_eq_left hm3, hp1n, ite_eq_right hpbad, ite_eq_right hnlt] at hq
                    simpa only [h8e, List.cons_append, List.nil_append, List.append_assoc] using hq
                · refine wpGen_ct_call_has (fun (r, ()) m' tr' => m' = m ∧
                      tr' = tr ++ [.branch false, .load i64 p1, .load i64 (p1 + 8),
                        .branch false, .branch false, .branch false, .branch true, .branch false,
                        .branch false, .call "hkdf_expand_sha384"] ++
                        hkdfExpandSha384Leak po hdr.p1.toBitVec (p1 + 16#64) (len1 - 16#64)
                          p2 len2) ?_ ?_
                  · rw [show sha384CtEnv.call "hkdf_expand_sha384"
                        [i64, i64, i64, i64, i64, i64] [i64] = hkdfExpandSha384CtSpec from rfl]
                    dsimp only [hkdfExpandSha384CtSpec, ctSpecCond, vals, Arg.val]
                    rw [show (16 : BitVec 64) = 16#64 from rfl, ite_eq_right hexp]
                    exact ⟨rfl, by simp [List.append_assoc]⟩
                  · rintro ⟨r, ⟨⟩⟩ m' _ ⟨rfl, rfl⟩; t_ct_unfold_raw
                    have hq := hQ r m' hm; dsimp only [sha384FiExecLeak] at hq
                    rw [ite_eq_right hnl16, ite_eq_right hm0, ite_eq_right hm1, ite_eq_right hm2,
                      ite_eq_left hm3, hp1n, ite_eq_right hpbad, ite_eq_right hnlt] at hq
                    simpa only [h8e, List.cons_append, List.nil_append, List.append_assoc] using hq
          · rw [show decide (hdr.p0.toBitVec = 3) = false from decide_eq_false hm3]
            refine ⟨fun h => Bool.noConfusion h, fun _ => ?_⟩
            have hq := hQ 0#64 m hm; dsimp only [sha384FiExecLeak] at hq
            rw [ite_eq_right hnl16, ite_eq_right hm0, ite_eq_right hm1, ite_eq_right hm2,
              ite_eq_right hm3] at hq
            simpa only [h0e, h8e, List.cons_append, List.nil_append, List.append_assoc] using hq
  · rw [ite_eq_right h16] at hpre
    rw [decide_eq_true (by omega)]; refine ⟨fun _ => ?_, fun h => Bool.noConfusion h⟩
    dsimp only [sha384FiExecLeak] at hpre; rw [ite_eq_left (by omega)] at hpre
    simpa only [show (0 : BitVec 64) = 0#64 from rfl, List.append_assoc] using hpre

/-! ## 3. Streaming `Func.IsCT` & Closed 21/21 `sha384Mod_ct_ok` -/

/-- SmoothCT `Func.IsCT` for `sha384_ctx_update` (public addresses, `total`, and `len`). -/
public theorem sha384CtxUpdate_isCT :
    Func.IsCT sha384CtEnv sha384CtxUpdateFn.body
      (fun (p : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) _ =>
        (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2, ()))
      (fun _ m => m)
      (fun p m => ∃ R, (region p.1 320 ⋆ region p.2.2.1 p.2.2.2.1.toNat ⋆
        region p.2.2.2.2 640 ⋆ R) m)
      (fun p => sha384CtxUpdateLeak p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2) := by
  rintro ⟨ctx, total, data, len, kptr⟩ m tr₀ ⟨R, hm⟩
  exact sha384CtxUpdate_ct (ctx, total, data, len, kptr, ()) m tr₀ _ _
    ⟨len.toNat, R, Nat.le_refl _, Nat.le_of_lt len.isLt, hm, fun _ _ => rfl⟩

/-- SmoothCT `Func.IsCT` for `sha384_ctx_final` (public addresses and `total`). -/
public theorem sha384CtxFinal_isCT :
    Func.IsCT sha384CtEnv sha384CtxFinalFn.body
      (fun (p : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64) _ =>
        (p.1, p.2.1, p.2.2.1, p.2.2.2, ()))
      (fun _ m => m)
      (fun p m => ∃ R, (region p.1 48 ⋆ region p.2.1 320 ⋆ region p.2.2.2 640 ⋆ R) m)
      (fun p => sha384CtxFinalLeak p.1 p.2.1 p.2.2.1 p.2.2.2) := by
  rintro ⟨out, ctx, total, kptr⟩ m tr₀ ⟨R, hm⟩
  exact sha384CtxFinal_ct (out, ctx, total, kptr, ()) m tr₀ _ _ ⟨R, hm, fun _ _ => rfl⟩

/-- SmoothCT `Func.IsCT` for `sha384_fi_exec` (public header `hdr` + buffer lengths/addresses). -/
public theorem sha384FiExec_isCT :
    Func.IsCT sha384CtEnv sha384FiExecFn.body
      (fun (p : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64 × FiHdr) _ =>
        (p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2.1, ()))
      (fun _ m => m)
      (fun p m => if 16 ≤ p.2.1.toNat then ∃ R, (bytes p.1 p.2.2.2.2.2.2.encode ⋆
        region (p.1 + 16#64) (p.2.1.toNat - 16) ⋆ region p.2.2.1 p.2.2.2.1.toNat ⋆
        region p.2.2.2.2.1 p.2.2.2.2.2.1.toNat ⋆ R) m else True)
      (fun p => sha384FiExecLeak p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1
        p.2.2.2.2.2.2.p0.toBitVec p.2.2.2.2.2.2.p1.toBitVec) := by
  rintro ⟨p1, len1, p2, len2, po, n, hdr⟩ m tr₀ hval
  apply sha384FiExec_ct _ m tr₀
  dsimp only [sha384FiExecCtSpec]
  split
  · next h16 =>
    rw [ite_eq_left h16] at hval; rcases hval with ⟨R, hm⟩
    exact ⟨hdr, R, hm, fun _ _ _ => rfl⟩
  · next hn16 =>
    dsimp only [sha384FiExecLeak]; rw [ite_eq_left (by omega), ite_eq_left (by omega)]

private theorem allFns_mem {P : Fn → Prop} : ∀ {fs : List Fn}, AllFns P fs → ∀ f ∈ fs, P f
  | [], _, _, h => nomatch h
  | _ :: _, ⟨hp, _hrest⟩, _, .head _ => hp
  | _ :: _, ⟨_, hrest⟩, f, .tail _ h => allFns_mem hrest f h

/-- Complete `ModuleOkG ObsSem.ct sha384CtEnvFull sha384Mod` certificate covering ALL `21/21`
functions in `sha384Mod` (`0` sorry, `<= std3`). -/
public theorem sha384Mod_ct_ok : ModuleOkG ObsSem.ct sha384CtEnvFull sha384Mod := by
  have hwfAll : ∀ fn ∈ sha384Mod.fns, fn.Wf := allFns_mem sha384Mod_fn_wf
  refine moduleOkG_of_checkAcyclic sha384Mod_acyclic hwfAll fun fn hmem xs m tr Q X hc => ?_
  have hwf := hwfAll fn hmem
  refine Func.wpGen_env_mono ObsSem.ct_mono sha384CtEnv_refines_full hwf ?_
  dsimp only [sha384Mod, sha384Fns] at hmem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rcases xs with ⟨kptr, ⟨⟩⟩; rcases hc with ⟨R, hm, hQ⟩
    exact sha512InitK_ct sha384CtEnv hm hQ
  · rcases xs with ⟨st, blk, kptr, wk, ⟨⟩⟩; rcases hc with ⟨R, hm, hQ⟩
    exact sha512CompressW_ct sha384CtEnv hm hQ
  · exact sha512CompressBlocks_ct xs m tr Q X hc
  · exact sha512FinalizeTail_ct xs m tr Q X hc
  · exact sha384InitIv_ct sha384CtEnv xs m tr Q X hc
  · exact sha384StoreBe_ct sha384CtEnv xs m tr Q X hc
  · exact ctEq48_ct sha384CtEnv xs m tr Q X hc
  · exact sha384Memzero_ct sha384CtEnv xs m tr Q X hc
  · exact sha384CopyBytes_ct sha384CtEnv xs m tr Q X hc
  · exact sha384XorPad128_ct sha384CtEnv xs m tr Q X hc
  · exact sha384CtxUpdate_ct xs m tr Q X hc
  · exact sha384CtxFinal_ct xs m tr Q X hc
  · exact sha384HashK_ct xs m tr Q X hc
  · exact sha384Hash_ct xs m tr Q X hc
  · exact hmacNormKey384_ct xs m tr Q X hc
  · exact hmacOuterHash384_ct xs m tr Q X hc
  · exact hmacSha384_ct xs m tr Q X hc
  · exact hmacSha384Verify_ct xs m tr Q X hc
  · exact hkdfExtractSha384_ct xs m tr Q X hc
  · exact hkdfExpandSha384_ct xs m tr Q X hc
  · exact sha384FiExec_ct xs m tr Q X hc

#assert_std3 sha384FiExec_ct
#assert_std3 sha384CtxUpdate_isCT
#assert_std3 sha384CtxFinal_isCT
#assert_std3 sha384FiExec_isCT
#assert_std3 sha384Mod_ct_ok

end LeanQbe.T.Examples.Crypto.Sha384
