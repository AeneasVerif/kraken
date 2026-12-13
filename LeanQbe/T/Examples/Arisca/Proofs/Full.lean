/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Examples.Arisca.Src.Module
public import LeanQbe.T.Examples.Arisca.Spec.Header
public import LeanQbe.T.Examples.Arisca.Spec.Parse
public import LeanQbe.T.Examples.Arisca.Spec.Poly
public import LeanQbe.T.Examples.Arisca.Spec.Driver
import LeanQbe.T.Examples.Arisca.Proofs.Header
import LeanQbe.T.Examples.Arisca.Proofs.Parse
import LeanQbe.T.Examples.Arisca.Proofs.Poly
import LeanQbe.T.Examples.Arisca.Proofs.Driver
import LeanQbe.T.Logic.Bytes
import Kraken.Separation
import LeanQbe.T.Logic.FrameCalc.AC
meta import LeanQbe.T.Logic.FrameCalc.Tactic

/-!
# End-to-End ARiSCA ART v1.5 Checker Module Soundness (`Arisca.Proofs.Full`)

Upward-only composition of the `4` segment certificates (`Header`, `Parse`, `Poly`, `Driver`) into
flat `ariscaModule_ok : ModuleOk ariscaEnv ariscaModule`, deriving top-level
`arisca_check_aig_sound`, `arisca_check_bytes_sound`, `nvMem_ok`, and `arisca_check_bytes_nv`
with `XPost := False` (`0` `public section`, `0` `Arisca.Proof.*` imports, `<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.Proofs.Full

open Std Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Examples.Arisca
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.Arisca.Spec
open LeanQbe.T.Examples.Arisca.Spec.Header
open LeanQbe.T.Examples.Arisca.Spec.Driver

/-- Closed `45`-row specification table for `ariscaModule` (all `noExit = true`). -/
@[expose] public def ariscaSpecTable : List SpecEntry :=
  Spec.Header.specs ++ Spec.Parse.specs ++ Spec.Poly.specs ++ Spec.Driver.specs

/-- Canonical closed `Env` implementing `ariscaModule` (`45` rows). -/
@[expose] public def ariscaEnv : T.Env := T.Env.ofTable ariscaSpecTable

/-- Callee prefix before `arisca_check_aig` inside `ariscaModule.fns` (`42` fns). -/
public def ariscaAigPre : List Fn :=
  Src.Header.fns ++ Src.Parse.fns ++ Src.Poly.fns ++ Src.Driver.fns.take 11

/-- Shared AIG+ART checker `arisca_check_aig` (`43`rd slot of `ariscaModule.fns`). -/
public def ariscaCheckAigFn : Fn :=
  ⟨"arisca_check_aig", [i64, i64, i64], [.bool], Src.Driver.arisca_check_aig_body⟩

/-- Restricted `Env` visible to `arisca_check_aig` (`42` declared internal callees). -/
public def ariscaAigSolvedEnv : T.Env :=
  T.Env.restrict ariscaEnv (ariscaAigPre.map Fn.sig ++ ariscaModule.externs.map Extern.sig)

/-- Callee prefix before `arisca_check_bytes` inside `ariscaModule.fns` (`44` fns). -/
public def ariscaPre : List Fn :=
  Src.Header.fns ++ Src.Parse.fns ++ Src.Poly.fns ++ Src.Driver.fns.take 13

/-- Top-level `arisca_check_bytes` entry function (`45`th slot of `ariscaModule.fns`). -/
public def ariscaCheckBytesFn : Fn :=
  ⟨"arisca_check_bytes", [i64, i64, i64, i64, i64, i64], [i64],
    Src.Driver.arisca_check_bytes_body⟩

/-- Restricted `Env` visible to `arisca_check_bytes` (`44` declared internal callees). -/
public def ariscaSolvedEnv : T.Env :=
  T.Env.restrict ariscaEnv (ariscaPre.map Fn.sig ++ ariscaModule.externs.map Extern.sig)

/-- Concrete `1x1` AIGER binary bytes (`aig 3 2 0 1 1\n6\n\x02\x00`, `18` bytes). -/
@[expose] public def nvAigBytes : List UInt8 :=
  [0x61, 0x69, 0x67, 0x20, 0x33, 0x20, 0x32, 0x20, 0x30, 0x20, 0x31, 0x20, 0x31,
   0x0a, 0x36, 0x0a, 0x02, 0x00]

/-- Concrete ART v1 header placeholder bytes (`4` bytes). -/
@[expose] public def nvArtBytes : List UInt8 := [0, 0, 0, 0]

/-- Concrete `Mem 64` pointer for `nvAigBytes`. -/
public def nvAigPtr : BitVec 64 := 0x100000#64

/-- Concrete length of `nvAigBytes` (`18` bytes). -/
@[expose] public def nvAigLen : BitVec 64 := 18#64

/-- Concrete `Mem 64` pointer for `nvArtBytes`. -/
public def nvArtPtr : BitVec 64 := 0x100012#64

/-- Concrete length of `nvArtBytes` (`4` bytes). -/
@[expose] public def nvArtLen : BitVec 64 := 4#64

/-- Concrete `Mem 64` pointer for the `0x1000`-byte scratch region. -/
public def nvWorkPtr : BitVec 64 := 0x100016#64

/-- Concrete scratch capacity (`4096` bytes). -/
public def nvWorkCap : BitVec 64 := 0x1000#64

/-- Concrete `Mem 64` slab holding `nvAigBytes`, `nvArtBytes`, and `0x1000` scratch bytes. -/
public def nvMem : Mem 64 :=
  (nvAigBytes ++ nvArtBytes ++ List.replicate 0x1000 (0 : UInt8)).At nvAigPtr

/-- All `45` function names in `ariscaSpecTable` are pairwise distinct. -/
public theorem ariscaSpecTable_nodup : (ariscaSpecTable.map SpecEntry.name).Nodup := by
  show (["ar_rd32", "ar_next_word", "ar_aalloc", "u64_mul128", "ar_cmul", "ar_cadd", "ar_csub",
    "ar_cneg", "ar_cfrom_small", "ar_cpow2",
    "ar_pnum", "ar_pch", "ar_pvarint", "ar_parse_aig", "ar_parse_art_header_and_tables",
    "ar_mcmp", "ar_mhas_from", "ar_sigbit", "ar_msig", "ar_mvanish", "ar_munion",
    "ar_compact", "ar_sort_combine", "ar_gallop", "ar_merge_products", "ar_apply",
    "ar_add_q", "ar_build_sp0", "ar_load_rule", "ar_store_rule", "ar_build_R",
    "ar_ttsim", "ar_dzero", "ar_dlit", "ar_dmul", "ar_daxpy", "ar_dcanon",
    "ar_install_rule", "ar_mask6", "ar_do_gate", "ar_do_cone", "ar_setup_dynamic",
    "arisca_check_aig", "ar_check_main", "arisca_check_bytes"] : List String).Nodup
  decide

private theorem specTable_noExit_append {a b : List SpecEntry}
    (ha : ∀ e ∈ a, e.noExit = true) (hb : ∀ e ∈ b, e.noExit = true) :
    ∀ e ∈ a ++ b, e.noExit = true :=
  fun e he => (List.mem_append.mp he).elim (ha e) (hb e)

/-- Every entry in `ariscaSpecTable` has `noExit = true`. -/
public theorem ariscaSpecTable_noExit : ∀ e ∈ ariscaSpecTable, e.noExit = true :=
  specTable_noExit_append
    (specTable_noExit_append
      (specTable_noExit_append
        (List.all_eq_true.mp Spec.Header.specs_noExit)
        (List.all_eq_true.mp Spec.Parse.specs_noExit))
      (List.all_eq_true.mp Spec.Poly.specs_noExit))
    (List.all_eq_true.mp Spec.Driver.specs_noExit)

/-- Any `noExit = true` call in `ariscaEnv` holds for any exit postcondition `X'`. -/
public theorem ariscaEnv_noExit :
    ∀ f as bs xs m Q X X',
      ariscaEnv f as bs xs m Q X → ariscaEnv f as bs xs m Q X' :=
  T.Env.ofTable_noExit ariscaSpecTable_noExit

/-- Row lookup witness into `ariscaEnv` by table index. -/
public theorem ariscaEnv_row_at (i : Nat) (e : SpecEntry)
    (hi : ariscaSpecTable[i]? = some e := by rfl)
    (hno : ∀ xs m Q X, e.spec xs m Q X → e.eff xs m Q X := by intro _ _ _ _ h; exact h) :
    ∀ xs m Q X, e.spec xs m Q X → ariscaEnv e.name e.as e.rs xs m Q X :=
  fun xs m Q X h =>
    T.Env.ofTable_of_mem (List.mem_of_getElem? hi) ariscaSpecTable_nodup (hno xs m Q X h)

private theorem ariscaEnv_sat_self : ariscaEnv.Sat ariscaSpecTable :=
  T.Env.Sat.ofTable_self ariscaSpecTable_nodup

private theorem ariscaModule_fns_nodup : (ariscaModule.fns.map Fn.name).Nodup :=
  Module.fns_namesNodup_of_checkAcyclic ariscaModule_checkAcyclic

/-- All `45` C0 functions of `ariscaModule` implement `ariscaSpecTable`. -/
private theorem ariscaModule_tableImpl :
    TableImpl ariscaEnv ariscaModule.fns ariscaSpecTable := by
  have h012 := Env.Sat.left ariscaEnv_sat_self
  have h01 := Env.Sat.left h012
  have hHdr := Env.Sat.left h01
  have hPrs := Env.Sat.right h01
  have hPly := Env.Sat.right h012
  have hDrv := Env.Sat.right ariscaEnv_sat_self
  have hH := Proofs.Header.cert ariscaEnv (Env.Sat.nil ariscaEnv) hHdr
  have hP := Proofs.Parse.cert ariscaEnv hHdr hPrs
  have hPo := Proofs.Poly.cert ariscaEnv hHdr hPly
  have hD := Proofs.Driver.cert ariscaEnv h012 hDrv
  have hHP := TableImpl.append_sigs hH Proofs.Header.specs_sigs hP
  have hHPPo := TableImpl.append_sigs hHP
    (by simp [List.map_append, Proofs.Header.specs_sigs, Proofs.Parse.specs_sigs]) hPo
  have hAll := TableImpl.append_sigs hHPPo
    (by simp [List.map_append, Proofs.Header.specs_sigs, Proofs.Parse.specs_sigs,
      Proofs.Poly.specs_sigs]) hD
  simpa only [ariscaModule_fns, ariscaFns, ariscaSpecTable] using hAll

/-- Closed `ModuleOk` for `ariscaModule` against the canonical `45`-row `ariscaEnv`. -/
public theorem ariscaModule_ok : ModuleOk ariscaEnv ariscaModule :=
  Module.moduleOk_of_checkAcyclic ariscaModule_checkAcyclic ariscaModule_wf
    (Env.ofTable_sound ariscaModule_fns_nodup ariscaModule_tableImpl)

private theorem ariscaModule_fns_aig_split :
    ariscaModule.fns = ariscaAigPre ++ ariscaCheckAigFn :: Src.Driver.fns.drop 12 := by
  rfl

private theorem ariscaModule_fns_split :
    ariscaModule.fns = ariscaPre ++ [ariscaCheckBytesFn] := by
  rfl

/-- Top-level `arisca_check_aig` ART v1.5 soundness (`XPost := False`, `<= std3`) restricted to
the `42` declared internal callees (`spec = 0 / 1` multiplier and `spec = 2` `SPEC_MITER`). -/
private theorem arisca_check_aig_sound (cx art artLen : BitVec 64)
    (m : Mem 64) (Q : Post [.bool]) (s : ArCtxState) (g : Aig)
    (aig : List (BitVec 64)) (olit : List (BitVec 32)) (artBytes : List UInt8) (R : Mem 64 → Prop)
    (hwPos : 0 < s.w.toNat) (hwFit : s.w.toNat + s.wlen.toNat < 2 ^ 64)
    (htop : s.top.toNat = 776 + 8 * (g.I + 1 + g.ands.length) + 4 * g.outs.length)
    (htle : s.top.toNat ≤ s.wlen.toNat)
    (haig : s.aig = s.w + 776#64)
    (hol : s.olit = s.w + BitVec.ofNat 64 (776 + 8 * (g.I + 1 + g.ands.length)))
    (hAigArr : AigArraysRep g aig olit)
    (hM : s.M.toNat = g.M) (hI : s.I.toNat = g.I)
    (hA : s.A.toNat = g.ands.length) (hO : s.O.toNat = g.outs.length)
    (hrsn : s.rs_n = 0#32) (hrspt : s.rs_ptop = 0#64) (hrscap : s.rs_cap = 0#32)
    (hrspcap : s.rs_pcap = 0#64) (hptop : s.ptop = 0#64) (htn : s.tn = 0#32) (hqn : s.qn = 0#32)
    (hpc : s.pc = 0#32) (htc : s.tc = 0#32) (hcnr : s.cur_nr = 0#32)
    (hartLen : artLen.toNat = artBytes.length) (hartFit : art.toNat + artBytes.length < 2 ^ 64)
    (hm : (arCtxMem cx s ⋆ array64 s.aig aig ⋆
      array (t := i32) s.olit olit ⋆ region (s.w + s.top) (s.wlen.toNat - s.top.toNat) ⋆
      bytes art artBytes ⋆ R) m)
    (hQ : ∀ (ok : Bool) (m' : Mem 64),
      (ok = true → ariscaCircuitProp (BitVec.ofNat 32 (wordAt artBytes 2)) g) →
      (∃ s' : ArCtxState,
        (arCtxMem cx s' ⋆ region (s.w + 776#64) (s.wlen.toNat - 776) ⋆
          bytes art artBytes ⋆ R) m') →
      Q (ok, ⟨⟩) m') :
    Func.wp ariscaAigSolvedEnv Src.Driver.arisca_check_aig_body
      (cx, art, artLen, ⟨⟩) m Q (fun _ _ _ _ => False) :=
  ariscaModule_ok.wp_restrict (fn := ariscaCheckAigFn) ariscaModule_fns_aig_split
    (ariscaEnv_row_at 42 ⟨"arisca_check_aig", [i64, i64, i64], [.bool],
        ariscaCheckAigSpec, true⟩ (by rfl) (by intro _ _ _ _ h; exact h)
      (cx, art, artLen, ⟨⟩) m Q (fun _ _ _ _ => False)
      ⟨s, g, aig, olit, artBytes, R, hwPos, hwFit, htop, htle, haig, hol, hAigArr,
        hM, hI, hA, hO, hrsn, hrspt, hrscap, hrspcap, hptop, htn, hqn, hpc, htc, hcnr,
        hartLen, hartFit, hm, fun ok m' hok hm' => hQ ok m' hok hm'⟩)

/-- Top-level `arisca_check_bytes` ART v1.5 soundness (`XPost := False`, `<= std3`) restricted to
the `44` declared internal callees (`spec = 0 / 1` multiplier and `spec = 2` `SPEC_MITER`). -/
public theorem arisca_check_bytes_sound
    (aigPtr aigLen artPtr artLen workPtr workLen : BitVec 64)
    (m : Mem 64) (Q : Post [i64]) (aigBytes artBytes : List UInt8) (R : Mem 64 → Prop)
    (haig : aigLen.toNat = aigBytes.length)
    (hart : artLen.toNat = artBytes.length)
    (hm : (bytes aigPtr aigBytes ⋆ bytes artPtr artBytes ⋆
      region workPtr workLen.toNat ⋆ R) m)
    (hQ : ∀ (ret : BitVec 64) (m' : Mem 64),
      (ret = 20#64 → ∃ g : Aig,
        parseAig (toNatBytes aigBytes) = some g ∧
        ariscaCircuitProp (BitVec.ofNat 32 (wordAt artBytes 2)) g) →
      (bytes aigPtr aigBytes ⋆ bytes artPtr artBytes ⋆
        region workPtr workLen.toNat ⋆ R) m' →
      Q (ret, ⟨⟩) m') :
    Func.wp ariscaSolvedEnv Src.Driver.arisca_check_bytes_body
      (aigPtr, aigLen, artPtr, artLen, workPtr, workLen, ⟨⟩) m Q (fun _ _ _ _ => False) :=
  ariscaModule_ok.wp_restrict (fn := ariscaCheckBytesFn) ariscaModule_fns_split
    (ariscaEnv_row_at 44 ⟨"arisca_check_bytes", [i64, i64, i64, i64, i64, i64], [i64],
        ariscaCheckBytesSpec, true⟩ (by rfl) (by intro _ _ _ _ h; exact h)
      (aigPtr, aigLen, artPtr, artLen, workPtr, workLen, ⟨⟩) m Q (fun _ _ _ _ => False)
      ⟨aigBytes, artBytes, R, haig, hart, hm, fun ret m' h20 hm' => hQ ret m' h20 hm'⟩)

/-- Concrete `Mem 64` satisfies the separation-logic footprint of `arisca_check_bytes`. -/
public theorem nvMem_ok :
    (bytes nvAigPtr nvAigBytes ⋆ bytes nvArtPtr nvArtBytes ⋆
      region nvWorkPtr nvWorkCap.toNat ⋆ (ExtHashMap.emp : Mem 64 → Prop)) nvMem := by
  have hl_aig : nvAigBytes.length = 18 := rfl
  have hl_art : nvArtBytes.length = 4 := rfl
  have hl_rep : (List.replicate 0x1000 (0 : UInt8)).length = 0x1000 := List.length_replicate
  have hlen1 : nvAigBytes.length + (nvArtBytes ++ List.replicate 0x1000 (0 : UInt8)).length ≤
      2 ^ 64 := by
    rw [List.length_append, hl_aig, hl_art, hl_rep]; decide
  have hlen2 : nvArtBytes.length + (List.replicate 0x1000 (0 : UInt8)).length ≤ 2 ^ 64 := by
    rw [hl_art, hl_rep]; decide
  have hsep1 := Mem.At_append_sep nvAigBytes
    (nvArtBytes ++ List.replicate 0x1000 (0 : UInt8)) nvAigPtr hlen1
  have hsep2 := Mem.At_append_sep nvArtBytes
    (List.replicate 0x1000 (0 : UInt8)) nvArtPtr hlen2
  have hadr1 : nvAigPtr + BitVec.ofNat 64 nvAigBytes.length = nvArtPtr := by
    rw [hl_aig]; rfl
  have hadr2 : nvArtPtr + BitVec.ofNat 64 nvArtBytes.length = nvWorkPtr := by
    rw [hl_art]; rfl
  have hself : Eq ((nvAigBytes ++ nvArtBytes ++ List.replicate 0x1000 (0 : UInt8)).At nvAigPtr)
      nvMem := rfl
  rw [List.append_assoc, hsep1, hadr1, hsep2, hadr2] at hself
  have h1 : (bytes nvAigPtr nvAigBytes ⋆ bytes nvArtPtr nvArtBytes ⋆
      region nvWorkPtr nvWorkCap.toNat) nvMem := by
    have h0 : (Eq ((List.replicate 0x1000 (0 : UInt8)).At nvWorkPtr) ⋆
        (Eq (nvAigBytes.At nvAigPtr) ⋆ Eq (nvArtBytes.At nvArtPtr))) nvMem :=
      by fperm hself
    have h2 := sep_mono (P := Eq ((List.replicate 0x1000 (0 : UInt8)).At nvWorkPtr))
      (P' := region nvWorkPtr nvWorkCap.toNat)
      (fun _ h => ⟨List.replicate 0x1000 (0 : UInt8), hl_rep, h.symm⟩) h0
    fperm h2
  simpa [Std.ExtHashMap.sep_emp] using h1

/-- Concrete `Mem 64` non-vacuity witness for `arisca_check_bytes_sound` (`<= std3`). -/
public theorem arisca_check_bytes_nv :
    Func.wp ariscaSolvedEnv Src.Driver.arisca_check_bytes_body
      (nvAigPtr, nvAigLen, nvArtPtr, nvArtLen, nvWorkPtr, nvWorkCap, ⟨⟩) nvMem
      (fun r m' =>
        (bytes nvAigPtr nvAigBytes ⋆ bytes nvArtPtr nvArtBytes ⋆
          region nvWorkPtr nvWorkCap.toNat ⋆ (ExtHashMap.emp : Mem 64 → Prop)) m' ∧
        (r.1 = 20#64 → ∃ g : Aig,
          parseAig (toNatBytes nvAigBytes) = some g ∧
          ariscaCircuitProp (BitVec.ofNat 32 (wordAt nvArtBytes 2)) g))
      (fun _ _ _ _ => False) :=
  arisca_check_bytes_sound nvAigPtr nvAigLen nvArtPtr nvArtLen nvWorkPtr nvWorkCap nvMem _
    nvAigBytes nvArtBytes ExtHashMap.emp rfl rfl nvMem_ok
    (fun _ _ h20 hm' => ⟨hm', h20⟩)

end LeanQbe.T.Examples.Arisca.Proofs.Full
