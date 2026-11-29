/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.WasmPilot.ProofAig
public import LeanQbe.T.Examples.Arisca.Proof.BitblastBridge
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.ProofKit
import LeanQbe.T.Logic.C0Step
import LeanQbe.T.Logic.C0HeadStep
import LeanQbe.T.Logic.C0StepAttr
meta import LeanQbe.T.Logic.C0StepAttr
import LeanQbe.T.Logic.Arith
import LeanQbe.T.Logic.SlabLayout
import Kraken.Separation

/-!
# WP Soundness Proofs & `ModuleOk` for Wasm-Sandboxed ARiSCA Pilot (`Arisca.WasmPilot.Proof`)

Proves (`<= std3`, `0` `sorry`, strictly arch-neutral):
- `arisca_solve_and_check_bytes_wp`
- `hostAriscaMod_ok : ModuleOk pilotEnv hostAriscaMod`
- `ariscaCircuitProp_two_outs_unsat`, `bitblast_to_arisca_solve_and_check_sound`
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Arisca.WasmPilot

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.C0Step LeanQbe.T.C0HeadStep
open LeanQbe.T.ProofKit LeanQbe.T.ProofUtil LeanQbe.T.Wasm
open LeanQbe.T.Examples.Arisca LeanQbe.T.Examples.Arisca.Src
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.Arisca.Proof

public section

/-! ## 1. `arisca_solve_and_check_bytes` WP Proof -/

private theorem arisca_bytes_collapse_work {workBase workPtr : BitVec 64}
    {avail padNat workLen : Nat}
    (hpad : padNat + avail = workLen) (hav : 776 ≤ avail) (hfit : workPtr.toNat + workLen < 2 ^ 64)
    (hwb : workBase = workPtr + BitVec.ofNat 64 padNat)
    {s' : ArCtxState} {m' : Mem 64} {Rpre Rextra : Mem 64 → Prop}
    (hm' : (arCtxMem workBase s' ⋆ region (workBase + 776#64) (avail - 776) ⋆
      Rpre ⋆ region workPtr padNat ⋆ Rextra) m') :
    (Rpre ⋆ region workPtr workLen ⋆ Rextra) m' := by
  have h1 : (arCtxMem workBase s' ⋆ (region (workBase + 776#64) (avail - 776) ⋆
      region workPtr padNat ⋆ Rpre ⋆ Rextra)) m' := sep_cast hm' (by ac_rfl)
  have h2 := sep_mono (P' := region workBase 776) (fun _ h => arCtxMem_to_region h) h1
  have h776_bv : (776#64 : BitVec 64) = BitVec.ofNat 64 776 := rfl
  have h3 : ((region workBase 776 ⋆ region (workBase + BitVec.ofNat 64 776) (avail - 776)) ⋆
      (region workPtr padNat ⋆ Rpre ⋆ Rextra)) m' := by
    rw [h776_bv] at h2; exact sep_cast h2 (by ac_rfl)
  rw [region_merge_eq (by omega) (by omega : avail ≤ 2 ^ 64)] at h3
  have h4 : ((region workPtr padNat ⋆ region (workPtr + BitVec.ofNat 64 padNat) avail) ⋆
      (Rpre ⋆ Rextra)) m' := sep_cast h3 (by rw [hwb]; ac_rfl)
  rw [region_merge_eq (by omega) (by omega : workLen ≤ 2 ^ 64)] at h4
  exact sep_cast h4 (by ac_rfl)

private theorem arisca_bytes_collapse_post_solve
    {workBase workPtr aigPtr vmCtx memBase memLen' memCap : BitVec 64}
    {s1 : ArCtxState} {aigArr : List (BitVec 64)} {olit : List (BitVec 32)}
    {aigBytes : List UInt8} {R : Mem 64 → Prop} {m2 : Mem 64}
    {avail dOff padTop padNat workLen : Nat}
    (hle : dOff + 32 ≤ avail) (hge_top : s1.top.toNat ≤ dOff)
    (hpadTop : padTop = dOff - s1.top.toNat)
    (hs1top' : s1.top.toNat = 776 + 8 * aigArr.length + 4 * olit.length)
    (hs1tle : s1.top.toNat ≤ avail)
    (hs1aig : s1.aig = workBase + 776#64)
    (hs1ol' : s1.olit = workBase + BitVec.ofNat 64 (776 + 8 * aigArr.length))
    (hpad : padNat + avail = workLen) (hav : 776 ≤ avail)
    (hfit : workPtr.toNat + workLen < 2 ^ 64)
    (hwb : workBase = workPtr + BitVec.ofNat 64 padNat)
    (hwb_toNat : workBase.toNat = workPtr.toNat + padNat)
    (hinv_le' : memLen'.toNat ≤ memCap.toNat)
    (hm2 : (arAigDescMem (workBase + BitVec.ofNat 64 dOff) s1.aig s1.olit s1.M s1.I s1.A s1.O ⋆
      (region (workBase + BitVec.ofNat 64 (dOff + 32)) (avail - (dOff + 32)) ⋆
        (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen' ⋆
          cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆
          array64 s1.aig aigArr ⋆ array (t := i32) s1.olit olit ⋆
          region (workBase + s1.top) padTop ⋆ arCtxMem workBase s1 ⋆
          bytes aigPtr aigBytes ⋆ region workPtr padNat ⋆ R))) m2) :
    WasmMemInv true vmCtx memBase memLen' memCap
      (bytes aigPtr aigBytes ⋆ region workPtr workLen ⋆ R) m2 := by
  refine ⟨hinv_le', ?_⟩
  let descPtr := workBase + BitVec.ofNat 64 dOff
  have hdesc := sep_mono (P' := region descPtr 32) (fun _ hd => arAigDescMem_to_region hd) hm2
  have hmrg1 : (region descPtr 32 ⋆
      region (workBase + BitVec.ofNat 64 (dOff + 32)) (avail - (dOff + 32))) =
      region descPtr (avail - dOff) := by
    have h1 := region_merge_eq (a := descPtr) (n1 := 32) (n2 := avail - (dOff + 32))
      (n := avail - dOff) (by omega) (by omega)
    have ha1 : descPtr + BitVec.ofNat 64 32 = workBase + BitVec.ofNat 64 (dOff + 32) := by
      dsimp only [descPtr]; rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    rwa [ha1] at h1
  have htop_bv : s1.top = BitVec.ofNat 64 s1.top.toNat :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt s1.top.isLt])
  have ha_top : workBase + s1.top + BitVec.ofNat 64 padTop = descPtr := by
    dsimp only [descPtr]
    rw [htop_bv, BitVec.add_assoc, ← BitVec.ofNat_add,
      show s1.top.toNat + padTop = dOff by rw [hpadTop]; omega]
  have hmrg2 : (region (workBase + s1.top) padTop ⋆ region descPtr (avail - dOff)) =
      region (workBase + s1.top) (avail - s1.top.toNat) := by
    have h2 := region_merge_eq (a := workBase + s1.top) (n1 := padTop) (n2 := avail - dOff)
      (n := avail - s1.top.toNat) (by rw [hpadTop]; omega) (by omega)
    rwa [ha_top] at h2
  have h1 : ((region (workBase + s1.top) padTop ⋆
      (region descPtr 32 ⋆ region (workBase + BitVec.ofNat 64 (dOff + 32)) (avail - (dOff + 32)))) ⋆
      (array64 s1.aig aigArr ⋆ array (t := i32) s1.olit olit ⋆ arCtxMem workBase s1 ⋆
        bytes aigPtr aigBytes ⋆ region workPtr padNat ⋆
        (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen' ⋆
          cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆ R))) m2 :=
    sep_cast hdesc (by ac_rfl)
  rw [hmrg1, hmrg2] at h1
  have hpre : (array64 s1.aig aigArr ⋆ array (t := i32) s1.olit olit ⋆
      region (workBase + s1.top) (avail - s1.top.toNat) ⋆
      (arCtxMem workBase s1 ⋆ bytes aigPtr aigBytes ⋆ region workPtr padNat ⋆
        (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen' ⋆
          cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆ R))) m2 :=
    sep_cast h1 (by ac_rfl)
  have hcol := aigArraysPre_collapse (by omega) hs1top' hs1tle hs1aig hs1ol' hpre
  exact sep_cast
    (arisca_bytes_collapse_work (Rpre := bytes aigPtr aigBytes)
      (Rextra := cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen' ⋆
        cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆ R)
      hpad hav hfit hwb (sep_cast hcol (by ac_rfl)))
    (by ac_rfl)

theorem arisca_solve_and_check_bytes_wp (Γ : T.Env)
    (hParse : ∀ xs m Q X, arParseAigSpec xs m Q X →
      Γ "ar_parse_aig" [i64, i64, i64] [.bool] xs m Q X)
    (hSolveAig : ∀ xs m Q X, ariscaSolveAndCheckAigSpec xs m Q X →
      Γ "arisca_solve_and_check_aig" [i64, i64, i64, i64, i64] [i64] xs m Q X) :
    ∀ xs m Q X, ariscaSolveAndCheckBytesSpec xs m Q X →
      Func.wp Γ arisca_solve_and_check_bytes_body xs m Q X := by
  rintro ⟨aigPtr, aigLen, vmCtx, fuel, workPtr, workLen, _⟩ m Q X
    ⟨aigBytes, memBase, memLen, memCap, R, haigLen, hm, hQ⟩
  c0_hstraight
  c0_hsplit
  · c0_hstraight
    exact hQ 0#64 m (fun h => absurd h (by decide)) ⟨memLen, Nat.le_refl _, hm⟩
  · clear hc; c0_hstraight
    c0_hsplit
    · c0_hstraight
      exact hQ 0#64 m (fun h => absurd h (by decide)) ⟨memLen, Nat.le_refl _, hm⟩
    · clear hc; c0_hstraight
      c0_hsplit
      · c0_hstraight
        exact hQ 0#64 m (fun h => absurd h (by decide)) ⟨memLen, Nat.le_refl _, hm⟩
      · have hw_ne0 : workPtr ≠ 0#64 := hc; clear hc
        have hw_pos : 0 < workPtr.toNat :=
          Nat.pos_of_ne_zero fun h0 => hw_ne0 (BitVec.eq_of_toNat_eq (by simp [h0]))
        c0_hstraight
        refine head_wp_jnz rfl (fun _ => ?_) (fun _ => ?_)
        · c0_hstraight
          exact hQ 0#64 m (fun h => absurd h (by decide)) ⟨memLen, Nat.le_refl _, hm⟩
        · c0_hstraight
          refine head_wp_jnz rfl (fun _ => ?_) (fun hc => ?_)
          · c0_hstraight
            exact hQ 0#64 m (fun h => absurd h (by decide)) ⟨memLen, Nat.le_refl _, hm⟩
          · have hw_fit : workPtr.toNat + workLen.toNat < 2 ^ 64 :=
              bv64_ult_sub_max_toNat workPtr workLen hc
            clear hc
            c0_hstraight
            let padNat := (8 - workPtr.toNat % 8) % 8
            have hpad_lt8 : padNat < 8 := Nat.mod_lt _ (by decide)
            have hpad_eq :
                (((8 : BitVec 64) - (workPtr &&& (7 : BitVec 64)) &&&
                  (7 : BitVec 64))).toNat = padNat := bv64_pad8_eq workPtr
            have hpad_bv :
                (((8 : BitVec 64) - (workPtr &&& (7 : BitVec 64)) &&&
                  (7 : BitVec 64))) = BitVec.ofNat 64 padNat :=
              BitVec.eq_of_toNat_eq
                (by rw [hpad_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
            refine head_wp_jnz rfl (fun _ => ?_) (fun hc => ?_)
            · c0_hstraight
              exact hQ 0#64 m (fun h => absurd h (by decide)) ⟨memLen, Nat.le_refl _, hm⟩
            · have hlen_ge : padNat + 776 ≤ workLen.toNat := by
                have h776 :
                    (((8 : BitVec 64) - (workPtr &&& (7 : BitVec 64)) &&&
                      (7 : BitVec 64)) + 776).toNat = padNat + 776 := by
                  rw [BitVec.toNat_add, show ((776 : BitVec 64)).toNat = 776 from rfl,
                    hpad_eq, Nat.mod_eq_of_lt (by omega)]
                dsimp only [Arg.val] at hc
                simp only [BitVec.ult, decide_eq_false_iff_not, h776] at hc
                omega
              clear hc
              let workBase := workPtr + BitVec.ofNat 64 padNat
              let avail := workLen.toNat - padNat
              let Rvm : Mem 64 → Prop :=
                cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen ⋆
                cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat
              let padR := region workPtr padNat ⋆ Rvm ⋆ R
              have hinv_le : memLen.toNat ≤ memCap.toNat := hm.1
              have hm_flat : (region workPtr workLen.toNat ⋆ bytes aigPtr aigBytes ⋆ Rvm ⋆ R) m :=
                sep_cast hm.2 (by dsimp only [Rvm]; ac_rfl)
              have hm_sp1 : (region workPtr padNat ⋆ region workBase avail ⋆
                  bytes aigPtr aigBytes ⋆ Rvm ⋆ R) m := by
                have h0 := hm_flat
                rw [show workLen.toNat = padNat + avail by omega,
                    region_split (by omega : padNat + avail ≤ 2 ^ 64)] at h0
                dsimp only [workBase]
                exact sep_cast h0 (by ac_rfl)
              have hm_sp2 : (region workBase 776 ⋆ (region (workBase + 776#64) (avail - 776) ⋆
                  bytes aigPtr aigBytes ⋆ padR)) m := by
                have h0 := hm_sp1
                rw [show avail = 776 + (avail - 776) by omega,
                    region_split (by omega : 776 + (avail - 776) ≤ 2 ^ 64)] at h0
                have h776_bv : (776#64 : BitVec 64) = BitVec.ofNat 64 776 := rfl
                exact sep_cast h0 (by dsimp only [padR]; rw [h776_bv]; ac_rfl)
              obtain ⟨zs0, hzs0, hm_arr⟩ := region776_to_array_u8 (a := workBase)
                (R := region (workBase + 776#64) (avail - 776) ⋆ bytes aigPtr aigBytes ⋆ padR)
                (m := m) hm_sp2
              c0_hstraight
              rw [hpad_bv]
              have hav_bv : workLen - BitVec.ofNat 64 padNat = BitVec.ofNat 64 avail := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : padNat < 2 ^ 64)]
                  omega)), BitVec.toNat_ofNat, BitVec.toNat_ofNat,
                  Nat.mod_eq_of_lt (by omega : padNat < 2 ^ 64),
                  Nat.mod_eq_of_lt (by omega : avail < 2 ^ 64)]
              rw [hav_bv]
              change wp Γ Q X (.group _ _) m
              refine wp_loop_group (fun (rem : Nat) (args : Tup Val [i64]) (mL : Mem 64) =>
                  let ⟨zi, _⟩ := args
                  zi.toNat ≤ 776 ∧ rem = 776 - zi.toNat ∧
                  ∃ zs : List (BitVec 8), zs.length = 776 ∧
                    (∀ k < zi.toNat, zs.getD k 0#8 = 0#8) ∧
                    (array (t := i8) workBase zs ⋆
                      region (workBase + 776#64) (avail - 776) ⋆
                      bytes aigPtr aigBytes ⋆ padR) mL) ?_ ?_
              · intro J rem ⟨zi, _⟩ mL hrec ⟨hzi_le, _, zs, hzs_len, hzs0_k, hmL⟩
                c0_hstraight
                refine head_wp_jnz rfl (fun hc => ?_) (fun hc => ?_)
                · c0_hstraight
                  simp only [Arg.val, BitVec.ult, decide_eq_true_eq] at hc
                  rw [show ((776 : BitVec 64)).toNat = 776 from rfl] at hc
                  have hzi1 : (zi + 1#64).toNat = zi.toNat + 1 := by
                    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  refine wp_store_sep (c0_store_array8 (a := workBase) (i := zi) (xs := zs)
                      (R := region (workBase + 776#64) (avail - 776) ⋆
                        bytes aigPtr aigBytes ⋆ padR)
                      (BitVec.truncate 8 0#32) (sep_cast hmL (by ac_rfl))
                      (by rw [hzs_len]; exact hc))
                    fun m_st hm_st => ?_
                  c0_hstraight
                  rw [show BitVec.truncate 8 0#32 = 0#8 from rfl] at hm_st
                  exact hrec (776 - (zi + 1#64).toNat) (zi + 1#64, ()) m_st (by omega)
                    ⟨by omega, by rw [hzi1], zs.set zi.toNat 0#8, by simp [hzs_len],
                     fun k hk => by
                       rw [hzi1] at hk
                       rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | rfl
                       · rw [getD_eq_getElem (zs.set zi.toNat 0#8) 0#8
                            (by rw [List.length_set, hzs_len]; omega),
                            List.getElem_set_ne (by omega)]
                         have hk0 := hzs0_k k hlt
                         rwa [getD_eq_getElem zs 0#8 (by omega)] at hk0
                       · rw [getD_eq_getElem (zs.set zi.toNat 0#8) 0#8
                            (by rw [List.length_set, hzs_len]; omega),
                            List.getElem_set_self (by rw [List.length_set, hzs_len]; exact hc)],
                     sep_cast hm_st (by ac_rfl)⟩
                · simp only [Arg.val, BitVec.ult, decide_eq_false_iff_not] at hc
                  rw [show ((776 : BitVec 64)).toNat = 776 from rfl] at hc
                  have hzi_eq : zi.toNat = 776 := by omega
                  have hzs_rep : zs = List.replicate 776 0#8 := by
                    refine List.ext_getElem (by rw [hzs_len, List.length_replicate])
                      (fun k hk1 hk2 => ?_)
                    simp only [List.getElem_replicate]
                    have hk' := hzs0_k k (by omega)
                    rwa [getD_eq_getElem zs 0#8 (by omega)] at hk'
                  rw [hzs_rep] at hmL
                  have hmL' : (array (t := i8) workBase (List.replicate 776 0#8) ⋆
                      (region (workBase + 776#64) (avail - 776) ⋆
                        bytes aigPtr aigBytes ⋆ padR)) mL :=
                    sep_cast hmL (by ac_rfl)
                  have hmL_ctx := array_zero776_to_arCtxMem (cx := workBase)
                    (R := region (workBase + 776#64) (avail - 776) ⋆ bytes aigPtr aigBytes ⋆ padR)
                    (m := mL) hmL'
                  c0_hstraight
                  let s0 : ArCtxState :=
                    { zeroArCtxState with
                      w := workBase, wlen := BitVec.ofNat 64 avail, top := 776#64 }
                  have hwb_toNat : workBase.toNat = workPtr.toNat + padNat := by
                    dsimp only [workBase]
                    rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega : padNat < 2 ^ 64),
                      Nat.mod_eq_of_lt (by omega : workPtr.toNat + padNat < 2 ^ 64)]
                  have hwb_pos : 0 < workBase.toNat := by rw [hwb_toNat]; omega
                  have hav64 : (BitVec.ofNat 64 avail).toNat = avail := by
                    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : avail < 2 ^ 64)]
                  dsimp only [Arg.val]
                  apply wp_call_of_spec
                  refine hParse (workBase, aigPtr, aigLen, ()) _ _ _ ⟨s0, aigBytes, padR,
                    hwb_pos, rfl, by rw [hav64]; omega,
                    by dsimp only [s0]; rw [hav64, hwb_toNat]; omega, haigLen,
                    by exact sep_cast hm (by dsimp only [s0]; rw [hav64]; ac_rfl),
                    fun ok m1 hpost => ?_⟩
                  have collapse_work {s' : ArCtxState} {m' : Mem 64} {Rextra : Mem 64 → Prop}
                      (hm' : (arCtxMem workBase s' ⋆ region (workBase + 776#64) (avail - 776) ⋆
                        bytes aigPtr aigBytes ⋆ region workPtr padNat ⋆ Rextra) m') :
                      (bytes aigPtr aigBytes ⋆ region workPtr workLen.toNat ⋆ Rextra) m' :=
                    arisca_bytes_collapse_work (by omega) (by omega) hw_fit rfl hm'
                  rcases hpost with ⟨rfl, s1, _, _, _, _, _, _, _, _, _, hm1⟩ |
                    ⟨rfl, g, aigArr, olit, s1, hParseG, hAigRep, _, hs1w, hs1wl, _, _, _,
                      _, _, _, _, _, _, _, _, _, _, hs1M, hs1I, hs1A, hs1O, hs1aig, hs1ol,
                      hs1top, hs1tle, hm1⟩
                  · c0_hstraight
                    refine head_wp_jnz rfl (fun h => by cases h) (fun _ => ?_)
                    c0_hstraight
                    rw [show s0.w = workBase from rfl,
                      show s0.wlen = BitVec.ofNat 64 avail from rfl, hav64] at hm1
                    dsimp only [padR] at hm1
                    rw [sep_assoc (region workPtr padNat) Rvm R, ← sep_assoc] at hm1
                    have hm1' := collapse_work (Rextra := Rvm ⋆ R) hm1
                    exact hQ 0#64 m1 (fun h => absurd h (by decide))
                      ⟨memLen, Nat.le_refl _, hinv_le, sep_cast hm1' (by dsimp only [Rvm]; ac_rfl)⟩
                  · c0_hstraight
                    refine head_wp_jnz rfl (fun _ => ?_) (fun h => by cases h)
                    have hs0w : s0.w = workBase := rfl
                    have hs0wl : s0.wlen = BitVec.ofNat 64 avail := rfl
                    rw [hs0w] at hs1w hs1aig hs1ol
                    rw [hs0wl] at hs1wl
                    rw [hs1w] at hm1
                    rw [hs1wl, hav64] at hs1tle hm1
                    dsimp only [padR] at hm1
                    rw [sep_assoc (region workPtr padNat) Rvm R, ← sep_assoc] at hm1
                    c0_hstraight
                    have hm1_top : (arCtxMem workBase s1 ⋆
                        (array64 s1.aig aigArr ⋆ array (t := i32) s1.olit olit ⋆
                          region (workBase + s1.top) (avail - s1.top.toNat) ⋆
                          bytes aigPtr aigBytes ⋆ region workPtr padNat ⋆ Rvm ⋆ R)) m1 :=
                      sep_cast hm1 (by simp only [sep_assoc])
                    refine wp_load_of (load_top hm1_top) ?_
                    c0_hstraight
                    have hs1top' : s1.top.toNat = 776 + 8 * aigArr.length + 4 * olit.length := by
                      rw [hs1top, hAigRep.aig_len, hAigRep.olit_len]
                    have hs1ol' : s1.olit =
                        workBase + BitVec.ofNat 64 (776 + 8 * aigArr.length) := by
                      rw [hs1ol, hAigRep.aig_len]
                    have halign_lt : align8 s1.top.toNat < avail + 8 := by unfold align8; omega
                    have hal_lt64 : align8 s1.top.toNat < 2 ^ 64 := by omega
                    have hd_eq : (s1.top + 7 &&& ~~~7).toNat = align8 s1.top.toNat :=
                      bv64_align8_toNat s1.top hal_lt64
                    have collapse_pre {m' : Mem 64} {Rextra : Mem 64 → Prop}
                        (hm' : (arCtxMem workBase s1 ⋆ array64 s1.aig aigArr ⋆
                          array (t := i32) s1.olit olit ⋆
                          region (workBase + s1.top) (avail - s1.top.toNat) ⋆
                          bytes aigPtr aigBytes ⋆ region workPtr padNat ⋆ Rextra) m') :
                        (bytes aigPtr aigBytes ⋆ region workPtr workLen.toNat ⋆ Rextra) m' := by
                      have hpre : (array64 s1.aig aigArr ⋆ array (t := i32) s1.olit olit ⋆
                          region (workBase + s1.top) (avail - s1.top.toNat) ⋆
                          (arCtxMem workBase s1 ⋆ bytes aigPtr aigBytes ⋆
                            region workPtr padNat ⋆ Rextra)) m' :=
                        sep_cast hm' (by ac_rfl)
                      have hcol := aigArraysPre_collapse (by omega)
                        hs1top' hs1tle hs1aig hs1ol' hpre
                      exact collapse_work (Rextra := Rextra) (sep_cast hcol (by ac_rfl))
                    refine head_wp_jnz rfl (fun _ => ?_) (fun hc => ?_)
                    · c0_hstraight
                      exact hQ 0#64 m1 (fun h => absurd h (by decide))
                        ⟨memLen, Nat.le_refl _, hinv_le,
                          sep_cast (collapse_pre (Rextra := Rvm ⋆ R) hm1)
                            (by dsimp only [Rvm]; ac_rfl)⟩
                    · have hd_le : align8 s1.top.toNat ≤ avail := by
                        dsimp only [Arg.val] at hc
                        simp only [BitVec.ult, decide_eq_false_iff_not, hav64, hd_eq] at hc
                        omega
                      clear hc
                      refine head_wp_jnz rfl (fun _ => ?_) (fun hc => ?_)
                      · c0_hstraight
                        exact hQ 0#64 m1 (fun h => absurd h (by decide))
                          ⟨memLen, Nat.le_refl _, hinv_le,
                            sep_cast (collapse_pre (Rextra := Rvm ⋆ R) hm1)
                              (by dsimp only [Rvm]; ac_rfl)⟩
                      · have hd32_le : align8 s1.top.toNat + 32 ≤ avail := by
                          dsimp only [Arg.val, lift2, liftCmp] at hc
                          have hsub : (BitVec.ofNat 64 avail - (s1.top + 7 &&& ~~~7)).toNat =
                              avail - align8 s1.top.toNat := by
                            rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
                              (by rw [hav64, hd_eq]; exact hd_le)), hav64, hd_eq]
                          have hsub_bv : BitVec.ofNat 64 avail - (s1.top + 7 &&& ~~~7) =
                              BitVec.ofNat 64 (avail - align8 s1.top.toNat) :=
                            BitVec.eq_of_toNat_eq (by
                              rw [hsub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
                          rw [hsub_bv] at hc
                          simp only [CmpOp.evalBits, BitVec.ult,
                            decide_eq_false_iff_not] at hc
                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
                            show (32 : BitVec 64).toNat = 32 from rfl] at hc
                          omega
                        clear hc
                        let dOff := align8 s1.top.toNat
                        let padTop := dOff - s1.top.toNat
                        have hdOff_bv : (s1.top + 7 &&& ~~~7) = BitVec.ofNat 64 dOff :=
                          BitVec.eq_of_toNat_eq (by
                            rw [hd_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)])
                        have hm1_sp : (region (workBase + BitVec.ofNat 64 dOff) 32 ⋆
                            (region (workBase + s1.top) padTop ⋆
                              region (workBase + BitVec.ofNat 64 (dOff + 32))
                                (avail - (dOff + 32)) ⋆
                              arCtxMem workBase s1 ⋆ array64 s1.aig aigArr ⋆
                              array (t := i32) s1.olit olit ⋆ bytes aigPtr aigBytes ⋆
                              region workPtr padNat ⋆ Rvm ⋆ R)) m1 := by
                          have h0 := hm1
                          have hge_top := align8_ge s1.top.toNat
                          rw [show avail - s1.top.toNat =
                                padTop + (32 + (avail - (dOff + 32))) by
                              dsimp only [padTop, dOff]; omega,
                            region_split (by dsimp only [padTop, dOff]; omega),
                            region_split (by dsimp only [padTop, dOff]; omega)] at h0
                          have htop_bv : s1.top = BitVec.ofNat 64 s1.top.toNat :=
                            BitVec.eq_of_toNat_eq
                              (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt s1.top.isLt])
                          have hsum1 : s1.top.toNat + padTop = dOff := by
                            dsimp only [padTop, dOff]; omega
                          have hsum2 : s1.top.toNat + (padTop + 32) = dOff + 32 := by
                            dsimp only [padTop, dOff]; omega
                          have ha1 : workBase + s1.top + BitVec.ofNat 64 padTop =
                              workBase + BitVec.ofNat 64 dOff := by
                            rw [htop_bv, addr_add_ofNat, hsum1]
                          have ha2 : workBase + BitVec.ofNat 64 dOff + BitVec.ofNat 64 32 =
                              workBase + BitVec.ofNat 64 (dOff + 32) := by
                            rw [addr_add_ofNat]
                          rw [ha1, ha2] at h0
                          exact sep_cast h0 (by ac_rfl)
                        let descPtr := workBase + BitVec.ofNat 64 dOff
                        obtain ⟨⟨a0, o0, m0, i0, a1, o1⟩, hm1_desc⟩ := sep_ex_l.mp
                          (sep_mono (P := region descPtr 32)
                            (P' := fun f => ∃ x : BitVec 64 × BitVec 64 × BitVec 32 ×
                                BitVec 32 × BitVec 32 × BitVec 32,
                              arAigDescMem descPtr x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1
                                x.2.2.2.2.2 f)
                            (fun _ hr =>
                              let ⟨a0, o0, m0, i0, a1, o1, hd⟩ := region32_to_arAigDescMem hr
                              ⟨(a0, o0, m0, i0, a1, o1), hd⟩) hm1_sp)
                        let Rrest : Mem 64 → Prop :=
                          region (workBase + s1.top) padTop ⋆
                            region (workBase + BitVec.ofNat 64 (dOff + 32))
                              (avail - (dOff + 32)) ⋆
                            array64 s1.aig aigArr ⋆ array (t := i32) s1.olit olit ⋆
                            bytes aigPtr aigBytes ⋆ region workPtr padNat ⋆ Rvm ⋆ R
                        have sep_swap12 {A B C : Mem 64 → Prop} {m : Mem 64}
                            (h : (A ⋆ (B ⋆ C)) m) : (B ⋆ (A ⋆ C)) m :=
                          sep_cast h (by rw [← sep_assoc, sep_comm A B, sep_assoc])
                        have hm1_d : (arCtxMem workBase s1 ⋆
                            (arAigDescMem descPtr a0 o0 m0 i0 a1 o1 ⋆ Rrest)) m1 :=
                          sep_cast hm1_desc (by dsimp only [Rrest]; ac_rfl)
                        clear hm1 hm1_top hm1_sp hm1_desc
                        rw [hdOff_bv]
                        c0_hstraight
                        have hm_s0 := sep_swap12 hm1_d
                        clear hm1_d
                        c0_hstraight
                        refine wp_load_of (load_olit (sep_swap12 hm)) ?_
                        refine head_wp_add rfl rfl ?_
                        refine wp_store_sep (store_desc_olit s1.olit hm) fun _ hm => ?_
                        refine head_wp_add rfl rfl ?_
                        refine wp_load_of (load_M (sep_swap12 hm)) ?_
                        refine head_wp_add rfl rfl ?_
                        refine wp_store_sep (store_desc_M s1.M hm) fun _ hm => ?_
                        refine head_wp_add rfl rfl ?_
                        refine wp_load_of (load_I (sep_swap12 hm)) ?_
                        refine head_wp_add rfl rfl ?_
                        refine wp_store_sep (store_desc_I s1.I hm) fun _ hm => ?_
                        refine head_wp_add rfl rfl ?_
                        refine wp_load_of (load_A (sep_swap12 hm)) ?_
                        refine head_wp_add rfl rfl ?_
                        refine wp_store_sep (store_desc_A s1.A hm) fun _ hm => ?_
                        refine head_wp_add rfl rfl ?_
                        refine wp_load_of (load_O (sep_swap12 hm)) ?_
                        refine head_wp_add rfl rfl ?_
                        refine wp_store_sep (store_desc_O s1.O hm) fun mDesc hm => ?_
                        c0_hstraight
                        dsimp only [Arg.val] at hm
                        have hsub32 :
                            BitVec.ofNat 64 avail - (BitVec.ofNat 64 dOff + (32 : BitVec 64)) =
                            BitVec.ofNat 64 (avail - (dOff + 32)) := by
                          apply BitVec.eq_of_toNat_eq
                          have hd32_bv :
                              (BitVec.ofNat 64 dOff + (32 : BitVec 64)).toNat = dOff + 32 := by
                            rw [BitVec.toNat_add, BitVec.toNat_ofNat,
                              show ((32 : BitVec 64)).toNat = 32 from rfl,
                              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
                          rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr
                              (by rw [hav64, hd32_bv]; exact hd32_le)),
                            hav64, hd32_bv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                        rw [hsub32]
                        have hAigArr : AigArraysRep g aigArr olit :=
                          ⟨hAigRep.aig_len, hAigRep.olit_len, hAigRep.ands_eq, hAigRep.olit_eq⟩
                        let restWork := workBase + BitVec.ofNat 64 (dOff + 32)
                        let restLen := BitVec.ofNat 64 (avail - (dOff + 32))
                        have hrest_ptr :
                            workBase + BitVec.ofNat 64 dOff + (32 : BitVec 64) = restWork := by
                          dsimp only [restWork]
                          rw [show ((32 : BitVec 64)) = BitVec.ofNat 64 32 from rfl,
                            BitVec.add_assoc, ← BitVec.ofNat_add]
                        have hrest_toNat : restLen.toNat = avail - (dOff + 32) := by
                          dsimp only [restLen]
                          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                        let Rinner : Mem 64 → Prop :=
                          region (workBase + s1.top) padTop ⋆ arCtxMem workBase s1 ⋆
                          bytes aigPtr aigBytes ⋆ region workPtr padNat ⋆ R
                        have hm1_inv : WasmMemInv true vmCtx memBase memLen memCap
                            (arAigDescMem descPtr s1.aig s1.olit s1.M s1.I s1.A s1.O ⋆
                              array64 s1.aig aigArr ⋆ array (t := i32) s1.olit olit ⋆
                              region restWork restLen.toNat ⋆ Rinner) mDesc := by
                          refine ⟨hinv_le, ?_⟩
                          rw [hrest_toNat]
                          dsimp only [Rvm, padR, Rinner, descPtr, restWork, Rrest, workBase]
                            at hm ⊢
                          exact sep_cast hm (by ac_rfl)
                        dsimp only [Arg.val]
                        apply wp_call_of_spec
                        refine hSolveAig (descPtr, vmCtx, fuel,
                            workBase + BitVec.ofNat 64 dOff + (32 : BitVec 64), restLen, ())
                            _ _ _
                          ⟨g, aigArr, olit, s1.aig, s1.olit, memBase, memLen, memCap,
                            s1.M, s1.I, s1.A, s1.O, Rinner,
                            hAigArr, hs1M, hs1I, hs1A, hs1O,
                            by rw [hrest_ptr]; exact hm1_inv,
                            fun ret m2 hret ⟨memLen', hle', hm2⟩ => ?_⟩
                        rw [hrest_ptr] at hm2
                        have hm2_col : WasmMemInv true vmCtx memBase memLen' memCap
                            (bytes aigPtr aigBytes ⋆ region workPtr workLen.toNat ⋆ R) m2 := by
                          have h0' : (arAigDescMem descPtr s1.aig s1.olit s1.M s1.I s1.A s1.O ⋆
                              (region (workBase + BitVec.ofNat 64 (dOff + 32))
                                (avail - (dOff + 32)) ⋆
                                (cell64 vmCtx memBase ⋆ cell64 (vmCtx + 8#64) memLen' ⋆
                                  cell64 (vmCtx + 16#64) memCap ⋆ region memBase memCap.toNat ⋆
                                  array64 s1.aig aigArr ⋆ array (t := i32) s1.olit olit ⋆
                                  region (workBase + s1.top) padTop ⋆ arCtxMem workBase s1 ⋆
                                  bytes aigPtr aigBytes ⋆ region workPtr padNat ⋆ R))) m2 := by
                            have h0 := hm2.2
                            rw [hrest_toNat] at h0
                            dsimp only [Rinner, restWork] at h0
                            exact sep_cast h0 (by ac_rfl)
                          exact arisca_bytes_collapse_post_solve hd32_le (align8_ge _) rfl
                            hs1top' hs1tle hs1aig hs1ol' (by omega) (by omega) hw_fit rfl
                            hwb_toNat hm2.1 h0'
                        exact hQ ret m2 (fun h20 => ⟨g, hParseG, hret h20⟩)
                          ⟨memLen', hle', hm2_col⟩
              · intro J hJ; c0_hsteps
                exact hJ 776 (0#64, ()) m ⟨by decide, rfl, zs0, hzs0,
                  fun k hk => by simp at hk, sep_cast hm_arr (by ac_rfl)⟩

/-! ## 2. Closed `ModuleOk` & Soundness Corollaries (`<= std3`) -/

private theorem ariscaModule_fns_names :
    ariscaModule.fns.map Fn.name = ariscaSpecTable.map SpecEntry.name := by
  rfl

private theorem wp_lift_of_moduleOk {Γ Γ' : T.Env} {M : Module} (hM : ModuleOk Γ M)
    (hΓ : T.Env.le Γ Γ') {fn : Fn} (hfn : fn ∈ M.fns) {xs : Tup Val fn.as} {m : Mem 64}
    {Q : Post fn.rs} {X : XPost} (hwp : Func.wp Γ fn.body xs m Q X) :
    Func.wp Γ' fn.body xs m Q X := by
  obtain ⟨pre, post, hsplit⟩ := List.append_of_mem hfn
  obtain ⟨hwf, hcalls, _⟩ := hM.fnsOk pre fn post hsplit
  exact wp_env_agree_of_callsOk
    (hwf Val (fun _ => Unit) Cont (fun _ => Unit) xs (Tup.units fn.as))
    hcalls (fun f as bs _ xs' m' P E h => hΓ f as bs xs' m' P E h) m hwp

private theorem pilotSpecTable_tail_mem :
    ∀ fn ∈ hostAriscaMod.fns,
      ∀ xs m Q X, pilotEnv fn.name fn.as fn.rs xs m Q X → Func.wp pilotEnv fn.body xs m Q X := by
  intro fn hfn xs m Q X hspec
  dsimp only [hostAriscaMod] at hfn
  rcases List.mem_append.mp hfn with h | h
  · have hmem : fn.name ∈ ariscaSpecTable.map SpecEntry.name := by
      rw [← ariscaModule_fns_names]
      exact List.mem_map_of_mem h
    have har : ariscaEnv fn.name fn.as fn.rs xs m Q X :=
      env_ofTable_append_of_mem_left pilotSpecTable_nodup hmem hspec
    obtain ⟨pre, post, hsp⟩ := List.append_of_mem h
    exact wp_lift_of_moduleOk ariscaModule_ok ariscaEnv_le_pilotEnv h
      ((ariscaModule_ok.fnsOk pre fn post hsp).2.2 xs m Q X har)
  · simp only [pilotFns, arisca_wasm_pilot_fns, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · have hnot : "arisca_solve_and_check_aig" ∉ ariscaSpecTable.map SpecEntry.name := by
        rw [← ariscaModule_fns_names]; decide
      have htail := env_ofTable_append_of_not_mem_left hnot hspec
      rcases htail with ⟨_, hwp⟩ | ⟨hne, _⟩
      · exact arisca_solve_and_check_aig_wp pilotEnv
          (pilotEnv_row_at 0 _) (pilotEnv_row_at 42 _) (pilotEnv_row_at 47 _) xs m Q X hwp
      · exact absurd ⟨rfl, rfl, rfl⟩ hne
    · have hnot : "arisca_solve_and_check_bytes" ∉ ariscaSpecTable.map SpecEntry.name := by
        rw [← ariscaModule_fns_names]; decide
      have htail := env_ofTable_append_of_not_mem_left hnot hspec
      rcases htail with ⟨⟨h1, _⟩, _⟩ | ⟨_, htail2⟩
      · exact absurd h1 (by decide)
      · rcases htail2 with ⟨_, hwp⟩ | ⟨hne, _⟩
        · exact arisca_solve_and_check_bytes_wp pilotEnv
            (pilotEnv_row_at 13 _) (pilotEnv_row_at 45 _) xs m Q X hwp
        · exact absurd ⟨rfl, rfl, rfl⟩ hne

/-- Closed `ModuleOk` for the 47-function `hostAriscaMod` against the 48-row `pilotEnv`. -/
theorem hostAriscaMod_ok : ModuleOk pilotEnv hostAriscaMod :=
  Module.moduleOk_of_checkAcyclic hostAriscaMod_checkAcyclic hostAriscaMod_wf
    pilotSpecTable_tail_mem

/-- Specialized miter soundness: a 2-output `SPEC_MITER` circuit with constant-false reference
output (`outs[1] = 0`) evaluates output literal `outs[0]` to `false` under every valuation. -/
theorem ariscaCircuitProp_two_outs_unsat {g : Aig}
    (hprop : ariscaCircuitProp 2#32 g) (h2 : g.outs.length = 2)
    (hzero : g.outs.getD 1 0 = 0) :
    ∀ ρ : Nat → Bool, g.litVal ρ (g.outs.getD 0 0) = false := by
  intro ρ
  simp only [ariscaCircuitProp, ↓reduceIte, h2] at hprop
  have heq := hprop.2.2.2 ρ
  rw [show g.outs.length / 2 = 1 by rw [h2]] at heq
  have hout0 : outSlice g ρ 0 1 = (g.litVal ρ (g.outs.getD 0 0)).toNat := by
    simp [outSlice, outSliceL]
  have hout1 : outSlice g ρ 1 1 = 0 := by
    have hz : g.litVal ρ (g.outs[1]?.getD 0) = false := by
      rw [← List.getD_eq_getElem?_getD, hzero]; simp [Aig.litVal, Aig.nodeVal_zero]
    simp [outSlice, outSliceL, hz]
  rw [hout0, hout1] at heq
  have hbit : ((g.litVal ρ (g.outs.getD 0 0)).toNat) % 2 = 0 := by
    have := congrArg BitVec.toNat heq
    simpa [BitVec.toNat_ofNat] using this
  cases hb : g.litVal ρ (g.outs.getD 0 0) with
  | false => rfl
  | true => rw [hb] at hbit; simp at hbit

private theorem outSliceL_append' (ag : Aig) (ρ : Nat → Bool) (off : Nat) (xs ys : List Nat) :
    outSliceL ag ρ off (xs ++ ys) = outSliceL ag ρ off xs + outSliceL ag ρ off ys := by
  induction xs with
  | nil => simp [outSliceL]
  | cons x xs ih => simp [outSliceL, ih, Nat.add_assoc]

private theorem outSlice_succ' (ag : Aig) (ρ : Nat → Bool) (off k : Nat) :
    outSlice ag ρ off (k + 1) =
      outSlice ag ρ off k + 2 ^ k * (ag.litVal ρ (ag.outs.getD (off + k) 0)).toNat := by
  simp only [outSlice, List.range_succ, outSliceL_append', outSliceL, Nat.add_zero]

/-- Bitblast miter soundness corollary: if `arisca_solve_and_check_aig` returns `20#64` on a
well-formed `Bitblast.Ref.Aig` with two `w`-bit output slices (`1 ≤ w ≤ 128`), their denoted
functions coincide under all valuations. -/
theorem bitblast_to_arisca_solve_and_check_sound
    {g : Bitblast.Ref.Aig} (hwf : g.Wf) {w : Nat} (_hw1 : 1 ≤ w) (_hw128 : w ≤ 128)
    {lsA lsB : List UInt32} {specA specB : (Nat → Bool) → BitVec w}
    (hA : ∀ σ, Bitblast.Ref.SliceDenotes g σ lsA (specA σ))
    (hB : ∀ σ, Bitblast.Ref.SliceDenotes g σ lsB (specB σ))
    (hprop : ariscaCircuitProp 2#32 (ariscaAigOfBitblast g (lsA ++ lsB))) :
    ∀ σ, specA σ = specB σ := by
  intro σ
  have hlenA : lsA.length = w := (hA σ).1
  have hlenB : lsB.length = w := (hB σ).1
  have houts_len : (ariscaAigOfBitblast g (lsA ++ lsB)).outs.length = 2 * w := by
    simp [ariscaAigOfBitblast, List.length_append, hlenA, hlenB]; omega
  simp only [ariscaCircuitProp, ↓reduceIte] at hprop
  let ρ : Nat → Bool := fun k => σ (k + 1)
  have heq := hprop.2.2.2 ρ
  rw [show (ariscaAigOfBitblast g (lsA ++ lsB)).outs.length / 2 = w by rw [houts_len]; omega] at heq
  have outSlice_eq_of_den {off : Nat} {ls : List UInt32} {spec : (Nat → Bool) → BitVec w}
      (hs : Bitblast.Ref.SliceDenotes g σ ls (spec σ))
      (hmatch : ∀ j < w, (lsA ++ lsB).getD (off + j) 0 = ls.getD j 0) :
      BitVec.ofNat w (outSlice (ariscaAigOfBitblast g (lsA ++ lsB)) ρ off w) = spec σ := by
    let ag := ariscaAigOfBitblast g (lsA ++ lsB)
    have hbits : ∀ k ≤ w, outSlice ag ρ off k = (spec σ).toNat % 2 ^ k := by
      intro k hk
      induction k with
      | zero => simp [outSlice, outSliceL, Nat.pow_zero, Nat.mod_one]
      | succ k ih =>
        have hk' : k < w := hk
        have ihk := ih (Nat.le_of_lt hk')
        rw [outSlice_succ', ihk]
        have hout : ag.outs.getD (off + k) 0 = (ls.getD k 0).toNat := by
          rw [← hmatch k hk']
          simp only [ag, ariscaAigOfBitblast, List.getD_eq_getElem?_getD, List.getElem?_map]
          cases (lsA ++ lsB)[off + k]? <;> rfl
        have hlit : ag.litVal ρ (ag.outs.getD (off + k) 0) = (spec σ).getLsbD k := by
          have hev := bitblast_to_arisca_evalLit g (lsA ++ lsB) hwf σ (ls.getD k 0)
          change ag.litVal ρ (ls.getD k 0).toNat = g.evalLit σ (ls.getD k 0) at hev
          rw [hout, hev, hs.2 k hk']
        have hdiv : (spec σ).toNat % 2 ^ (k + 1) =
            2 ^ k * (((spec σ).toNat / 2 ^ k) % 2) + (spec σ).toNat % 2 ^ k := by
          rw [Nat.pow_succ, Nat.mod_mul, Nat.add_comm]
        have hlsb : ((spec σ).getLsbD k).toNat = ((spec σ).toNat / 2 ^ k) % 2 := by
          simp only [BitVec.getLsbD, Nat.testBit_eq_decide_div_mod_eq]
          cases hdec : decide ((spec σ).toNat / 2 ^ k % 2 = 1) with
          | true => simp [of_decide_eq_true hdec]
          | false =>
            have h0 : (spec σ).toNat / 2 ^ k % 2 = 0 := by
              have hm := Nat.mod_two_eq_zero_or_one ((spec σ).toNat / 2 ^ k)
              have hne := of_decide_eq_false hdec
              omega
            simp [h0]
        rw [hlit, hdiv, hlsb, Nat.add_comm]
    have hmod : outSlice ag ρ off w = (spec σ).toNat := by
      rw [hbits w (Nat.le_refl w), Nat.mod_eq_of_lt (spec σ).isLt]
    rw [hmod]
    simp [BitVec.ofNat_toNat]
  rw [outSlice_eq_of_den (hA σ) (fun j hj => by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega : j < lsA.length),
        Nat.zero_add]),
    outSlice_eq_of_den (hB σ) (fun j hj => by
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega : lsA.length ≤ w + j), hlenA,
        show w + j - w = j by omega])] at heq
  exact heq

end

end LeanQbe.T.Examples.Arisca.WasmPilot
