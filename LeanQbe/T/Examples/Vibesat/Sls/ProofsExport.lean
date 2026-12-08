/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.Bytes
public import LeanQbe.T.Examples.Vibesat.Sls.Src
public import LeanQbe.T.Examples.Vibesat.Sls.Spec
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_wr8
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_wr16
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_wr32
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# FrameCalc WP Proof for `vibesat_sls_export_vsl1` (`Vibesat.Sls.ProofsExport`)

Proves (`<= std3`, `0` sorry) `vibesat_sls_export_vsl1_wp`: read-only export of level-0 values,
saved phases, active arena clauses, and active binary watches into Wasm linear memory (`VSL1`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
set_option framecalc.fcall.v2 true

namespace LeanQbe.T.Examples.Vibesat.Sls.Proofs

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf LeanQbe.T.C0Grind
  LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Sls.Src
open LeanQbe.T.Examples.Vibesat.Sls.Spec
open Kraken.Bedrock2.Test

/-! ## 0. Compatibility Helper & Memory Footprint -/

public theorem bv64_shl1_toNat (a : BitVec 64) (h : 2 * a.toNat < 2 ^ 64) :
    (a <<< 1#64).toNat = 2 * a.toNat := by c0_grind

private abbrev SlsExpMem (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (memBase : BitVec 64) (wmem : List UInt8) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆ array (t := i8) h.phases vs.phases ⋆
    array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.arena vs.arena ⋆
    array (t := i32) h.watch_stk vs.watch_stk ⋆ bytes memBase wmem ⋆ R

fc_unfold SlsExpMem

private theorem slsExpMem_of_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {memBase : BitVec 64} {wmem : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (Eq (h.At hp) ⋆ ArrSet h slsExportArrs vs ⋆ bytes memBase wmem ⋆ R) m) :
    SlsExpMem hp h vs memBase wmem R m := by
  unfold SlsExpMem
  simp only [slsExportArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp] at hm
  framecalc using hm

private theorem slsExpMem_to_arrSet {hp : BitVec 64} {h : FullHdr} {vs : ArrVals}
    {memBase : BitVec 64} {wmem : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : SlsExpMem hp h vs memBase wmem R m) :
    (Eq (h.At hp) ⋆ ArrSet h slsExportArrs vs ⋆ bytes memBase wmem ⋆ R) m := by
  unfold SlsExpMem at hm
  simp only [slsExportArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp]
  framecalc using hm

private theorem slsExp_arrLens {h : FullHdr} {vs : ArrVals}
    (hlen : ArrLensOk h slsExportArrs vs) :
    vs.values.length = 2 * h.max_vars.toNat ∧
    vs.phases.length = h.max_vars.toNat ∧
    vs.watch_vec.length = 4 * h.max_vars.toNat ∧
    vs.arena.length = h.arena_cap.toNat ∧
    vs.watch_stk.length = h.wcap.toNat :=
  ⟨hlen .values (by decide), hlen .phases (by decide), hlen .watch_vec (by decide),
   hlen .arena (by decide), hlen .watch_stk (by decide)⟩

private abbrev SlsLoopInv (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (memBase memBytes lim : BitVec 64) (R : Mem 64 → Prop)
    (pos : BitVec 64) (m : Mem 64) : Prop :=
  ∃ w, w.length = memBytes.toNat ∧ pos.toNat ≤ lim.toNat ∧ SlsExpMem hp h vs memBase w R m

private theorem slsLoopInv_of {hp memBase memBytes lim pos : BitVec 64}
    {h : FullHdr} {vs : ArrVals} {w : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : SlsExpMem hp h vs memBase w R m) (hw : w.length = memBytes.toNat)
    (hp_le : pos.toNat ≤ lim.toNat) :
    SlsLoopInv hp h vs memBase memBytes lim R pos m :=
  ⟨w, hw, hp_le, hm⟩

/-! ## 1. Sub-Expression Split & Phase WP Proofs -/

private c0_subexpr! slsExpArenaSub from vibesat_sls_export_vsl1_body at
  [to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF, to_jnz, jnzF,
   to_group, body 0, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF, to_group, body 0, to_jnz, jnzF,
   to_group]

private c0_subexpr! slsExpBinsSub from slsExpArenaSub at [body 0]

private c0_subexpr! slsExpEpilogueSub from slsExpBinsSub at [to_group, body 0, to_jnz, jnzF]

private theorem sls_exp_epilogue_wp {Γ : Env}
    (hWr32 : Γ.Has "vg_wr32" vgWr32Spec) (hWr16 : Γ.Has "vg_wr16" vgWr16Spec)
    {hp memBase memBytes mv valsOff clsOff pos4 ncls4 pos5 nbins5 : BitVec 64}
    {h : FullHdr} {vs : ArrVals} {w5 : List UInt8} {R : Mem 64 → Prop} {m5 : Mem 64}
    {Q : Post [.bool, i32, i32]} {X : XPost}
    (hmb_lt : memBytes.toNat < 2 ^ 32)
    (h16k : 16416 ≤ memBytes.toNat)
    (hw5 : w5.length = memBytes.toNat)
    (hm5 : SlsExpMem hp h vs memBase w5 R m5)
    (hQ : ∀ (ok : Bool) (outOff maxFlips : BitVec 32) (wmem' : List UInt8) (m' : Mem 64),
      wmem'.length = memBytes.toNat →
        (Eq (h.At hp) ⋆ ArrSet h slsExportArrs vs ⋆ bytes memBase wmem' ⋆ R) m' →
        Q (ok, outOff, maxFlips, ()) m') :
    wp Γ Q X (slsExpEpilogueSub memBase memBytes mv valsOff clsOff pos4 ncls4 pos5 nbins5) m5 := by
  have hretF : ∀ (w' : List UInt8) (m' : Mem 64),
      SlsExpMem hp h vs memBase w' R m' → w'.length = memBytes.toNat →
      Q (false, 0#32, 0#32, ()) m' :=
    fun w' m' hm' hw' => hQ false 0#32 0#32 w' m' hw' (slsExpMem_to_arrSet hm')
  unfold slsExpEpilogueSub
  sym =>
    fjoin0! (fun m5e => ∃ w5e, w5e.length = memBytes.toNat ∧
      SlsExpMem hp h vs memBase w5e R m5e)
    · fsteps_nogrp; fcall! hWr32; fsteps_nogrp; fcall! hWr16; fsteps_nogrp; fcall! hWr16
      fsteps_nogrp; fcall! hWr32; fsteps_nogrp; fcall! hWr32; fsteps_nogrp; fcall! hWr32
      fsteps_nogrp; fcall! hWr32; fsteps_nogrp; fcall! hWr32; fsteps_nogrp; fcall! hWr32
      fsteps_nogrp
      · ftactic => exact hretF _ _ (by framecalc) (by omega)
      · ftactic => exact hretF _ _ (by framecalc) (by omega)
      · ftactic =>
          refine hQ true _ 4096#32 _ _ ?_ (slsExpMem_to_arrSet (by framecalc))
          omega
    · fsteps_nogrp
      · ftactic => exact hretF w5 m5 hm5 hw5
      · ftactic => exact ⟨w5, hw5, hm5⟩
      · ftactic => exact ⟨w5, hw5, hm5⟩

private theorem sls_exp_bins_wp {Γ : Env}
    (hWr32 : Γ.Has "vg_wr32" vgWr32Spec) (hWr16 : Γ.Has "vg_wr16" vgWr16Spec)
    {hp memBase memBytes valsOff clsOff lim pos4 ncls4 : BitVec 64}
    {h : FullHdr} {vs : ArrVals} {w4 : List UInt8} {R : Mem 64 → Prop} {m4 : Mem 64}
    {Q : Post [.bool, i32, i32]} {X : XPost}
    (hb : SearchHdrBounds h)
    (hlen : ArrLensOk h slsExportArrs vs)
    (hmb_lt : memBytes.toNat < 2 ^ 32)
    (hmv_le64k : h.cur_vars.toNat ≤ 65536)
    (hmv_le_max : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (h16k : 16416 ≤ memBytes.toNat)
    (hlim_hi : lim.toNat ≤ memBytes.toNat)
    (hw4 : w4.length = memBytes.toNat)
    (hpos4_le : pos4.toNat ≤ lim.toNat)
    (hm4 : SlsExpMem hp h vs memBase w4 R m4)
    (hQ : ∀ (ok : Bool) (outOff maxFlips : BitVec 32) (wmem' : List UInt8) (m' : Mem 64),
      wmem'.length = memBytes.toNat →
        (Eq (h.At hp) ⋆ ArrSet h slsExportArrs vs ⋆ bytes memBase wmem' ⋆ R) m' →
        Q (ok, outOff, maxFlips, ()) m') :
    wp Γ Q X
      (slsExpBinsSub hp memBase memBytes h.cur_vars (h.cur_vars <<< 1#64) valsOff clsOff lim
        h.values pos4 ncls4) m4 := by
  obtain ⟨hvals_len, _hph_len, hwvec_len, _har_len, hwstk_len⟩ := slsExp_arrLens hlen
  have hnlits : (h.cur_vars <<< 1#64).toNat = 2 * h.cur_vars.toNat := by c0_grind
  have hwcap_lt : h.wcap.toNat < 2 ^ 30 := by
    have := hb.dense.wcap_lt; unfold dimacsBound at this; omega
  have hwlen_le := hb.dense.wlen_le
  have hretF : ∀ (w' : List UInt8) (m' : Mem 64),
      SlsExpMem hp h vs memBase w' R m' → w'.length = memBytes.toNat →
      Q (false, 0#32, 0#32, ()) m' :=
    fun w' m' hm' hw' => hQ false 0#32 0#32 w' m' hw' (slsExpMem_to_arrSet hm')
  let Inv := SlsLoopInv hp h vs memBase memBytes lim R
  unfold slsExpBinsSub
  sym =>
    fsteps_nogrp
    floop_inv
      (inv := fun (pos5, _nbins5, l0, ()) m5 => l0.toNat ≤ 2 * h.cur_vars.toNat ∧ Inv pos5 m5)
      (μ := fun (_, _, l0, ()) => 2 * h.cur_vars.toNat - l0.toNat)
    · fsteps_nogrp
      · ftactic => exact ⟨Nat.zero_le _, w4, hw4, hpos4_le, hm4⟩
    · fsteps_nogrp
      · fjoin! (fun (pos5a, _nbins5a, ()) m5a => Inv pos5a m5a)
        · fsteps_nogrp
          · ftactic => c0_grind
          · ftactic => exact ⟨by c0_grind, slsLoopInv_of (by framecalc) (by omega) (by c0_grind)⟩
        · fsteps_nogrp
          · ftactic =>
              have h2l0_lt : 2 * l0.toNat < vs.watch_vec.length := by c0_grind
              have h2l0_1_lt : 2 * l0.toNat + 1 < vs.watch_vec.length := by c0_grind
            fsteps_nogrp
            fjoin! (fun (pos5j, _nbins5j, ()) m5j => Inv pos5j m5j)
            · ftactic => exact slsLoopInv_of (by framecalc) (by omega) (by c0_grind)
            · fsteps_nogrp
              · ftactic =>
                  let offV : BitVec 64 := BitVec.setWidth 64 (vs.watch_vec[2 * l0.toNat]'h2l0_lt)
                  let wszV : BitVec 64 :=
                    BitVec.setWidth 64 (vs.watch_vec[2 * l0.toNat + 1]'h2l0_1_lt)
                  have hend_le : offV.toNat + wszV.toNat ≤ h.wlen.toNat := by
                    dsimp only [offV, wszV]; c0_grind
                floop_inv
                  (inv := fun (p5b, _nb5, p5, ()) m5b =>
                    p5.toNat ≤ offV.toNat + wszV.toNat + 1 ∧ Inv p5b m5b)
                  (μ := fun (_, _, p5, ()) => offV.toNat + wszV.toNat + 1 - p5.toNat)
                · fsteps_nogrp
                  · ftactic =>
                      exact ⟨by dsimp only [offV]; c0_grind,
                        slsLoopInv_of (by framecalc) (by omega) (by c0_grind)⟩
                · fsteps_nogrp
                  · ftactic =>
                      have hp5_lt : p5.toNat < offV.toNat + wszV.toNat := by
                        dsimp only [offV, wszV]; c0_grind
                      have hp5_wstk : p5.toNat < vs.watch_stk.length := by omega
                    fsteps_nogrp
                    fjoin! (fun (p5c, _nb5c, q5c, ()) m5c =>
                      p5.toNat < q5c.toNat ∧
                        q5c.toNat ≤ offV.toNat + wszV.toNat + 1 ∧ Inv p5c m5c)
                    · ftactic => omega
                    · ftactic =>
                        exact ⟨by omega, slsLoopInv_of (by framecalc) (by omega) (by c0_grind)⟩
                    · fsteps_nogrp
                      · fjoin! (fun (p5d, _nb5d, ()) m5d => Inv p5d m5d)
                        · fsteps_nogrp
                          · ftactic =>
                              exact ⟨by c0_grind, by c0_grind,
                                slsLoopInv_of (by framecalc) (by omega) (by c0_grind)⟩
                        · fsteps_nogrp
                          · ftactic => exact hretF _ _ (by framecalc) (by omega)
                          · fcall! hWr32
                            fsteps_nogrp
                            fcall! hWr32
                            fsteps_nogrp
                            · ftactic =>
                                exact slsLoopInv_of (by framecalc) (by omega) (by c0_grind)
                          · ftactic =>
                              exact slsLoopInv_of (by framecalc) (by omega) (by c0_grind)
                          · ftactic =>
                              exact slsLoopInv_of (by framecalc) (by omega) (by c0_grind)
                          · ftactic =>
                              exact slsLoopInv_of (by framecalc) (by omega) (by c0_grind)
                      · ftactic =>
                          exact ⟨by c0_grind, by c0_grind,
                            slsLoopInv_of (by framecalc) (by omega) (by c0_grind)⟩
                  · ftactic => exact slsLoopInv_of (by framecalc) (by omega) (by c0_grind)
              · ftactic => exact slsLoopInv_of (by framecalc) (by omega) (by c0_grind)
              · ftactic => exact slsLoopInv_of (by framecalc) (by omega) (by c0_grind)
          · ftactic => exact slsLoopInv_of (by framecalc) (by omega) (by c0_grind)
      · ftactic =>
          exact sls_exp_epilogue_wp hWr32 hWr16 hmb_lt h16k (hm5 := by framecalc) (by omega) hQ

private theorem sls_exp_arena_wp {Γ : Env}
    (hArenaNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hWr32 : Γ.Has "vg_wr32" vgWr32Spec) (hWr16 : Γ.Has "vg_wr16" vgWr16Spec)
    {hp memBase memBytes valsOff clsOff lim : BitVec 64}
    {h : FullHdr} {vs : ArrVals} {w3 : List UInt8} {R : Mem 64 → Prop} {m3 : Mem 64}
    {Q : Post [.bool, i32, i32]} {X : XPost}
    (hb : SearchHdrBounds h)
    (hlen : ArrLensOk h slsExportArrs vs)
    (hmb_lt : memBytes.toNat < 2 ^ 32)
    (hmv_le64k : h.cur_vars.toNat ≤ 65536)
    (hmv_le_max : h.cur_vars.toNat ≤ h.max_vars.toNat)
    (h16k : 16416 ≤ memBytes.toNat)
    (hlim_lo : clsOff.toNat ≤ lim.toNat)
    (hlim_hi : lim.toNat ≤ memBytes.toNat)
    (hw3 : w3.length = memBytes.toNat)
    (hm3 : SlsExpMem hp h vs memBase w3 R m3)
    (hQ : ∀ (ok : Bool) (outOff maxFlips : BitVec 32) (wmem' : List UInt8) (m' : Mem 64),
      wmem'.length = memBytes.toNat →
        (Eq (h.At hp) ⋆ ArrSet h slsExportArrs vs ⋆ bytes memBase wmem' ⋆ R) m' →
        Q (ok, outOff, maxFlips, ()) m') :
    wp Γ Q X
      (slsExpArenaSub hp memBase memBytes h.cur_vars (h.cur_vars <<< 1#64) valsOff clsOff lim
        h.values h.arena h.arena_len) m3 := by
  obtain ⟨hvals_len, _hph_len, _hwvec_len, har_len, _hwstk_len⟩ := slsExp_arrLens hlen
  have hnlits : (h.cur_vars <<< 1#64).toNat = 2 * h.cur_vars.toNat := by c0_grind
  have hArenaOk : ArenaOk h vs.arena :=
    ⟨hb.dense.arena_len_le, har_len,
     by have := hb.dense.arena_cap_lt; unfold dimacsBound at this; omega⟩
  have harenalen_lt : h.arena_len.toNat < 2 ^ 30 := by
    have h1 := hb.dense.arena_len_le; have h2 := hb.dense.arena_cap_lt
    unfold dimacsBound at h2; omega
  have har_le := hb.dense.arena_len_le
  have hretF : ∀ (w' : List UInt8) (m' : Mem 64),
      SlsExpMem hp h vs memBase w' R m' → w'.length = memBytes.toNat →
      Q (false, 0#32, 0#32, ()) m' :=
    fun w' m' hm' hw' => hQ false 0#32 0#32 w' m' hw' (slsExpMem_to_arrSet hm')
  let Inv := SlsLoopInv hp h vs memBase memBytes lim R
  unfold slsExpArenaSub
  sym =>
    fjoin! (fun (pos4, _ncls4, _cref4, ()) m4 => Inv pos4 m4)
    · ftactic =>
        exact sls_exp_bins_wp hWr32 hWr16 hb hlen hmb_lt hmv_le64k hmv_le_max h16k hlim_hi
          (hm4 := by framecalc) (by omega) (by c0_grind) hQ
    · floop_inv
        (inv := fun (pos4, _ncls4, cref4, ()) m4 => cref4.toNat < 2 ^ 32 ∧ Inv pos4 m4)
        (μ := fun (_, _, cref4, ()) => h.arena_len.toNat + 1 - cref4.toNat)
      · fsteps_nogrp
        · ftactic => exact ⟨by decide, w3, hw3, hlim_lo, hm3⟩
      · fsteps_nogrp
        · ftactic =>
            have hcref_le : cref4.toNat + 3 ≤ h.arena_len.toNat := by c0_grind
            have hcref_ar : cref4.toNat < vs.arena.length := by omega
            have hcref2_ar : cref4.toNat + 2 < vs.arena.length := by omega
          fsteps_nogrp
          fcall! hArenaNext
          fsteps_nogrp
          fjoin! (fun (pos4a, _ncls4a, ()) m4a => Inv pos4a m4a)
          · fsteps_nogrp
            · ftactic => exact slsLoopInv_of (by framecalc) (by omega) (by c0_grind)
            · ftactic => c0_grind
            · ftactic =>
                exact ⟨by c0_grind, slsLoopInv_of (by framecalc) (by omega) (by c0_grind)⟩
          · fsteps_nogrp
            · ftactic =>
                let sz32 : BitVec 32 := vs.arena[cref4.toNat + 2]'hcref2_ar
                have hsz_le128 : sz32.toNat ≤ 128 := by dsimp only [sz32]; c0_grind
                have hc3sz_le : cref4.toNat + 3 + sz32.toNat ≤ h.arena_len.toNat := by
                  dsimp only [sz32]; c0_grind
              fjoin_same
              · fjoin! (fun (pos4g, _ncls4g, ()) m4g => Inv pos4g m4g)
                · ftactic => exact slsLoopInv_of (by framecalc) (by omega) (by c0_grind)
                · fsteps_nogrp
                  · ftactic => exact slsLoopInv_of (by framecalc) (by omega) (by c0_grind)
                  · ftactic => exact hretF _ _ (by framecalc) (by omega)
                  · ftactic =>
                      have hpn_le : pos4.toNat + 4 * (1 + sz32.toNat) ≤ lim.toNat := by
                        dsimp only [sz32] at *; c0_grind
                    fcall! hWr32
                    fsteps_nogrp
                    floop_inv
                      (inv := fun (k4, ()) m4k => ∃ w4k, w4k.length = memBytes.toNat ∧
                        k4.toNat ≤ sz32.toNat ∧ SlsExpMem hp h vs memBase w4k R m4k)
                      (μ := fun (k4, ()) => sz32.toNat - k4.toNat)
                    · fsteps_nogrp
                      · ftactic =>
                          refine ⟨_, ?_, Nat.zero_le _, by framecalc⟩
                          omega
                    · fsteps_nogrp
                      · ftactic =>
                          have hk4_lt : k4.toNat < sz32.toNat := by dsimp only [sz32]; c0_grind
                          have hk4_ar : cref4.toNat + 3 + k4.toNat < vs.arena.length := by omega
                          have hoff_k : (pos4 + 4#64 + (k4 <<< 2#64)).toNat + 4 ≤ memBytes.toNat :=
                            by c0_grind
                        fsteps_nogrp
                        fcall! hWr32
                        fsteps_nogrp
                        · ftactic => dsimp only [sz32] at *; c0_grind
                        · ftactic =>
                            refine ⟨_, ?_, by c0_grind, by framecalc⟩
                            omega
                      · ftactic =>
                          exact slsLoopInv_of (by framecalc) (by omega)
                            (by dsimp only [sz32] at *; c0_grind)
              · floop_inv
                  (inv := fun (j4, ()) => j4.toNat ≤ sz32.toNat)
                  (μ := fun (j4, ()) => sz32.toNat - j4.toNat)
                · fsteps_nogrp
                  · ftactic => exact Nat.zero_le _
                · fsteps_nogrp
                  · ftactic => dsimp only [sz32] at *; c0_grind
                  · ftactic => dsimp only [sz32] at *; c0_grind
            · ftactic => exact slsLoopInv_of (by framecalc) (by omega) (by c0_grind)
            · ftactic => exact slsLoopInv_of (by framecalc) (by omega) (by c0_grind)
            · ftactic => exact slsLoopInv_of (by framecalc) (by omega) (by c0_grind)
            · ftactic => exact slsLoopInv_of (by framecalc) (by omega) (by c0_grind)
        · ftactic => exact slsLoopInv_of (by framecalc) (by omega) (by c0_grind)

public theorem vibesat_sls_export_vsl1_wp (Γ : Env)
    (hArenaNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hWr32 : Γ.Has "vg_wr32" vgWr32Spec) (hWr16 : Γ.Has "vg_wr16" vgWr16Spec)
    (hWr8 : Γ.Has "vg_wr8" vgWr8Spec) :
    ∀ a m Q X, slsExportVsl1Spec a m Q X →
      Func.wp Γ vibesat_sls_export_vsl1_body a m Q X := by
  rintro ⟨hp, memBase, memBytes, ⟨⟩⟩ m Q X ⟨h, vs, wmem, R, hb, hlen, hwlen, hmb_lt, hm_raw, hQ⟩
  have hm0 : SlsExpMem hp h vs memBase wmem R m := slsExpMem_of_arrSet hm_raw; clear hm_raw
  obtain ⟨hvals_len, hph_len, _hwvec_len, _har_len, _hwstk_len⟩ := slsExp_arrLens hlen
  have hretF : ∀ (w' : List UInt8) (m' : Mem 64), w'.length = memBytes.toNat →
      SlsExpMem hp h vs memBase w' R m' → Q (false, 0#32, 0#32, ()) m' :=
    fun w' m' hw' hm' => hQ false 0#32 0#32 w' m' hw' (slsExpMem_to_arrSet hm')
  unfold Func.wp vibesat_sls_export_vsl1_body
  sym =>
    fsteps_nogrp
    · ftactic => exact hretF wmem m hwlen hm0
    · ftactic => exact hretF wmem m hwlen hm0
    · ftactic => exact hretF wmem m hwlen hm0
    · ftactic => exact hretF wmem m hwlen hm0
    · ftactic =>
        have hmv_pos : 0 < h.cur_vars.toNat := by c0_grind
        have hmv_le64k : h.cur_vars.toNat ≤ 65536 := by c0_grind
        have hmv_le_max : h.cur_vars.toNat ≤ h.max_vars.toNat := by c0_grind
        let nlits : BitVec 64 := h.cur_vars <<< 1#64
        let valsOff : BitVec 64 := 16384#64 + 32#64
        let vpBytes : BitVec 64 := (nlits + h.cur_vars + 3#64) &&& ~~~3#64
        let clsOff : BitVec 64 := valsOff + vpBytes
        let lim : BitVec 64 := (clsOff + ((memBytes - clsOff) >>> 2#64)) &&& ~~~7#64
        have hvp_b : 3 * h.cur_vars.toNat ≤ vpBytes.toNat ∧
            vpBytes.toNat ≤ 3 * h.cur_vars.toNat + 3 := by
          dsimp only [vpBytes, nlits]; c0_grind
        have hclsOff : clsOff.toNat = 16416 + vpBytes.toNat := by
          dsimp only [clsOff, valsOff]; c0_grind
        have hcls_lt : clsOff.toNat + 8192 < memBytes.toNat := by
          dsimp only [clsOff, valsOff, vpBytes, nlits]; c0_grind
        have hlim_b : clsOff.toNat ≤ lim.toNat ∧ lim.toNat ≤ memBytes.toNat := by
          dsimp only [lim]; c0_grind
      floop_inv
        (inv := fun (vi, ()) m1 => ∃ w1, w1.length = memBytes.toNat ∧
          vi.toNat ≤ 2 * h.cur_vars.toNat ∧ SlsExpMem hp h vs memBase w1 R m1)
        (μ := fun (vi, ()) => 2 * h.cur_vars.toNat - vi.toNat)
      · fsteps_nogrp
        · ftactic => exact ⟨wmem, hwlen, Nat.zero_le _, hm0⟩
      · fsteps_nogrp
        · ftactic =>
            have hvi_lt : vi.toNat < 2 * h.cur_vars.toNat := by c0_grind
            have hoff1 : (valsOff + vi).toNat + 1 ≤ memBytes.toNat := by
              dsimp only [valsOff]; c0_grind
          fsteps_nogrp
          fcall! hWr8
          fsteps_nogrp
          · ftactic => c0_grind
          · ftactic =>
              refine ⟨_, ?_, by c0_grind, by framecalc⟩
              omega
        · floop_inv
            (inv := fun (pi, ()) m2 => ∃ w2, w2.length = memBytes.toNat ∧
              pi.toNat ≤ h.cur_vars.toNat ∧ SlsExpMem hp h vs memBase w2 R m2)
            (μ := fun (pi, ()) => h.cur_vars.toNat - pi.toNat)
          · fsteps_nogrp
            · ftactic =>
                refine ⟨_, ?_, Nat.zero_le _, by framecalc⟩
                omega
          · fsteps_nogrp
            · ftactic =>
                have hpi_lt : pi.toNat < h.cur_vars.toNat := by c0_grind
                have hoff2 : (valsOff + nlits + pi).toNat + 1 ≤ memBytes.toNat := by
                  dsimp only [valsOff, nlits]; c0_grind
              fsteps_nogrp
              fcall! hWr8
              fsteps_nogrp
              · ftactic => c0_grind
              · ftactic =>
                  refine ⟨_, ?_, by c0_grind, by framecalc⟩
                  omega
            · floop_inv
                (inv := fun (padI, ()) m3 => ∃ w3, w3.length = memBytes.toNat ∧
                  padI.toNat ≤ vpBytes.toNat ∧ SlsExpMem hp h vs memBase w3 R m3)
                (μ := fun (padI, ()) => vpBytes.toNat - padI.toNat)
              · fsteps_nogrp
                · ftactic =>
                    refine ⟨_, ?_, by c0_grind, by framecalc⟩
                    omega
              · fsteps_nogrp
                · ftactic =>
                    have hpad_lt : padI.toNat < vpBytes.toNat := by
                      dsimp only [vpBytes, nlits]; c0_grind
                    have hoff3 : (valsOff + padI).toNat + 1 ≤ memBytes.toNat := by
                      dsimp only [valsOff]; c0_grind
                  fcall! hWr8
                  fsteps_nogrp
                  · ftactic => c0_grind
                  · ftactic =>
                      refine ⟨_, ?_, by c0_grind, by framecalc⟩
                      omega
                · ftactic =>
                    exact sls_exp_arena_wp hArenaNext hWr32 hWr16 hb hlen hmb_lt hmv_le64k
                      hmv_le_max (by c0_grind) (by c0_grind) (by c0_grind)
                      (hm3 := by framecalc) (by omega) hQ

end LeanQbe.T.Examples.Vibesat.Sls.Proofs
