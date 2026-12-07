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
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.MemLemmas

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

namespace LeanQbe.T.Examples.Vibesat.Sls.Proofs

open Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.Wasm
open LeanQbe.T.FC
open scoped LeanQbe.T.FC LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetAuto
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

/-! ## 0. Pure BitVec & Memory-Region Helpers -/

public theorem bv64_shl1_toNat (a : BitVec 64) (h : 2 * a.toNat < 2 ^ 64) :
    (a <<< 1#64).toNat = 2 * a.toNat := by
  have h1 : (a <<< 1#64).toNat = (a.toNat <<< 1) % 2 ^ 64 := by
    simp [BitVec.toNat_shiftLeft]
  rw [h1, Nat.shiftLeft_eq, show (2 : Nat) ^ 1 = 2 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bv64_shl2_toNat (a : BitVec 64) (h : 4 * a.toNat < 2 ^ 64) :
    (a <<< 2#64).toNat = 4 * a.toNat := by
  have h1 : (a <<< 2#64).toNat = (a.toNat <<< 2) % 2 ^ 64 := by
    simp [BitVec.toNat_shiftLeft]
  rw [h1, Nat.shiftLeft_eq, show (2 : Nat) ^ 2 = 4 from rfl, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem bv64_shr2_toNat (a : BitVec 64) :
    (a >>> 2#64).toNat = a.toNat / 4 := by
  have h1 : (a >>> 2#64).toNat = a.toNat >>> 2 := by
    simp [BitVec.toNat_ushiftRight]
  rw [h1, Nat.shiftRight_eq_div_pow]

private theorem bv64_and_not3_shift (a : BitVec 64) :
    a &&& ~~~3#64 = (a >>> (2 : Nat)) <<< (2 : Nat) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_not, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_ushiftRight, hi]
  by_cases h2 : i < 2
  · have ht0 : Nat.testBit 3 0 = true := rfl
    have ht1 : Nat.testBit 3 1 = true := rfl
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> simp [BitVec.getLsbD, ht0, ht1]
  · have hnot : (3#64 : BitVec 64).getLsbD i = false := by
      have hlt2 : 3 < 2 ^ i := by
        have := Nat.pow_le_pow_right (by decide : 1 ≤ 2) (by omega : 2 ≤ i); omega
      simp [BitVec.getLsbD, show (3#64 : BitVec 64).toNat = 3 from rfl,
        Nat.testBit_lt_two_pow hlt2]
    simp only [hnot, h2, decide_true, Bool.not_false, Bool.and_true, Bool.true_and, decide_false]
    congr 1; omega

private theorem bv64_and_not3_eq (a : BitVec 64) :
    (a &&& ~~~3#64).toNat = (a.toNat / 4) * 4 := by
  rw [bv64_and_not3_shift, BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight,
    Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, show (2 : Nat) ^ 2 = 4 from rfl,
    Nat.mod_eq_of_lt (by have := a.isLt; omega)]

private theorem bv64_and_not3_bounds (a : BitVec 64) (h : a.toNat + 3 < 2 ^ 64) :
    a.toNat ≤ ((a + 3#64) &&& ~~~3#64).toNat ∧
    ((a + 3#64) &&& ~~~3#64).toNat ≤ a.toNat + 3 := by
  rw [bv64_and_not3_eq]
  have h3 : (a + 3#64).toNat = a.toNat + 3 := by
    rw [BitVec.toNat_add, show (3#64 : BitVec 64).toNat = 3 from rfl, Nat.mod_eq_of_lt h]
  rw [h3]; omega

private theorem bv64_and_not7_bounds (a : BitVec 64) :
    a.toNat - 7 ≤ (a &&& ~~~7#64).toNat ∧ (a &&& ~~~7#64).toNat ≤ a.toNat := by
  rw [bv64_and_not7_eq]; omega

private theorem bv64_sw32_toNat (a : BitVec 32) :
    (BitVec.setWidth 64 a).toNat = a.toNat := by bv_omega

private theorem sls_vpBytes_eq (mv : BitVec 64) (hmv : mv.toNat ≤ 65536) :
    (((mv <<< 1#64) + mv + 3#64) &&& ~~~3#64).toNat =
      (2 * mv.toNat + mv.toNat + 3 &&& 18446744073709551612) := by
  have hnl : (mv <<< 1#64).toNat = 2 * mv.toNat := bv64_shl1_toNat mv (by omega)
  have hsum : ((mv <<< 1#64) + mv).toNat = 2 * mv.toNat + mv.toNat := by
    rw [BitVec.toNat_add, hnl, Nat.mod_eq_of_lt (by omega)]
  have h3 : ((mv <<< 1#64) + mv + 3#64).toNat = 2 * mv.toNat + mv.toNat + 3 := by
    rw [BitVec.toNat_add, hsum, show (3#64 : BitVec 64).toNat = 3 from rfl,
      Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_and, h3, show (~~~3#64 : BitVec 64).toNat = 18446744073709551612 from rfl]

private theorem sls_vpBytes_bounds (mv : BitVec 64) (hmv : mv.toNat ≤ 65536) :
    3 * mv.toNat ≤ (((mv <<< 1#64) + mv + 3#64) &&& ~~~3#64).toNat ∧
    (((mv <<< 1#64) + mv + 3#64) &&& ~~~3#64).toNat ≤ 3 * mv.toNat + 3 := by
  have hnl : (mv <<< 1#64).toNat = 2 * mv.toNat := bv64_shl1_toNat mv (by omega)
  have hsum : ((mv <<< 1#64) + mv).toNat = 3 * mv.toNat := by
    rw [BitVec.toNat_add, hnl, Nat.mod_eq_of_lt (by omega)]; omega
  have hb3 := bv64_and_not3_bounds ((mv <<< 1#64) + mv) (by omega)
  rwa [hsum] at hb3

private theorem sls_lim_props (mv memBytes : BitVec 64) (hmv : mv.toNat ≤ 65536)
    (hmb_lt : memBytes.toNat < 2 ^ 32)
    (hcls_lt : (16416 + (2 * mv.toNat + mv.toNat + 3 &&& 18446744073709551612)) + 8192 <
      memBytes.toNat) :
    let clsOff : BitVec 64 :=
      (16384#64 + 32#64) + (((mv <<< 1#64) + mv + 3#64) &&& ~~~3#64)
    let lim : BitVec 64 := (clsOff + ((memBytes - clsOff) >>> 2#64)) &&& ~~~7#64
    clsOff.toNat = 16416 + (2 * mv.toNat + mv.toNat + 3 &&& 18446744073709551612) ∧
    lim.toNat =
      (16416 + (2 * mv.toNat + mv.toNat + 3 &&& 18446744073709551612) +
        (2 ^ 64 - (16416 + (2 * mv.toNat + mv.toNat + 3 &&& 18446744073709551612)) +
          memBytes.toNat) % 2 ^ 64 / 4 &&& 18446744073709551608) ∧
    clsOff.toNat ≤ lim.toNat ∧ lim.toNat ≤ memBytes.toNat := by
  intro clsOff lim
  have hvp_eq := sls_vpBytes_eq mv hmv
  have hvp_b := sls_vpBytes_bounds mv hmv
  have hcls : clsOff.toNat = 16416 + (2 * mv.toNat + mv.toNat + 3 &&& 18446744073709551612) := by
    dsimp only [clsOff]
    rw [BitVec.toNat_add, show (16384#64 + 32#64 : BitVec 64).toNat = 16416 from rfl, hvp_eq,
      Nat.mod_eq_of_lt (by omega)]
  have hsub : (memBytes - clsOff).toNat = (2 ^ 64 - clsOff.toNat + memBytes.toNat) % 2 ^ 64 := by
    rw [BitVec.toNat_sub]
  have hsub_val : (2 ^ 64 - clsOff.toNat + memBytes.toNat) % 2 ^ 64 =
      memBytes.toNat - clsOff.toNat := by
    have h1 : 2 ^ 64 - clsOff.toNat + memBytes.toNat =
        (memBytes.toNat - clsOff.toNat) + 2 ^ 64 := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  have hshr : ((memBytes - clsOff) >>> 2#64).toNat =
      (2 ^ 64 - clsOff.toNat + memBytes.toNat) % 2 ^ 64 / 4 := by
    rw [bv64_shr2_toNat, hsub]
  have hadd : (clsOff + ((memBytes - clsOff) >>> 2#64)).toNat =
      clsOff.toNat + (2 ^ 64 - clsOff.toNat + memBytes.toNat) % 2 ^ 64 / 4 := by
    rw [BitVec.toNat_add, hshr, hsub_val, Nat.mod_eq_of_lt (by omega)]
  have hsym : lim.toNat =
      (16416 + (2 * mv.toNat + mv.toNat + 3 &&& 18446744073709551612) +
        (2 ^ 64 - (16416 + (2 * mv.toNat + mv.toNat + 3 &&& 18446744073709551612)) +
          memBytes.toNat) % 2 ^ 64 / 4 &&& 18446744073709551608) := by
    dsimp only [lim]
    rw [BitVec.toNat_and, hadd, hcls,
      show (~~~7#64 : BitVec 64).toNat = 18446744073709551608 from rfl]
  have hb7 := bv64_and_not7_bounds (clsOff + ((memBytes - clsOff) >>> 2#64))
  rw [hadd, hsub_val] at hb7
  exact ⟨hcls, hsym, by dsimp only [lim]; omega, by dsimp only [lim]; omega⟩

private theorem sls_wsz_le {off wsz : BitVec 32} {wlen : BitVec 64}
    (hwlen : wlen.toNat < 2 ^ 30) (hoff : off.toNat ≤ wlen.toNat)
    (hwsz : wsz.toNat ≤ (2 ^ 64 - off.toNat + wlen.toNat) % 2 ^ 64) :
    wsz.toNat ≤ wlen.toNat - off.toNat := by
  have h1 : 2 ^ 64 - off.toNat + wlen.toNat = (wlen.toNat - off.toNat) + 2 ^ 64 := by omega
  rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)] at hwsz
  exact hwsz

private theorem sls_need_props (pos : BitVec 64) (sz : BitVec 32)
    (hpos : pos.toNat < 2 ^ 32) (hsz : sz.toNat ≤ 128) :
    let need : BitVec 64 := (1#64 + BitVec.setWidth 64 sz) <<< 2#64
    need.toNat = 4 * (1 + sz.toNat) ∧ (pos + need).toNat = pos.toNat + 4 * (1 + sz.toNat) := by
  intro need
  have hsw := bv64_sw32_toNat sz
  have h1sz : (1#64 + BitVec.setWidth 64 sz).toNat = 1 + sz.toNat := by
    rw [BitVec.toNat_add, hsw]; simp only [BitVec.toNat_ofNat]; rw [Nat.mod_eq_of_lt (by omega)]
  have hneed : need.toNat = 4 * (1 + sz.toNat) := by
    dsimp only [need]; rw [bv64_shl2_toNat _ (by omega), h1sz]
  exact ⟨hneed, by rw [BitVec.toNat_add, hneed, Nat.mod_eq_of_lt (by omega)]⟩

private theorem sls_hoff_k (pos k : BitVec 64) (sz wlen : Nat)
    (hpos : pos.toNat + 4 * (1 + sz) ≤ wlen) (hwlen : wlen < 2 ^ 32) (hk : k.toNat < sz) :
    (pos + 4#64 + (k <<< 2#64)).toNat + 4 ≤ wlen := by
  have hshl := bv64_shl2_toNat k (by omega)
  rw [BitVec.toNat_add, BitVec.toNat_add, hshl]
  simp only [BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  omega

private theorem sls_arena_next_gt (ar : List (BitVec 32)) (alen : Nat) (cref : BitVec 64)
    (hnot : ¬ arenaNextOff ar alen (cref.toNat % 2 ^ 32) % 2 ^ 32 % 2 ^ 64 ≤ cref.toNat) :
    cref.toNat < (BitVec.setWidth 64
      (BitVec.ofNat 32 (arenaNextOff ar alen (BitVec.setWidth 32 cref).toNat))).toNat := by
  have h2 : (BitVec.setWidth 64
      (BitVec.ofNat 32 (arenaNextOff ar alen (BitVec.setWidth 32 cref).toNat))).toNat =
      arenaNextOff ar alen (cref.toNat % 2 ^ 32) % 2 ^ 32 := by
    rw [bv64_sw32_toNat, BitVec.toNat_ofNat, BitVec.toNat_setWidth]
  have h3 : arenaNextOff ar alen (cref.toNat % 2 ^ 32) % 2 ^ 32 % 2 ^ 64 =
      arenaNextOff ar alen (cref.toNat % 2 ^ 32) % 2 ^ 32 :=
    Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide))
  omega

private theorem sls_watch_range {off wsz : BitVec 32} {wlen : BitVec 64}
    (hwlen : wlen.toNat < 2 ^ 30) (hoff : off.toNat ≤ wlen.toNat)
    (hwsz : wsz.toNat ≤ (2 ^ 64 - off.toNat + wlen.toNat) % 2 ^ 64) :
    let offV : BitVec 64 := BitVec.setWidth 64 off
    let wszV : BitVec 64 := BitVec.setWidth 64 wsz
    offV.toNat = off.toNat ∧ wszV.toNat = wsz.toNat ∧
    offV.toNat ≤ wlen.toNat ∧ wszV.toNat ≤ wlen.toNat - offV.toNat ∧
    (offV + wszV).toNat = offV.toNat + wszV.toNat := by
  intro offV wszV
  have h1 := bv64_sw32_toNat off
  have h2 := bv64_sw32_toNat wsz
  have h3 := sls_wsz_le hwlen hoff hwsz
  dsimp only [offV, wszV]
  exact ⟨h1, h2, by omega, by omega, by rw [BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]⟩

private theorem sls_add3_le {a : BitVec 64} {n : Nat} (ha : a.toNat < 2 ^ 32)
    (h : (a.toNat + BitVec.toNat (3 : BitVec 64)) % 2 ^ 64 ≤ n) : a.toNat + 3 ≤ n := by
  have h3 : BitVec.toNat (3 : BitVec 64) = 3 := rfl
  rw [h3, Nat.mod_eq_of_lt (by omega)] at h; exact h

private theorem sls_add3_sz_le {a : BitVec 64} {sz : BitVec 32} {n : Nat}
    (ha : a.toNat < 2 ^ 32) (hsz : sz.toNat ≤ 128)
    (h : (a.toNat + BitVec.toNat (3 : BitVec 64) + sz.toNat) % 2 ^ 64 ≤ n) :
    a.toNat + 3 + sz.toNat ≤ n := by
  have h3 : BitVec.toNat (3 : BitVec 64) = 3 := rfl
  rw [h3, Nat.mod_eq_of_lt (by omega)] at h; omega

/-! ## 1. `vibesat_sls_export_vsl1` WP Proof -/

private abbrev SlsExpMem (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (memBase : BitVec 64) (wmem : List UInt8) (R : Mem 64 → Prop) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆
    array (t := i8) h.values vs.values ⋆
    array (t := i8) h.phases vs.phases ⋆
    array (t := i32) h.watch_vec vs.watch_vec ⋆
    array (t := i32) h.arena vs.arena ⋆
    array (t := i32) h.watch_stk vs.watch_stk ⋆
    bytes memBase wmem ⋆ R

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

private theorem sls_call_wr8 {Γ : Env} (hWr8 : Γ.Has "vg_wr8" vgWr8Spec)
    {hp memBase off : BitVec 64} {v : BitVec 32} {h : FullHdr} {vs : ArrVals}
    {w : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} {rt : List Ty}
    {Q : Post rt} {X : XPost} {args : Tup (Arg Val) [i64, i64, i32]}
    {k : Tup Val [] → Expr Val Cont rt}
    (hm : SlsExpMem hp h vs memBase w R m)
    (hargs : vals args = (memBase, off, v, ()) := by rfl)
    (hoff : off.toNat + 1 ≤ w.length) (hlen : w.length < 2 ^ 64)
    (hk : ∀ w' m', w'.length = w.length →
      SlsExpMem hp h vs memBase w' R m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call "vg_wr8" args k) m := by
  refine wp_call_of_spec _ _ (hargs ▸ hWr8 (memBase, off, v, ()) m _ X
    ⟨w, Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆ array (t := i8) h.phases vs.phases ⋆
        array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.arena vs.arena ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ R,
     hoff, hlen, by unfold SlsExpMem at hm; unfold wasmMemBytes; framecalc using hm, ?_⟩)
  intro w' m' hw' _ _ hm'
  exact hk w' m' hw' (by unfold SlsExpMem; unfold wasmMemBytes at hm'; framecalc using hm')

private theorem sls_call_wr16 {Γ : Env} (hWr16 : Γ.Has "vg_wr16" vgWr16Spec)
    {hp memBase off : BitVec 64} {v : BitVec 32} {h : FullHdr} {vs : ArrVals}
    {w : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} {rt : List Ty}
    {Q : Post rt} {X : XPost} {args : Tup (Arg Val) [i64, i64, i32]}
    {k : Tup Val [] → Expr Val Cont rt}
    (hm : SlsExpMem hp h vs memBase w R m)
    (hargs : vals args = (memBase, off, v, ()) := by rfl)
    (hoff : off.toNat + 2 ≤ w.length) (hlen : w.length < 2 ^ 64)
    (hk : ∀ w' m', w'.length = w.length →
      SlsExpMem hp h vs memBase w' R m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call "vg_wr16" args k) m := by
  refine wp_call_of_spec _ _ (hargs ▸ hWr16 (memBase, off, v, ()) m _ X
    ⟨w, Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆ array (t := i8) h.phases vs.phases ⋆
        array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.arena vs.arena ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ R,
     hoff, hlen, by unfold SlsExpMem at hm; unfold wasmMemBytes; framecalc using hm, ?_⟩)
  intro w' m' hw' _ _ hm'
  exact hk w' m' hw' (by unfold SlsExpMem; unfold wasmMemBytes at hm'; framecalc using hm')

private theorem sls_call_wr32 {Γ : Env} (hWr32 : Γ.Has "vg_wr32" vgWr32Spec)
    {hp memBase off : BitVec 64} {v : BitVec 32} {h : FullHdr} {vs : ArrVals}
    {w : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} {rt : List Ty}
    {Q : Post rt} {X : XPost} {args : Tup (Arg Val) [i64, i64, i32]}
    {k : Tup Val [] → Expr Val Cont rt}
    (hm : SlsExpMem hp h vs memBase w R m)
    (hargs : vals args = (memBase, off, v, ()) := by rfl)
    (hoff : off.toNat + 4 ≤ w.length) (hlen : w.length < 2 ^ 64)
    (hk : ∀ w' m', w'.length = w.length →
      SlsExpMem hp h vs memBase w' R m' → wp Γ Q X (k ()) m') :
    wp Γ Q X (Expr.call "vg_wr32" args k) m := by
  refine wp_call_of_spec _ _ (hargs ▸ hWr32 (memBase, off, v, ()) m _ X
    ⟨w, Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆ array (t := i8) h.phases vs.phases ⋆
        array (t := i32) h.watch_vec vs.watch_vec ⋆ array (t := i32) h.arena vs.arena ⋆
        array (t := i32) h.watch_stk vs.watch_stk ⋆ R,
     hoff, hlen, by unfold SlsExpMem at hm; unfold wasmMemBytes; framecalc using hm, ?_⟩)
  intro w' m' hw' _ _ hm'
  exact hk w' m' hw' (by unfold SlsExpMem; unfold wasmMemBytes at hm'; framecalc using hm')

private abbrev SlsLoopInv (hp : BitVec 64) (h : FullHdr) (vs : ArrVals)
    (memBase memBytes lim : BitVec 64) (R : Mem 64 → Prop)
    (pos : BitVec 64) (m : Mem 64) : Prop :=
  ∃ w, w.length = memBytes.toNat ∧ pos.toNat ≤ lim.toNat ∧ SlsExpMem hp h vs memBase w R m

private abbrev tup2 (st : BitVec 64 × BitVec 64) : Tup Val [i64, i64] := (st.1, st.2, ())
private abbrev tup3 (st : BitVec 64 × BitVec 64 × BitVec 64) : Tup Val [i64, i64, i64] :=
  (st.1, st.2.1, st.2.2, ())

private theorem sls_export_hdr_wr32 {Γ : Env} (hWr32 : Γ.Has "vg_wr32" vgWr32Spec)
    {hp memBase off : BitVec 64} {v : BitVec 32} {h : FullHdr} {vs : ArrVals}
    {w : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} {rt : List Ty}
    {Q : Post rt} {X : XPost} {args : Tup (Arg Val) [i64, i64, i32]}
    {k : Tup Val [] → Expr Val Cont rt}
    (hm : SlsExpMem hp h vs memBase w R m)
    (h16k : 16416 ≤ w.length) (hlt : w.length < 2 ^ 32)
    (hk : ∀ w' m', w'.length = w.length →
      SlsExpMem hp h vs memBase w' R m' → wp Γ Q X (k ()) m')
    (hoff : off.toNat + 4 ≤ 16416 := by bv_omega)
    (hargs : vals args = (memBase, off, v, ()) := by rfl) :
    wp Γ Q X (Expr.call "vg_wr32" args k) m :=
  sls_call_wr32 hWr32 hm hargs (by omega) (by omega) hk

private theorem sls_export_hdr_wr16 {Γ : Env} (hWr16 : Γ.Has "vg_wr16" vgWr16Spec)
    {hp memBase off : BitVec 64} {v : BitVec 32} {h : FullHdr} {vs : ArrVals}
    {w : List UInt8} {R : Mem 64 → Prop} {m : Mem 64} {rt : List Ty}
    {Q : Post rt} {X : XPost} {args : Tup (Arg Val) [i64, i64, i32]}
    {k : Tup Val [] → Expr Val Cont rt}
    (hm : SlsExpMem hp h vs memBase w R m)
    (h16k : 16416 ≤ w.length) (hlt : w.length < 2 ^ 32)
    (hk : ∀ w' m', w'.length = w.length →
      SlsExpMem hp h vs memBase w' R m' → wp Γ Q X (k ()) m')
    (hoff : off.toNat + 2 ≤ 16416 := by bv_omega)
    (hargs : vals args = (memBase, off, v, ()) := by rfl) :
    wp Γ Q X (Expr.call "vg_wr16" args k) m :=
  sls_call_wr16 hWr16 hm hargs (by omega) (by omega) hk

set_option maxHeartbeats 1200000 in
public theorem vibesat_sls_export_vsl1_wp (Γ : Env)
    (hArenaNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hWr32 : Γ.Has "vg_wr32" vgWr32Spec) (hWr16 : Γ.Has "vg_wr16" vgWr16Spec)
    (hWr8 : Γ.Has "vg_wr8" vgWr8Spec) :
    ∀ a m Q X, slsExportVsl1Spec a m Q X →
      Func.wp Γ vibesat_sls_export_vsl1_body a m Q X := by
  rintro ⟨hp, memBase, memBytes, ⟨⟩⟩ m Q X ⟨h, vs, wmem, R, hb, hlen, hwlen, hmb_lt, hm_raw, hQ⟩
  have hm0 : SlsExpMem hp h vs memBase wmem R m := slsExpMem_of_arrSet hm_raw; clear hm_raw
  obtain ⟨hvals_len, hph_len, hwvec_len, har_len, hwstk_len⟩ := slsExp_arrLens hlen
  have hArenaOk : ArenaOk h vs.arena :=
    ⟨hb.dense.arena_len_le, har_len,
     by have := hb.dense.arena_cap_lt; unfold dimacsBound at this; omega⟩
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
      have hmv_pos : 0 < h.cur_vars.toNat := by
        have : ¬ h.cur_vars = 0 := (by assumption); bv_omega
      have hmv_le64k : h.cur_vars.toNat ≤ 65536 := by
        have : ¬ BitVec.toNat (65536 : BitVec 64) < h.cur_vars.toNat := (by assumption)
        have : BitVec.toNat (65536 : BitVec 64) = 65536 := rfl; omega
      have hmv_le_max : h.cur_vars.toNat ≤ h.max_vars.toNat := by
        have : ¬ h.max_vars.toNat < h.cur_vars.toNat := (by assumption); omega
      let nlits : BitVec 64 := h.cur_vars <<< 1#64
      have hnlits := bv64_shl1_toNat h.cur_vars (by omega); change nlits.toNat = _ at hnlits
      let valsOff : BitVec 64 := 16384#64 + 32#64; have hvalsOff : valsOff.toNat = 16416 := rfl
      let vpBytes : BitVec 64 := (nlits + h.cur_vars + 3#64) &&& ~~~3#64
      have hvp_eq := sls_vpBytes_eq h.cur_vars hmv_le64k; change vpBytes.toNat = _ at hvp_eq
      have hvp_b := sls_vpBytes_bounds h.cur_vars hmv_le64k
      change 3 * h.cur_vars.toNat ≤ vpBytes.toNat ∧ vpBytes.toNat ≤ _ at hvp_b
      let clsOff : BitVec 64 := valsOff + vpBytes
      obtain ⟨hclsOff, hlim_sym, hlim_lo, hlim_hi⟩ :=
        sls_lim_props h.cur_vars memBytes hmv_le64k hmb_lt (by assumption)
      let lim : BitVec 64 := (clsOff + ((memBytes - clsOff) >>> 2#64)) &&& ~~~7#64
      change clsOff.toNat = _ at hclsOff; change lim.toNat = _ at hlim_sym
      change clsOff.toNat ≤ lim.toNat at hlim_lo; change lim.toNat ≤ memBytes.toNat at hlim_hi
      let Inv := SlsLoopInv hp h vs memBase memBytes lim R
      -- Loop 1: export `vals[0 ..< nlits)`
      refine wp_while_state (ts := [i64]) (fun vi : BitVec 64 => (vi, ()))
        (fun vi => 2 * h.cur_vars.toNat - vi.toNat)
        (fun vi m1 => ∃ w1, w1.length = memBytes.toNat ∧ vi.toNat ≤ 2 * h.cur_vars.toNat ∧
          SlsExpMem hp h vs memBase w1 R m1) ?_ ?_
      · intro _ _; sym => fsteps_nogrp; ftactic => exact ⟨wmem, hwlen, Nat.zero_le _, hm0⟩
      · rintro _ vi m1 ⟨w1, hw1, hvi_le, hm1⟩ _
        rw [Blocks.get]; sym =>
          fsteps_nogrp
          · ftactic =>
            have hvi_lt : vi.toNat < 2 * h.cur_vars.toNat := by assumption
            have hvi_vals : vi.toNat < vs.values.length := by omega
            have hoff_lt : (valsOff + vi).toNat + 1 ≤ w1.length := by
              rw [BitVec.toNat_add, hvalsOff, Nat.mod_eq_of_lt (by omega)]; omega
            refine sls_call_wr8 hWr8 hm1 rfl hoff_lt (by omega) fun w1' m1' hw1' hm1' => ?_
            sym =>
              fsteps_nogrp
              · ftactic => bv_omega
              · ftactic => exact ⟨w1', by omega, by bv_omega, hm1'⟩
          · ftactic =>
            -- Loop 2: export `ph[0 ..< mv)`
            refine wp_while_state (ts := [i64]) (fun pi : BitVec 64 => (pi, ()))
              (fun pi => h.cur_vars.toNat - pi.toNat)
              (fun pi m2 => ∃ w2, w2.length = memBytes.toNat ∧ pi.toNat ≤ h.cur_vars.toNat ∧
                SlsExpMem hp h vs memBase w2 R m2) ?_ ?_
            · intro J2 hJ2; sym => fsteps_nogrp; ftactic => exact ⟨w1, hw1, Nat.zero_le _, hm1⟩
            · rintro J2 pi m2 ⟨w2, hw2, hpi_le, hm2⟩ hJ2
              rw [Blocks.get]; sym =>
                fsteps_nogrp
                · ftactic =>
                  have hpi_lt : pi.toNat < h.cur_vars.toNat := by assumption
                  have hpi_ph : pi.toNat < vs.phases.length := by omega
                  have hoff_lt : (valsOff + nlits + pi).toNat + 1 ≤ w2.length := by
                    rw [BitVec.toNat_add, BitVec.toNat_add, hvalsOff, hnlits,
                      Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega
                  refine sls_call_wr8 hWr8 hm2 rfl hoff_lt (by omega) fun w2' m2' hw2' hm2' => ?_
                  sym =>
                    fsteps_nogrp
                    · ftactic => bv_omega
                    · ftactic => exact ⟨w2', by omega, by bv_omega, hm2'⟩
                · ftactic =>
                  -- Loop 3: export padding bytes `[nlits + mv ..< vp_bytes)`
                  have hpad0 : (nlits + h.cur_vars).toNat ≤ vpBytes.toNat := by
                    rw [BitVec.toNat_add, hnlits, Nat.mod_eq_of_lt (by omega)]; omega
                  refine wp_while_state (ts := [i64]) (fun padI : BitVec 64 => (padI, ()))
                    (fun padI => vpBytes.toNat - padI.toNat)
                    (fun padI m3 => ∃ w3, w3.length = memBytes.toNat ∧
                      padI.toNat ≤ vpBytes.toNat ∧ SlsExpMem hp h vs memBase w3 R m3) ?_ ?_
                  · intro J3 hJ3; sym => fsteps_nogrp; ftactic => exact ⟨w2, hw2, hpad0, hm2⟩
                  · rintro J3 padI m3 ⟨w3, hw3, hpad_le, hm3⟩ hJ3
                    rw [Blocks.get]; sym =>
                      fsteps_nogrp
                      · ftactic =>
                        have hpad_lt : padI.toNat < vpBytes.toNat := by
                          have : padI.toNat < (2 * h.cur_vars.toNat + h.cur_vars.toNat + 3 &&&
                            18446744073709551612) := by assumption
                          omega
                        have hoff_lt : (valsOff + padI).toNat + 1 ≤ w3.length := by
                          rw [BitVec.toNat_add, hvalsOff, Nat.mod_eq_of_lt (by omega)]; omega
                        refine sls_call_wr8 hWr8 hm3 rfl hoff_lt (by omega)
                          fun w3' m3' hw3' hm3' => ?_
                        sym =>
                          fsteps_nogrp
                          · ftactic => bv_omega
                          · ftactic => exact ⟨w3', by omega, by bv_omega, hm3'⟩
                      · ftactic =>
                        have harenalen_lt : h.arena_len.toNat < 2 ^ 30 := by
                          have h1 := hb.dense.arena_len_le; have h2 := hb.dense.arena_cap_lt
                          unfold dimacsBound at h2; omega
                        refine wp_join_state (ts := [i64, i64, i64]) tup3 (fun st => Inv st.1)
                          ?_ ?_
                        · rintro _ ⟨pos4, ncls4, cref4⟩ m4 ⟨w4, hw4, hpos4_le, hm4⟩
                          rw [Blocks.get]; sym => fsteps_nogrp; ftactic =>
                          -- Loop 5: export active binary watches
                          refine wp_while_state (ts := [i64, i64, i64]) tup3
                            (fun st => 2 * h.cur_vars.toNat - st.2.2.toNat)
                            (fun st m5 => st.2.2.toNat ≤ 2 * h.cur_vars.toNat ∧ Inv st.1 m5) ?_ ?_
                          · intro J5 hJ5; sym => fsteps_nogrp; ftactic =>
                            exact hJ5 (pos4, 0#64, 0#64) m4 ⟨Nat.zero_le _, w4, hw4, hpos4_le, hm4⟩
                          · rintro J5 ⟨pos5, nbins5, l0⟩ m5 ⟨hl0_le, w5, hw5, hpos5_le, hm5⟩ hJ5
                            rw [Blocks.get]; sym =>
                              fsteps_nogrp
                              · ftactic =>
                                have hl0_lt : l0.toNat < 2 * h.cur_vars.toNat := by assumption
                                have hl0_vals : l0.toNat < vs.values.length := by omega
                                refine wp_join_state (ts := [i64, i64]) tup2 (fun st => Inv st.1)
                                  ?_ ?_
                                · rintro _ ⟨pos5a, nbins5a⟩ m5a ⟨w5a, hw5a, hpos5a, hm5a⟩
                                  rw [Blocks.get]
                                  have hl01 : (l0 + 1#64).toNat = l0.toNat + 1 := by bv_omega
                                  sym => fsteps_nogrp; ftactic =>
                                  exact hJ5 (pos5a, nbins5a, l0 + 1#64) m5a
                                    (by dsimp only; rw [hl01]; omega)
                                    ⟨by dsimp only; rw [hl01]; omega, w5a, hw5a, hpos5a, hm5a⟩
                                · intro J5a hJ5a; sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                      have h2l0 := bv64_shl1_toNat l0 (by omega)
                                      have h2l0_lt : 2 * l0.toNat < vs.watch_vec.length := by omega
                                      have h2l0_1_lt : 2 * l0.toNat + 1 < vs.watch_vec.length :=
                                        by omega
                                      refine wp_join_state (ts := [i64, i64]) tup2
                                        (fun st => Inv st.1) ?_ ?_
                                      · rintro _ ⟨pos5j, nbins5j⟩ m5j h5j
                                        rw [Blocks.get]; exact hJ5a (pos5j, nbins5j) m5j h5j
                                      · intro J5j hJ5j
                                        have f5j := hJ5j (pos5, nbins5) m5 ⟨w5, hw5, hpos5_le, hm5⟩
                                        sym =>
                                          fsteps_nogrp
                                          · ftactic =>
                                            have hwcap_lt : h.wcap.toNat < 2 ^ 30 := by
                                              have := hb.dense.wcap_lt; unfold dimacsBound at this
                                              omega
                                            have hwlen_le := hb.dense.wlen_le
                                            let offV : BitVec 64 := BitVec.setWidth 64
                                              (vs.watch_vec[2 * l0.toNat]'h2l0_lt)
                                            let wszV : BitVec 64 := BitVec.setWidth 64
                                              (vs.watch_vec[2 * l0.toNat + 1]'h2l0_1_lt)
                                            obtain ⟨hoff_eq, hwsz_eq, hoff_le, hwsz_le, hend_eq⟩ :=
                                              sls_watch_range (off := vs.watch_vec[2 * l0.toNat]'
                                                h2l0_lt) (wsz := vs.watch_vec[2 * l0.toNat + 1]'
                                                h2l0_1_lt) (wlen := h.wlen) (by omega)
                                                (by assumption) (by assumption)
                                            change offV.toNat = _ at hoff_eq
                                            change wszV.toNat = _ at hwsz_eq
                                            change offV.toNat ≤ _ at hoff_le
                                            change wszV.toNat ≤ _ at hwsz_le
                                            change (offV + wszV).toNat = _ at hend_eq
                                            refine wp_while_state (ts := [i64, i64, i64]) tup3
                                              (fun st => offV.toNat + wszV.toNat + 1 - st.2.2.toNat)
                                              (fun st m5b =>
                                                st.2.2.toNat ≤ offV.toNat + wszV.toNat + 1 ∧
                                                Inv st.1 m5b) ?_ ?_
                                            · intro J5b hJ5b; sym => fsteps_nogrp; ftactic =>
                                              exact hJ5b (pos5, nbins5, offV) m5
                                                ⟨by dsimp only; omega, w5, hw5, hpos5_le, hm5⟩
                                            · rintro J5b ⟨p5b, nb5, p5⟩ m5b
                                                ⟨hp5_le, w5b, hw5b, hp5b, hm5b⟩ hJ5b
                                              rw [Blocks.get]; sym =>
                                                fsteps_nogrp
                                                · ftactic =>
                                                  have hp5_lt : p5.toNat < offV.toNat + wszV.toNat
                                                      := by
                                                    have : p5.toNat <
                                                        (vs.watch_vec[2 * l0.toNat]'h2l0_lt).toNat +
                                                        (vs.watch_vec[2 * l0.toNat + 1]'
                                                          h2l0_1_lt).toNat := by assumption
                                                    omega
                                                  have hp5_wstk : p5.toNat < vs.watch_stk.length :=
                                                    by omega
                                                  refine wp_join_state (ts := [i64, i64, i64]) tup3
                                                    (fun st m5c => p5.toNat < st.2.2.toNat ∧
                                                      st.2.2.toNat ≤ offV.toNat + wszV.toNat + 1 ∧
                                                      Inv st.1 m5c) ?_ ?_
                                                  · rintro _ ⟨p5c, nb5c, q5c⟩ m5c
                                                      ⟨hpgt, hple, w5c, hw5c, hp5c, hm5c⟩
                                                    rw [Blocks.get]; dsimp only at hp5c hpgt hple
                                                    exact hJ5b (p5c, nb5c, q5c) m5c
                                                      (by dsimp only; omega)
                                                      ⟨hple, w5c, hw5c, hp5c, hm5c⟩
                                                  · intro J5c hJ5c
                                                    have hp1 : (p5 + 1#64).toNat = p5.toNat + 1 :=
                                                      by bv_omega
                                                    have hp2 : (p5 + 2#64).toNat = p5.toNat + 2 :=
                                                      by bv_omega
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic =>
                                                        refine wp_join_state (ts := [i64, i64]) tup2
                                                          (fun st => Inv st.1) ?_ ?_
                                                        · rintro _ ⟨p5d, nb5d⟩ m5d h5d
                                                          rw [Blocks.get]
                                                          sym => fsteps_nogrp; ftactic =>
                                                          exact hJ5c (p5d, nb5d, p5 + 1#64) m5d
                                                            ⟨by dsimp only; rw [hp1]; omega,
                                                             by dsimp only; rw [hp1]; omega, h5d⟩
                                                        · intro J5d hJ5d
                                                          have f5d := hJ5d (p5b, nb5) m5b
                                                            ⟨w5b, hw5b, hp5b, hm5b⟩
                                                          sym =>
                                                            fsteps_nogrp
                                                            · ftactic =>
                                                              exact hretF w5b m5b hw5b hm5b
                                                            · ftactic =>
                                                              dsimp only at hp5b
                                                              have hp8 : (p5b + 8#64).toNat =
                                                                  p5b.toNat + 8 := by bv_omega
                                                              have hlim : p5b.toNat + 8 ≤
                                                                  lim.toNat := by
                                                                rw [hlim_sym]; bv_omega
                                                              refine sls_call_wr32 hWr32 hm5b
                                                                (off := p5b) rfl (by omega)
                                                                (by omega) fun _ _ hw5e hm5e => ?_
                                                              have hp4 : (p5b + 4#64).toNat =
                                                                  p5b.toNat + 4 := by bv_omega
                                                              sym => fsteps_nogrp; ftactic =>
                                                              refine sls_call_wr32 hWr32 hm5e
                                                                (off := p5b + 4#64) rfl (by omega)
                                                                (by omega) fun w5f m5f hw5f hm5f =>
                                                                  ?_
                                                              sym => fsteps_nogrp; ftactic =>
                                                              exact hJ5d (p5b + 8#64, nb5 + 1#64)
                                                                m5f ⟨w5f, by omega,
                                                                 by dsimp only; rw [hp8]; omega,
                                                                 hm5f⟩
                                                            · ftactic => exact f5d
                                                            · ftactic => exact f5d
                                                            · ftactic => exact f5d
                                                      · ftactic =>
                                                        exact hJ5c (p5b, nb5, p5 + 2#64) m5b
                                                          ⟨by dsimp only; rw [hp2]; omega,
                                                           by dsimp only; rw [hp2]; omega,
                                                           w5b, hw5b, hp5b, hm5b⟩
                                                · ftactic => exact hJ5j (p5b, nb5) m5b
                                                               ⟨w5b, hw5b, hp5b, hm5b⟩
                                          · ftactic => exact f5j
                                          · ftactic => exact f5j
                                    · ftactic => exact hJ5a (pos5, nbins5) m5
                                                   ⟨w5, hw5, hpos5_le, hm5⟩
                              · ftactic =>
                                -- Epilogue: 32B VSL1 header
                                refine wp_join0 (fun m5e => ∃ w5e, w5e.length = memBytes.toNat ∧
                                  SlsExpMem hp h vs memBase w5e R m5e) ?_ ?_
                                · rintro _ m5e ⟨w5e, hw5e, hm5e⟩
                                  rw [Blocks.get]; sym => fsteps_nogrp; ftactic =>
                                  have h16k : 16416 ≤ memBytes.toNat := by omega
                                  refine sls_export_hdr_wr32 hWr32 hm5e (off := 16384#64 + 0#64)
                                    (by omega) (by omega) fun _ _ _ hm => ?_
                                  sym => fsteps_nogrp; ftactic =>
                                  refine sls_export_hdr_wr16 hWr16 hm (off := 16384#64 + 4#64)
                                    (by omega) (by omega) fun _ _ _ hm => ?_
                                  sym => fsteps_nogrp; ftactic =>
                                  refine sls_export_hdr_wr16 hWr16 hm (off := 16384#64 + 6#64)
                                    (by omega) (by omega) fun _ _ _ hm => ?_
                                  sym => fsteps_nogrp; ftactic =>
                                  refine sls_export_hdr_wr32 hWr32 hm (off := 16384#64 + 8#64)
                                    (by omega) (by omega) fun _ _ _ hm => ?_
                                  sym => fsteps_nogrp; ftactic =>
                                  refine sls_export_hdr_wr32 hWr32 hm (off := 16384#64 + 12#64)
                                    (by omega) (by omega) fun _ _ _ hm => ?_
                                  sym => fsteps_nogrp; ftactic =>
                                  refine sls_export_hdr_wr32 hWr32 hm (off := 16384#64 + 16#64)
                                    (by omega) (by omega) fun _ _ _ hm => ?_
                                  sym => fsteps_nogrp; ftactic =>
                                  refine sls_export_hdr_wr32 hWr32 hm (off := 16384#64 + 20#64)
                                    (by omega) (by omega) fun _ _ _ hm => ?_
                                  sym => fsteps_nogrp; ftactic =>
                                  refine sls_export_hdr_wr32 hWr32 hm (off := 16384#64 + 24#64)
                                    (by omega) (by omega) fun _ _ _ hm => ?_
                                  sym => fsteps_nogrp; ftactic =>
                                  refine sls_export_hdr_wr32 hWr32 hm (off := 16384#64 + 28#64)
                                    (by omega) (by omega) fun wi mi hwi hmi => ?_
                                  sym =>
                                    fsteps_nogrp
                                    · ftactic => exact hretF wi mi (by omega) hmi
                                    · ftactic => exact hretF wi mi (by omega) hmi
                                    · ftactic => exact hQ true _ 4096#32 wi mi (by omega)
                                                   (slsExpMem_to_arrSet hmi)
                                · intro J5e hJ5e; sym =>
                                    fsteps_nogrp
                                    · ftactic => exact hretF w5 m5 hw5 hm5
                                    · ftactic => exact ⟨w5, hw5, hm5⟩
                                    · ftactic => exact ⟨w5, hw5, hm5⟩
                        · intro J4 hJ4
                          -- Loop 4: export active arena clauses
                          refine wp_while_state (ts := [i64, i64, i64]) tup3
                            (fun st => h.arena_len.toNat + 1 - st.2.2.toNat)
                            (fun st m4 => st.2.2.toNat < 2 ^ 32 ∧ Inv st.1 m4) ?_ ?_
                          · intro J4w hJ4w; sym => fsteps_nogrp; ftactic =>
                            exact hJ4w (clsOff, 0#64, 0#64) m3 ⟨by simp, w3, hw3, hlim_lo, hm3⟩
                          · rintro J4w ⟨pos4, ncls4, cref4⟩ m4 ⟨hcref4_32, w4, hw4, hpos4, hm4⟩ hJ4w
                            dsimp only at hcref4_32 hpos4
                            rw [Blocks.get]; sym =>
                              fsteps_nogrp
                              · ftactic =>
                                have hcref_le := sls_add3_le hcref4_32 (by assumption)
                                have har_le := hb.dense.arena_len_le
                                have hcref_ar : cref4.toNat < vs.arena.length := by omega
                                have hcref2_ar : cref4.toNat + 2 < vs.arena.length := by omega
                                sym => fsteps_nogrp; ftactic =>
                                refine wp_call_of_spec _ _
                                  (hArenaNext (hp, BitVec.setWidth 32 cref4, ()) m4 _ X
                                    ⟨h, vs.arena,
                                     array (t := i8) h.values vs.values ⋆
                                     array (t := i8) h.phases vs.phases ⋆
                                     array (t := i32) h.watch_vec vs.watch_vec ⋆
                                     array (t := i32) h.watch_stk vs.watch_stk ⋆
                                     bytes memBase w4 ⋆ R,
                                     hArenaOk, by framecalc using hm4, ?_⟩)
                                let nxt32 : BitVec 32 := BitVec.ofNat 32
                                  (arenaNextOff vs.arena h.arena_len.toNat
                                    (BitVec.setWidth 32 cref4).toNat)
                                let nxt64 : BitVec 64 := BitVec.setWidth 64 nxt32
                                have hnxt_lt32 : nxt64.toNat < 2 ^ 32 := by
                                  dsimp only [nxt64]; rw [bv64_sw32_toNat]; exact nxt32.isLt
                                sym => fsteps_nogrp; ftactic =>
                                refine wp_join_state (ts := [i64, i64]) tup2 (fun st => Inv st.1)
                                  ?_ ?_
                                · rintro _ ⟨pos4a, ncls4a⟩ m4a h4a
                                  rw [Blocks.get]; sym =>
                                    fsteps_nogrp
                                    · ftactic => exact hJ4 (pos4a, ncls4a, cref4) m4a h4a
                                    · ftactic =>
                                      have hgt : cref4.toNat < nxt64.toNat :=
                                        sls_arena_next_gt vs.arena h.arena_len.toNat
                                          cref4 (by assumption)
                                      exact hJ4w (pos4a, ncls4a, nxt64) m4a (by dsimp only; omega)
                                        ⟨hnxt_lt32, h4a⟩
                                · intro J4a hJ4a; sym =>
                                    fsteps_nogrp
                                    · ftactic =>
                                      let sz32 : BitVec 32 := vs.arena[cref4.toNat + 2]'hcref2_ar
                                      let sz64 : BitVec 64 := BitVec.setWidth 64 sz32
                                      have hsz_le128 : sz32.toNat ≤ 128 := by
                                        have : sz32.toNat ≤ BitVec.toNat (128 : BitVec 32) :=
                                          (by assumption)
                                        have : BitVec.toNat (128 : BitVec 32) = 128 := rfl; omega
                                      have hc3sz_le :=
                                        sls_add3_sz_le hcref4_32 hsz_le128 (by assumption)
                                      refine wp_join_state (ts := [.bool, i64])
                                        (fun st : Bool × BitVec 64 => (st.1, st.2, ()))
                                        (fun _ m4b => m4 = m4b) ?_ ?_
                                      · rintro _ ⟨satB, jFin⟩ m4b rfl
                                        rw [Blocks.get]
                                        refine wp_join_state (ts := [i64, i64]) tup2
                                          (fun st => Inv st.1) ?_ ?_
                                        · rintro _ ⟨pos4g, ncls4g⟩ m4g h4g
                                          rw [Blocks.get]; exact hJ4a (pos4g, ncls4g) m4g h4g
                                        · intro J4g hJ4g; sym =>
                                            fsteps_nogrp
                                            · ftactic => exact hJ4g (pos4, ncls4) m4
                                                           ⟨w4, hw4, hpos4, hm4⟩
                                            · ftactic => exact hretF w4 m4 hw4 hm4
                                            · ftactic =>
                                              let need : BitVec 64 := (1#64 + sz64) <<< 2#64
                                              obtain ⟨hneed, hpos_need⟩ :=
                                                sls_need_props pos4 sz32 (by omega) hsz_le128
                                              change (pos4 + need).toNat = _ at hpos_need
                                              have hpn_le :
                                                  pos4.toNat + 4 * (1 + sz32.toNat) ≤ lim.toNat :=
                                                by rw [hlim_sym]; bv_omega
                                              refine sls_call_wr32 hWr32 hm4 (off := pos4) rfl
                                                (by omega) (by omega) fun w4c m4c hw4c hm4c => ?_
                                              sym => fsteps_nogrp; ftactic =>
                                              refine wp_while_state (ts := [i64])
                                                (fun k4 : BitVec 64 => (k4, ()))
                                                (fun k4 => sz32.toNat - k4.toNat)
                                                (fun k4 m4k => ∃ w4k, w4k.length = memBytes.toNat ∧
                                                  k4.toNat ≤ sz32.toNat ∧
                                                  SlsExpMem hp h vs memBase w4k R m4k) ?_ ?_
                                              · intro _ _; sym => fsteps_nogrp; ftactic =>
                                                exact ⟨w4c, by omega, Nat.zero_le _, hm4c⟩
                                              · rintro _ k4 m4k ⟨w4k, hw4k, hk4_le, hm4k⟩ _
                                                rw [Blocks.get]; sym =>
                                                  fsteps_nogrp
                                                  · ftactic =>
                                                    have hk4_lt : k4.toNat < sz32.toNat := by
                                                      dsimp only [sz32]; omega
                                                    have hk4_ar : cref4.toNat + 3 + k4.toNat <
                                                        vs.arena.length := by omega
                                                    have hoff_k := sls_hoff_k pos4 k4 sz32.toNat
                                                      w4k.length (by omega) (by omega) hk4_lt
                                                    sym => fsteps_nogrp; ftactic =>
                                                    refine sls_call_wr32 hWr32 hm4k
                                                      (off := pos4 + 4#64 + (k4 <<< 2#64)) rfl
                                                      hoff_k (by omega) fun w4k' m4k' hw4k' hm4k' =>
                                                        ?_
                                                    sym =>
                                                      fsteps_nogrp
                                                      · ftactic => bv_omega
                                                      · ftactic => exact ⟨w4k', by omega,
                                                                     by bv_omega, hm4k'⟩
                                                  · ftactic =>
                                                    exact hJ4g (pos4 + need, ncls4 + 1#64) m4k
                                                      ⟨w4k, hw4k, by dsimp only; omega, hm4k⟩
                                      · intro J4j hJ4j
                                        refine wp_while_state_pure (ts := [i64])
                                          (fun j4 : BitVec 64 => (j4, ()))
                                          (fun j4 => sz32.toNat - j4.toNat)
                                          (fun j4 => j4.toNat ≤ sz32.toNat) ?_ ?_
                                        · intro _ _; sym => fsteps_nogrp; ftactic =>
                                          exact Nat.zero_le _
                                        · rintro _ j4 hj4_le _
                                          rw [Blocks.get]; sym =>
                                            fsteps_nogrp
                                            · ftactic => exact hJ4j (true, j4) m4 rfl
                                            · ftactic => exact hJ4j (true, j4) m4 rfl
                                            · ftactic => dsimp only [sz32] at *; bv_omega
                                            · ftactic => dsimp only [sz32] at *; bv_omega
                                            · ftactic => exact hJ4j (false, j4) m4 rfl
                                    · ftactic => exact hJ4a (pos4, ncls4) m4 ⟨w4, hw4, hpos4, hm4⟩
                                    · ftactic => exact hJ4a (pos4, ncls4) m4 ⟨w4, hw4, hpos4, hm4⟩
                                    · ftactic => exact hJ4a (pos4, ncls4) m4 ⟨w4, hw4, hpos4, hm4⟩
                                    · ftactic => exact hJ4a (pos4, ncls4) m4 ⟨w4, hw4, hpos4, hm4⟩
                              · ftactic => exact hJ4 (pos4, ncls4, cref4) m4 ⟨w4, hw4, hpos4, hm4⟩

end LeanQbe.T.Examples.Vibesat.Sls.Proofs
