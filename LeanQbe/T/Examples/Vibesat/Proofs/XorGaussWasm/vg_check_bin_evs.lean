/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
public import LeanQbe.T.Examples.Kissat.Spec.Watch
public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.Basic
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ProofPrelude
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr

/-!
# WP Soundness Proof for `vg_check_bin_evs` (`Vibesat.Proofs.XorGaussWasm.vg_check_bin_evs`)

Verifies `Part1.vg_check_bin_evs_body` against `Spec.XorGaussWasm.vgCheckBinEvsSpec`.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.canonAddr true
set_option framecalc.normIdx true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open scoped LeanQbe.T.FC LeanQbe.T.FC.Wnf
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Watch
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Proofs
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm

private theorem mul_add_le {c a b : Nat} (h : a < b) : c * a + c ≤ c * b :=
  Nat.mul_succ c a ▸ Nat.mul_le_mul_left c h

private theorem off_add_le {off k sz cap wlen : Nat} (hcap : off + cap ≤ wlen)
    (hks : k + sz ≤ cap) : off + k + sz ≤ wlen :=
  Nat.le_trans (Nat.add_assoc off k sz ▸ Nat.add_le_add_left hks off) hcap

private theorem base_rec_lt {baseOff b nBase gmOff j : Nat}
    (hb : b < nBase) (hBnd : baseOff + 32 * nBase ≤ gmOff) (hj : j < 32) :
    baseOff + 32 * b + j < gmOff :=
  Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _)
    (Nat.le_trans (Nat.add_assoc _ _ _ ▸ Nat.add_le_add_left (mul_add_le hb) baseOff) hBnd)

private theorem bv32_shl1_or1 {v : BitVec 32} (hv : v.toNat < 2 ^ 31) :
    ((v <<< (1 : Nat)) ||| 1#32).toNat = 2 * v.toNat + 1 := by
  have hv63 : (v.setWidth 64).toNat < 2 ^ 63 := by
    rw [bv_sw64_nat]; exact Nat.lt_trans hv (by decide)
  have h64 := Common.bv64_shl1_or1_toNat hv63
  rw [BitVec.toNat_or, Common.bv64_shl1_nat_toNat
    (Nat.mul_lt_mul_of_pos_left hv63 (by decide)), bv_sw64_nat] at h64
  rw [BitVec.toNat_or, Common.bv32_shl1_nat_toNat (Nat.mul_lt_mul_of_pos_left hv (by decide))]
  exact h64

private theorem bv64_setWidth32_eq_ofNat (b : BitVec 32) :
    BitVec.setWidth 64 b = BitVec.ofNat 64 b.toNat :=
  BitVec.eq_of_toNat_eq (by
    rw [bv_sw64_nat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_trans b.isLt (by decide))])

private theorem bv64_ofNat_add_toNat {n k : Nat} (h : n + k < 2 ^ 64) :
    (BitVec.ofNat 64 n + BitVec.ofNat 64 k).toNat = n + k := by
  rw [← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]

private theorem ofNat64_off_le {off k sz cap wlen : Nat} (hcap : off + cap ≤ wlen)
    (hw : wlen < 2 ^ 64) (hks : k + sz ≤ cap) :
    (BitVec.ofNat 64 off + BitVec.ofNat 64 k).toNat + sz ≤ wlen := by
  have hk := off_add_le hcap hks
  rw [bv64_ofNat_add_toNat (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ sz) hk) hw)]
  exact hk

private theorem bv64_recAddr_eq (outOff : BitVec 64) (b : BitVec 32) :
    outOff + 32 + BitVec.setWidth 64 b * 32 =
      BitVec.ofNat 64 (outOff.toNat + 32 + 32 * b.toNat) := by
  have ho : outOff = BitVec.ofNat 64 outOff.toNat := (bv64_ofNat_toNat_id outOff).symm
  have hb : BitVec.setWidth 64 b = BitVec.ofNat 64 b.toNat := bv64_setWidth32_eq_ofNat b
  calc outOff + 32 + BitVec.setWidth 64 b * 32
      = BitVec.ofNat 64 outOff.toNat + BitVec.ofNat 64 32 +
          BitVec.ofNat 64 b.toNat * BitVec.ofNat 64 32 := by rw [← ho, ← hb]; rfl
    _ = BitVec.ofNat 64 (outOff.toNat + 32 + 32 * b.toNat) := by
          rw [← BitVec.ofNat_add, ← BitVec.ofNat_mul, ← BitVec.ofNat_add, Nat.mul_comm]

private theorem bv64_bevAddr_eq (outOff : BitVec 64) (nBase nCev : BitVec 32) (e : Nat) :
    ((outOff + 32 + BitVec.setWidth 64 nBase * 32) + BitVec.setWidth 64 nCev * 12) +
        BitVec.ofNat 64 e * 16 =
      BitVec.ofNat 64
        (outOff.toNat + 32 + 32 * nBase.toNat + 12 * nCev.toNat + 16 * e) := by
  rw [bv64_recAddr_eq, bv64_setWidth32_eq_ofNat,
    show (12 : BitVec 64) = BitVec.ofNat 64 12 from rfl,
    show (16 : BitVec 64) = BitVec.ofNat 64 16 from rfl,
    ← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, ← BitVec.ofNat_add,
    Nat.mul_comm nCev.toNat 12, Nat.mul_comm e 16]

private theorem xorMaskClause_k2 {v0 v1 mask : Nat} (hmask : mask < 4) :
    xorMaskClause [v0, v1] mask = [2 * v0 + mask % 2, 2 * v1 + (mask / 2) % 2] := by
  match mask, hmask with
  | 0, _ | 1, _ | 2, _ | 3, _ => rfl
  | _ + 4, h => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 4 _))

private theorem vg_bin_ev_sound {curVars : Nat} {vals : List (BitVec 8)}
    {F_cur : List (List Nat)} {wmem0 wmem : List UInt8}
    {baseOff gmOff nBase b0 mask : Nat} {l0 l1 : BitVec 32}
    (hBaseBnd : baseOff + 32 * nBase ≤ gmOff) (hGmBnd : gmOff + 4 * nBase ≤ wmem.length)
    (hpre : ∀ i < gmOff, wmem[i]? = wmem0[i]?)
    (hWf : ∀ b < nBase, BaseRecWf wmem0 baseOff curVars vals b)
    (hSound : GotMaskSound wmem baseOff gmOff nBase F_cur)
    (hb0 : b0 < nBase) (hmask : mask < 4) (hknd2 : baseRecKind wmem baseOff b0 = 2)
    (hpop : (swarPopcnt32 (BitVec.ofNat 32 mask) &&& 1#32).toNat =
      (baseRecRhs wmem baseOff b0).toNat ^^^ 1)
    (hl0 : l0 = (rdU32At wmem (baseOff + 32 * b0 + 12) <<< 1) |||
      (BitVec.ofNat 32 mask &&& 1#32))
    (hl1 : l1 = (rdU32At wmem (baseOff + 32 * b0 + 16) <<< 1) |||
      ((BitVec.ofNat 32 mask >>> 1) &&& 1#32))
    (hCurVars : curVars < 2 ^ 30)
    (hEnt : (cnfOfClauses F_cur).EntailsClause (cnfClause [l0.toNat, l1.toNat])) :
    GotMaskSound
      (wrU32Bytes wmem (gmOff + 4 * b0)
        (rdU32At wmem (gmOff + 4 * b0) ||| (1#32 <<< BitVec.ofNat 32 mask)))
      baseOff gmOff nBase F_cur := by
  have hkLe5 : ∀ b < nBase, baseRecKind wmem baseOff b = 2 ∨ baseRecKind wmem baseOff b = 3 →
      baseRecK wmem baseOff b ≤ 5 := fun b hb _ => by
    obtain ⟨_, hkE, _, _⟩ :=
      baseRec_congr (fun _ hj => hpre _ (base_rec_lt hb hBaseBnd hj)) (baseRecWf_k_le5 (hWf b hb))
    exact hkE ▸ baseRecWf_k_le5 (hWf b hb)
  have hwf0 := baseRecWf_congr (fun _ hj => hpre _ (base_rec_lt hb0 hBaseBnd hj)) (hWf b0 hb0)
  dsimp only [BaseRecWf] at hwf0
  rw [hknd2, ite_eq_right (by decide)] at hwf0
  have hk2 : baseRecK wmem baseOff b0 = 2 :=
    hwf0.2.1.elim And.right (fun h => absurd h.1 (by decide))
  let v0 := rdU32At wmem (baseOff + 32 * b0 + 12)
  let v1 := rdU32At wmem (baseOff + 32 * b0 + 16)
  have hvars : baseRecVars wmem baseOff b0 = [v0.toNat, v1.toNat] := by
    dsimp only [baseRecVars]
    change List.map _ (List.range (baseRecK wmem baseOff b0)) = _
    rw [hk2]; exact congrArg (fun x => [v0.toNat, (rdU32At wmem x).toNat]) (Nat.add_assoc _ 12 4)
  have hv0Lt : v0.toNat < 2 ^ 31 :=
    Nat.lt_trans (hwf0.2.2.2 v0.toNat (hvars ▸ List.mem_cons_self)).1
      (Nat.lt_trans hCurVars (by decide))
  have hv1Lt : v1.toNat < 2 ^ 31 :=
    Nat.lt_trans (hwf0.2.2.2 v1.toNat (hvars ▸ List.mem_cons_of_mem _ List.mem_cons_self)).1
      (Nat.lt_trans hCurVars (by decide))
  have hl0n : l0.toNat = 2 * v0.toNat + mask % 2 := by
    rw [hl0]
    match mask, hmask with
    | 0, _ | 2, _ =>
      rw [show BitVec.ofNat 32 _ &&& 1#32 = 0#32 from rfl, BitVec.or_zero]
      exact Common.bv32_shl1_nat_toNat (Nat.mul_lt_mul_of_pos_left hv0Lt (by decide))
    | 1, _ | 3, _ => exact bv32_shl1_or1 hv0Lt
    | _ + 4, h => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 4 _))
  have hl1n : l1.toNat = 2 * v1.toNat + (mask / 2) % 2 := by
    rw [hl1]
    match mask, hmask with
    | 0, _ | 1, _ =>
      rw [show (BitVec.ofNat 32 _ >>> 1) &&& 1#32 = 0#32 from rfl, BitVec.or_zero]
      exact Common.bv32_shl1_nat_toNat (Nat.mul_lt_mul_of_pos_left hv1Lt (by decide))
    | 2, _ | 3, _ => exact bv32_shl1_or1 hv1Lt
    | _ + 4, h => exact absurd h (Nat.not_lt.mpr (Nat.le_add_left 4 _))
  have hEnt' : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (xorMaskClause (baseRecVars wmem baseOff b0) mask)) := by
    rw [hvars, xorMaskClause_k2 hmask, ← hl0n, ← hl1n]; exact hEnt
  exact got_mask_sound_set hb0 hBaseBnd hGmBnd hkLe5 hSound (Or.inl hknd2)
    (by rw [hk2]; exact hmask) hpop hEnt'

private def BinEvPrepMem (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) : Mem 64 → Prop :=
  SearchPrepMem hp h ext vs

private c0_subexpr! vgBinEvInnerSub from Part1.vg_check_bin_evs_body at
  [after_call "vg_rd32" 3, to_loop, body 0, letSkip 1, jnzT,
   after_call "vg_rd32", after_call "vg_rd16", after_call "vg_rd32" 2,
   to_jnz 2, jnzF, to_call "vg_rd8"]

private noncomputable def vgBinEvInnerK := vgBinEvInnerSub

private c0_subexpr_slice! vgBinEvEntrySlice from Part1.vg_check_bin_evs_body at []
  cut [kInner at [after_call "vg_rd32" 3, to_loop, body 0, letSkip 1, jnzT,
         after_call "vg_rd32", after_call "vg_rd16", after_call "vg_rd32" 2,
         to_jnz 2, jnzF, to_call "vg_rd8"]]

private theorem vg_bin_ev_rec_wp {Γ : Env}
    (hRd32 : Γ.Has "vg_rd32" vgRd32Spec)
    (hRd8 : Γ.Has "vg_rd8" vgRd8Spec)
    (hPop : Γ.Has "vg_popcnt32" vgPopcnt32Spec)
    (hBin : Γ.Has "kissat_has_binary" hasBinarySpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp memBase outOff gotMaskAddr e64 : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {wmem0 wmem : List UInt8} {gmOff nBase : Nat}
    {R : Mem 64 → Prop} {ml : Mem 64}
    {bBv maskBv l0 l1 : BitVec 32}
    {jLoop : Cont [i64]} {Q : Post [Ty.bool]} {X : XPost}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (hcurVars_lt : h.cur_vars.toNat < 2 ^ 30)
    (hwlen' : wmem.length = wmem0.length) (hw64' : wmem.length < 2 ^ 64)
    (hGm : gotMaskAddr = memBase + BitVec.ofNat 64 gmOff)
    (hBaseBnd : outOff.toNat + 32 + 32 * nBase ≤ gmOff)
    (hGmBndW : gmOff + 4 * nBase ≤ wmem.length)
    (hpre : ∀ i < gmOff, wmem[i]? = wmem0[i]?)
    (hWf : ∀ b < nBase, BaseRecWf wmem0 (outOff.toNat + 32) h.cur_vars.toNat vs.values b)
    (hSound' : GotMaskSound wmem (outOff.toNat + 32) gmOff nBase F_cur)
    (hb : bBv.toNat < nBase) (hmask4 : maskBv.toNat < 4)
    (hm' : (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) ml)
    (hFail : Q (false, ()) ml)
    (hAfter : ∀ (wmem' : List UInt8) (m' : Mem 64),
        wmem'.length = wmem0.length →
        (∀ i < gmOff, wmem'[i]? = wmem0[i]?) →
        (∀ i, gmOff + 4 * nBase ≤ i → wmem'[i]? = wmem[i]?) →
        GotMaskSound wmem' (outOff.toNat + 32) gmOff nBase F_cur →
        (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem' ⋆ R) m' →
        jLoop (e64 + 1#64, ()) m') :
    wp Γ Q X
      (vgBinEvInnerSub hp memBase gotMaskAddr (jLoop, ()) e64 bBv maskBv l0 l1
        (BitVec.ofNat 64 (outOff.toNat + 32 + 32 * bBv.toNat)))
      ml := by
  subst hGm
  let recOffN := outOff.toNat + 32 + 32 * bBv.toNat
  have hgmW : gmOff ≤ wmem.length := Nat.le_trans (Nat.le_add_right _ _) hGmBndW
  have hrecBnd : recOffN + 32 ≤ gmOff :=
    Nat.le_trans (Nat.add_assoc _ _ _ ▸ Nat.add_le_add_left (mul_add_le hb) _) hBaseBnd
  have hrecW : recOffN + 32 ≤ wmem.length := Nat.le_trans hrecBnd hgmW
  have hgm4W : gmOff + 4 * bBv.toNat + 4 ≤ wmem.length :=
    Nat.le_trans (Nat.add_assoc _ _ _ ▸ Nat.add_le_add_left (mul_add_le hb) gmOff) hGmBndW
  have hrec32_lt64 : recOffN + 32 < 2 ^ 64 := Nat.lt_of_le_of_lt hrecW hw64'
  have hrec_nat : (BitVec.ofNat 64 recOffN).toNat = recOffN :=
    Common.bv64_ofNat_toNat (Nat.lt_of_le_of_lt (Nat.le_add_right _ 32) hrec32_lt64)
  have hrec2 : (BitVec.ofNat 64 recOffN + 2).toNat = recOffN + 2 :=
    bv64_ofNat_add_toNat (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hrec32_lt64)
  have hrec12 : (BitVec.ofNat 64 recOffN + 12).toNat = recOffN + 12 :=
    bv64_ofNat_add_toNat (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hrec32_lt64)
  have hrec16 : (BitVec.ofNat 64 recOffN + 16).toNat = recOffN + 16 :=
    bv64_ofNat_add_toNat (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hrec32_lt64)
  have hmb : BitVec.ofNat 32 maskBv.toNat = maskBv :=
    BitVec.eq_of_toNat_eq (Common.bv32_ofNat_toNat maskBv.isLt)
  change (BinEvPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) ml at hm'
  unfold vgBinEvInnerSub
  refine prep_vg_rd8 hRd8 (hrec_nat.symm ▸ off_add_le hrecW (k := 0) (by decide)) hw64' hm' ?_
  sym =>
    fsteps_nogrp
    ftactic =>
      have hknd2 : baseRecKind wmem (outOff.toNat + 32) bBv.toNat = 2 := by
        have hm1 := congrArg BitVec.toNat (‹BitVec.ofNat 32 (rdU8 wmem recOffN).toNat = 2#32›)
        rwa [bv32_ofNat_u8_toNat] at hm1
      dsimp only
      refine prep_vg_rd8 hRd8 (hrec2.symm ▸ off_add_le hrecW (k := 2) (by decide)) hw64' hm' ?_
      refine wasm_vg_popcnt32 hPop ?_
      sym =>
        fsteps_nogrp
        ftactic =>
          have hpopEq : (swarPopcnt32 (BitVec.ofNat 32 maskBv.toNat) &&& 1#32).toNat =
              (baseRecRhs wmem (outOff.toNat + 32) bBv.toNat).toNat ^^^ 1 := by
            rw [hmb]
            have hm1 : swarPopcnt32 maskBv &&& 1#32 =
                BitVec.ofNat 32 (rdU8 wmem (recOffN + 2)).toNat ^^^ 1#32 := ‹_›
            rw [hm1, Common.bv32_xor1_toNat, bv32_ofNat_u8_toNat]
            dsimp only [baseRecRhs, recOffN]
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (rdU8 _ _).toNat_lt]
          dsimp only
          refine prep_vg_rd32 hRd32
            (hrec12.symm ▸ off_add_le hrecW (k := 12) (by decide)) hw64' hm' ?_
          sym => fsteps_nogrp; ftactic =>
            dsimp only
            refine prep_vg_rd32 hRd32
              (hrec16.symm ▸ off_add_le hrecW (k := 16) (by decide)) hw64' hm' ?_
            rw [hrec12, hrec16]
            sym =>
              fsteps_nogrp
              ftactic =>
                have hl0Eq : l0 =
                    (rdU32At wmem (outOff.toNat + 32 + 32 * bBv.toNat + 12) <<< 1) |||
                      (BitVec.ofNat 32 maskBv.toNat &&& 1#32) :=
                  hmb.symm ▸ ‹l0 = (rdU32At wmem (recOffN + 12) <<< 1#32) ||| (maskBv &&& 1#32)›
                have hl1Eq : l1 =
                    (rdU32At wmem (outOff.toNat + 32 + 32 * bBv.toNat + 16) <<< 1) |||
                      ((BitVec.ofNat 32 maskBv.toNat >>> 1) &&& 1#32) :=
                  hmb.symm ▸
                    ‹l1 = (rdU32At wmem (recOffN + 16) <<< 1#32) ||| ((maskBv >>> 1#32) &&& 1#32)›
                have hm_prep :
                    (SearchPrepMem hp h ext vs ⋆ (wasmMemBytes memBase wmem ⋆ R)) ml := by
                  dsimp only [BinEvPrepMem] at hm'; fperm hm'
                change ∃ Q' X', _ ∧ _ ∧ _
                refine ⟨_, _, prep_hasBinary_call hBin hx (a := l0) (b := l1) hm_prep,
                  ?_, fun _ _ _ _ hf => False.elim hf⟩
                rintro ⟨ok_bin, ⟨⟩⟩ m' ⟨hbin, hmEq⟩
                subst m'
                clear hm_prep
                change Bool at ok_bin
                dsimp only at hbin ⊢
                cases ok_bin with
                | false => sym => fsteps_nogrp
                | true =>
                  sym =>
                    fsteps_nogrp
                    ftactic =>
                      rename_i m'' pk hpk _ hm''
                      dsimp +zetaDelta only at hpk
                      have ⟨_, _, _, _, hent⟩ := hbin rfl
                      have hSound'' := vg_bin_ev_sound (baseOff := outOff.toNat + 32)
                        (gmOff := gmOff) (nBase := nBase) (b0 := bBv.toNat)
                        (mask := maskBv.toNat) (l0 := l0) (l1 := l1)
                        hBaseBnd hGmBndW hpre hWf hSound' hb hmask4 hknd2 hpopEq
                        hl0Eq hl1Eq hcurVars_lt hent
                      have hshlEq : (1#32 <<< (maskBv.toNat % 32)) =
                          1#32 <<< BitVec.ofNat 32 maskBv.toNat := by
                        rw [Nat.mod_eq_of_lt (Nat.lt_trans hmask4 (by decide)), hmb]; rfl
                      have hpk_eq : pk = wrU32Bytes wmem (gmOff + 4 * bBv.toNat)
                          (rdU32At wmem (gmOff + 4 * bBv.toNat) |||
                            (1#32 <<< BitVec.ofNat 32 maskBv.toNat)) := by
                        have hidx4 : 4 * bBv.toNat + gmOff = gmOff + 4 * bBv.toNat :=
                          Nat.add_comm _ _
                        try rw [hidx4] at hpk
                        rw [hpk, take_toBytes4_drop_eq_wrU32Bytes,
                          int_ofBytes_take4_drop_eq_rdU32At hgm4W, hshlEq]
                      rw [hpk_eq] at hm''
                      exact hAfter _ m'' (by rw [wrU32Bytes_length hgm4W, hwlen'])
                        (fun i hi => by
                          rw [wrU32Bytes_getElem?_ne hgm4W
                            (Or.inl (Nat.lt_of_lt_of_le hi (Nat.le_add_right gmOff _)))]
                          exact hpre i hi)
                        (fun i hi => wrU32Bytes_getElem?_ne hgm4W
                          (Or.inr (Nat.le_trans (Nat.add_assoc _ _ _ ▸
                            Nat.add_le_add_left (mul_add_le hb) gmOff) hi)))
                        hSound''
                        (by change (BinEvPrepMem hp h ext vs ⋆ wasmMemBytes memBase _ ⋆ R) m''
                            fperm hm'')

/-- WP soundness proof for `vg_check_bin_evs` against `vgCheckBinEvsSpec`. -/
public theorem vg_check_bin_evs_wp (Γ : Env)
    (hRd32 : Γ.Has "vg_rd32" vgRd32Spec)
    (hRd16 : Γ.Has "vg_rd16" vgRd16Spec)
    (hRd8 : Γ.Has "vg_rd8" vgRd8Spec)
    (hPop : Γ.Has "vg_popcnt32" vgPopcnt32Spec)
    (hBin : Γ.Has "kissat_has_binary" hasBinarySpec) :
    ∀ a m Q X, vgCheckBinEvsSpec a m Q X → Func.wp Γ Part1.vg_check_bin_evs_body a m Q X := by
  rintro ⟨hp, memBase, outOff, gotMaskAddr, ⟨⟩⟩ m Q X
    ⟨F0, F_cur, h, ext, vs, wmem0, memCap, gmOff, R,
      hx, hwlen, hcap, hGm, hBevBnd, hGmBnd, hWf, hSound, hMem, hPost⟩
  dsimp only [vxgNBase, vxgNCev, vxgNBev, vxgBaseOff, vxgCevOff, vxgBevOff]
    at hBevBnd hGmBnd hWf hSound
  have hw64 : wmem0.length < 2 ^ 64 := hwlen ▸ Nat.lt_trans hcap (by decide)
  have hcurVars_lt : h.cur_vars.toNat < 2 ^ 30 :=
    Nat.lt_of_le_of_lt hx.bounds.dense.cur_vars_le
      (Nat.lt_trans hx.bounds.dense.max_vars_lt (by decide))
  let nBaseBv := rdU32At wmem0 (outOff.toNat + 8)
  let nCevBv := rdU32At wmem0 (outOff.toNat + 12)
  let nBevBv := rdU32At wmem0 (outOff.toNat + 16)
  have hGmBnd' : gmOff + 4 * nBaseBv.toNat ≤ wmem0.length := hwlen.symm ▸ hGmBnd
  have hGmLen : gmOff ≤ wmem0.length := Nat.le_trans (Nat.le_add_right _ _) hGmBnd'
  have hBevBnd' : outOff.toNat + 32 + 32 * nBaseBv.toNat + 12 * nCevBv.toNat +
      16 * nBevBv.toNat ≤ gmOff := hBevBnd
  have hBaseBnd' : outOff.toNat + 32 + 32 * nBaseBv.toNat ≤ gmOff :=
    Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) hBevBnd')
  have hOut32W : outOff.toNat + 32 ≤ wmem0.length :=
    Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hBaseBnd') hGmLen
  have hOut32Lt : outOff.toNat + 32 < 2 ^ 64 := Nat.lt_of_le_of_lt hOut32W hw64
  have hnBev64Lt : nBevBv.toNat < 2 ^ 64 := Nat.lt_trans nBevBv.isLt (by decide)
  have ho8 : (outOff + 8).toNat = outOff.toNat + 8 :=
    bv64_add_nat_k outOff 8 (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hOut32Lt)
  have ho12 : (outOff + 12).toNat = outOff.toNat + 12 :=
    bv64_add_nat_k outOff 12 (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hOut32Lt)
  have ho16 : (outOff + 16).toNat = outOff.toNat + 16 :=
    bv64_add_nat_k outOff 16 (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hOut32Lt)
  refine FC.Ext.func_wp_eq (vgBinEvEntrySlice_eq hp memBase outOff gotMaskAddr) ?_
  refine wp_slice_opaque (k0 := vgBinEvInnerK hp memBase gotMaskAddr) rfl
    fun kInner hkInner => ?_
  unfold vgBinEvEntrySlice
  change (BinEvPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem0 ⋆ R) m at hMem
  sym =>
    fsteps_nogrp
    ftactic =>
      refine prep_vg_rd32 hRd32 (ho8.symm ▸ off_add_le hOut32W (k := 8) (by decide)) hw64 hMem ?_
      sym => fsteps_nogrp; ftactic =>
        refine prep_vg_rd32 hRd32
          (ho12.symm ▸ off_add_le hOut32W (k := 12) (by decide)) hw64 hMem ?_
        sym => fsteps_nogrp; ftactic =>
          refine prep_vg_rd32 hRd32
            (ho16.symm ▸ off_add_le hOut32W (k := 16) (by decide)) hw64 hMem ?_
          rw [ho8, ho12, ho16]
          sym => fsteps_nogrp; ftactic =>
            let Inv : Tup Val [i64] → Mem 64 → Prop := fun (e64, ()) ml =>
              ∃ (e : Nat) (wmem : List UInt8),
                e64 = BitVec.ofNat 64 e ∧ e ≤ nBevBv.toNat ∧ wmem.length = wmem0.length ∧
                (∀ i < gmOff, wmem[i]? = wmem0[i]?) ∧
                (∀ i, gmOff + 4 * nBaseBv.toNat ≤ i → i < memCap → wmem[i]? = wmem0[i]?) ∧
                GotMaskSound wmem (outOff.toNat + 32) gmOff nBaseBv.toNat F_cur ∧
                (BinEvPrepMem hp h ext vs ⋆ wasmMemBytes memBase wmem ⋆ R) ml
            refine wp_loop_inv Inv (fun (e64, ()) _ => nBevBv.toNat - e64.toNat) ?_ ?_
            · intro _ hJ
              sym =>
                fsteps_nogrp
                ftactic =>
                  exact ⟨0, wmem0, rfl, Nat.zero_le _, rfl, fun _ _ => rfl,
                    fun _ _ _ => rfl, hSound, hMem⟩
            · rintro _ ⟨e64, ⟨⟩⟩ ml ⟨e, wmem, rfl, he_le, hwlen', hpre, hpostR, hSound', hm'⟩ ih
              have hw64' : wmem.length < 2 ^ 64 := hwlen' ▸ hw64
              have he_lt64 : e < 2 ^ 64 := Nat.lt_of_le_of_lt he_le hnBev64Lt
              have he_bv : (BitVec.ofNat 64 e).toNat = e := Nat.mod_eq_of_lt he_lt64
              let hFail := hPost false wmem ml hwlen' hpre hpostR Bool.noConfusion hm'
              peel_blocks
              sym =>
                fsteps_nogrp
                · ftactic =>
                    have he : e < nBevBv.toNat := ‹_›
                    let bevOffN :=
                      outOff.toNat + 32 + 32 * nBaseBv.toNat + 12 * nCevBv.toNat + 16 * e
                    have hbev16 : bevOffN + 16 ≤ wmem.length :=
                      Nat.le_trans (Nat.le_trans
                        (Nat.add_assoc _ _ _ ▸ Nat.add_le_add_left (mul_add_le he) _) hBevBnd')
                        (hwlen'.symm ▸ hGmLen)
                    have hbev16Lt : bevOffN + 16 < 2 ^ 64 := Nat.lt_of_le_of_lt hbev16 hw64'
                    have hbev_eq := bv64_bevAddr_eq outOff nBaseBv nCevBv e
                    have hGmBndW : gmOff + 4 * nBaseBv.toNat ≤ wmem.length := hwlen'.symm ▸ hGmBnd'
                    have hbev_nat : (BitVec.ofNat 64 bevOffN).toNat = bevOffN :=
                      Common.bv64_ofNat_toNat
                        (Nat.lt_of_le_of_lt (Nat.le_add_right _ 16) hbev16Lt)
                    have hbev4_nat : (BitVec.ofNat 64 (bevOffN + 4)).toNat = bevOffN + 4 :=
                      Common.bv64_ofNat_toNat
                        (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hbev16Lt)
                    have hbev8_nat : (BitVec.ofNat 64 (bevOffN + 8)).toNat = bevOffN + 8 :=
                      Common.bv64_ofNat_toNat
                        (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hbev16Lt)
                    have hbev12_nat : (BitVec.ofNat 64 (bevOffN + 12)).toNat = bevOffN + 12 :=
                      Common.bv64_ofNat_toNat
                        (Nat.lt_of_le_of_lt (Nat.add_le_add_left (by decide) _) hbev16Lt)
                    refine prep_vg_rd32 hRd32 (by
                      rw [hbev_eq, hbev_nat]; exact off_add_le hbev16 (k := 0) (by decide))
                      hw64' hm' ?_
                    sym => fsteps_nogrp; ftactic =>
                      refine prep_vg_rd16 hRd16
                        (hbev_eq.symm ▸ ofNat64_off_le hbev16 hw64' (k := 4) (by decide))
                        hw64' hm' ?_
                      sym => fsteps_nogrp; ftactic =>
                        refine prep_vg_rd32 hRd32
                          (hbev_eq.symm ▸ ofNat64_off_le hbev16 hw64' (k := 8) (by decide))
                          hw64' hm' ?_
                        sym => fsteps_nogrp; ftactic =>
                          refine prep_vg_rd32 hRd32
                            (hbev_eq.symm ▸ ofNat64_off_le hbev16 hw64' (k := 12) (by decide))
                            hw64' hm' ?_
                          rw [hbev_eq, bv64_ofNat_add bevOffN 4 4, bv64_ofNat_add bevOffN 8 8,
                            bv64_ofNat_add bevOffN 12 12]
                          sym =>
                            fsteps_nogrp
                            · ftactic => exact hFail
                            · ftactic => exact hFail
                            · ftactic =>
                                let bBv := rdU32At wmem bevOffN
                                let maskBv := rdU16At wmem (bevOffN + 4)
                                have hb : bBv.toNat < nBaseBv.toNat := ‹_›
                                have hmask4 : maskBv.toNat < 4 := by
                                  have h1 : ¬ BitVec.toNat 4 ≤
                                      (rdU16At wmem ((bevOffN + 4) % 2 ^ 64)).toNat := ‹_›
                                  rw [Nat.mod_eq_of_lt
                                    (Nat.lt_of_le_of_lt
                                      (Nat.add_le_add_left (by decide) _) hbev16Lt)] at h1
                                  exact Nat.lt_of_not_le h1
                                rw [hkInner.eq]
                                unfold vgBinEvInnerK
                                rw [hbev_nat, hbev4_nat, hbev8_nat, hbev12_nat,
                                  bv64_recAddr_eq outOff (rdU32At wmem bevOffN)]
                                refine vg_bin_ev_rec_wp hRd32 hRd8 hPop hBin hx hcurVars_lt hwlen'
                                  hw64' hGm hBaseBnd' hGmBndW hpre hWf hSound' hb hmask4 hm'
                                  hFail fun wmem' m'' hlen'' hpre' hpost' hSound'' hm'' => ?_
                                have he1Lt : e + 1 < 2 ^ 64 := Nat.lt_of_le_of_lt he hnBev64Lt
                                refine ih (BitVec.ofNat 64 e + 1#64, ()) m'' ?_
                                  ⟨e + 1, wmem', (BitVec.ofNat_add e 1).symm, he, hlen'', hpre',
                                    fun i hi1 hi2 => (hpost' i hi1).trans (hpostR i hi1 hi2),
                                    hSound'', hm''⟩
                                dsimp only
                                rw [bv64_ofNat_add_toNat he1Lt, he_bv]
                                exact Nat.sub_succ_lt_self _ _ he
                · ftactic =>
                    exact hPost true wmem ml hwlen' hpre hpostR (fun _ => hSound') hm'

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
