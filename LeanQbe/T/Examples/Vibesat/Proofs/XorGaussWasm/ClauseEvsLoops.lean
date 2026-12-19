/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.Basic
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
public import LeanQbe.T.Examples.Kissat.Spec.Arena
public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Logic.FrameCalcExt.SubExpr
meta import LeanQbe.T.Logic.FrameCalcExt.SubExpr
import LeanQbe.T.Logic.FrameCalc.HeadRules
import LeanQbe.T.Logic.FrameCalc.Std.BytesLemmas
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Common.BitVec
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Arena
import LeanQbe.T.Examples.Kissat.Proofs.Lib.ArrSetLemmas
import LeanQbe.T.Examples.Kissat.Proofs.Search.Basic

/-!
# Framing, Byte-List & Inner-Loop Helpers for `vg_check_clause_evs`
(`Vibesat.Proofs.XorGaussWasm.ClauseEvsLoops`)
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

open Std Std.Internal.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.Ext
open FC.Head
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Proofs
open LeanQbe.T.Examples.Kissat.Proofs.Common
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm

/-! ## 1. Carved `SearchPrepMem` & Spec Call Adapters -/

public def CevRestMem (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) : Mem 64 → Prop :=
  array64 (hp - 2304#64) ext ⋆
    ArrSet h (preprocessArrs.filter (· ∉ [.values, .arena])) vs ⋆ swpSchedRegion h

public def CevHdrRestMem (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) : Mem 64 → Prop :=
  Eq (h.toBytes.At hp) ⋆ CevRestMem hp h ext vs

@[expose] public def CevCarvedMem (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) : Mem 64 → Prop :=
  array (t := i8) h.values vs.values ⋆ array (t := i32) h.arena vs.arena ⋆
    CevHdrRestMem hp h ext vs

fc_unfold CevCarvedMem

public theorem cevCarvedMem_hdr_eq (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    CevCarvedMem hp h ext vs =
      (Eq (h.toBytes.At hp) ⋆ array (t := i8) h.values vs.values ⋆
        array (t := i32) h.arena vs.arena ⋆ CevRestMem hp h ext vs) := by
  unfold CevCarvedMem CevHdrRestMem
  funext m; exact propext ⟨fun hm => by fperm hm, fun hm => by fperm hm⟩

public theorem cevCarvedMem_eq (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    SearchPrepMem hp h ext vs = CevCarvedMem hp h ext vs := by
  unfold SearchPrepMem CevCarvedMem CevHdrRestMem CevRestMem
  rw [ArrSet.carve [.values, .arena] (by decide) preprocessArrs_nodup (by decide)]
  simp only [ArrSet.cons, ArrSet.nil, arrset_simp]
  funext m; exact propext ⟨fun hm => by fperm hm, fun hm => by fperm hm⟩

@[expose] public def CevMemInv (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) (memBase : BitVec 64) (R : Mem 64 → Prop)
    (w : List UInt8) (m : Mem 64) : Prop :=
  (CevCarvedMem hp h ext vs ⋆ bytes memBase w ⋆ R) m

fc_unfold CevMemInv

public theorem cevMemInv_restore {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {memBase : BitVec 64} {R : Mem 64 → Prop} {w : List UInt8} {m : Mem 64}
    (hm : CevMemInv hp h ext vs memBase R w m) :
    (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase w ⋆ R) m := by
  rw [cevCarvedMem_eq]; unfold wasmMemBytes; exact hm

public theorem cev_arena_next {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {memBase : BitVec 64} {cref : BitVec 32} {R : Mem 64 → Prop}
    {w : List UInt8} {m' : Mem 64}
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    (hb : SearchHdrBounds h) (hl : ArrLensOk h preprocessArrs vs)
    (hm : CevMemInv hp h ext vs memBase R w m')
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X
      (k (BitVec.ofNat 32 (arenaNextOff vs.arena h.arena_len.toNat cref.toNat), ())) m') :
    wp Γ Q X (.call (as := [i64, i32]) "kissat_arena_next"
      (Arg.var hp, Arg.var cref, ()) k) m' := by
  refine wp_call_of_spec _ _ (hNext (hp, cref, ()) m' _ X ⟨h, vs.arena,
    array (t := i8) h.values vs.values ⋆ CevRestMem hp h ext vs ⋆ bytes memBase w ⋆ R,
    arenaOk_of_bounds hb hl, by unfold CevMemInv CevCarvedMem CevHdrRestMem at hm; fperm hm, hk⟩)

/-! ## 2. Pure Byte-List, Arithmetic & Arena Helpers -/

private theorem eq_of_bne_false {α : Type _} [BEq α] [LawfulBEq α] {a b : α}
    (h : (a != b) = false) : a = b :=
  eq_of_beq (by cases hb : (a == b) with | false => rw [bne, hb] at h; cases h | true => rfl)

private theorem mul_succ_le {c b n : Nat} (h : b < n) : c * b + c ≤ c * n :=
  (Nat.mul_succ c b).symm ▸ Nat.mul_le_mul_left c h

private theorem rec_end_le {baseOff b nBase gmOff : Nat}
    (hb : b < nBase) (hGm : baseOff + 32 * nBase ≤ gmOff) :
    baseOff + 32 * b + 32 ≤ gmOff := by
  rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (mul_succ_le hb) baseOff) hGm

private theorem gm_end_le {gmOff b nBase len : Nat}
    (hb : b < nBase) (hGm : gmOff + 4 * nBase ≤ len) :
    gmOff + 4 * b + 4 ≤ len := by
  rw [Nat.add_assoc]; exact Nat.le_trans (Nat.add_le_add_left (mul_succ_le hb) gmOff) hGm

private theorem rec_var_end_le {baseOff b t gmOff : Nat}
    (hRec : baseOff + 32 * b + 32 ≤ gmOff) (ht : t < 5) :
    baseOff + 32 * b + 12 + 4 * t + 4 ≤ gmOff := by
  have h1 : 12 + 4 * t + 4 ≤ 32 := by
    rw [Nat.add_assoc]; exact Nat.add_le_add_left (mul_succ_le (c := 4) ht) 12
  rw [Nat.add_assoc (baseOff + 32 * b), Nat.add_assoc (baseOff + 32 * b)]
  exact Nat.le_trans (Nat.add_le_add_left h1 _) hRec

private theorem bv64_rec_var_off {recAddr : BitVec 64} {t : BitVec 32} {r : Nat}
    (hr : recAddr.toNat = r) (hbd : r + 12 + 4 * t.toNat < 2 ^ 64) :
    (recAddr + 12 + BitVec.setWidth 64 t * 4).toNat = r + 12 + 4 * t.toNat := by
  have h12 : (recAddr + 12).toNat = r + 12 := by
    rw [bv64_add_c recAddr 12 12 rfl (hr ▸ Nat.lt_of_le_of_lt (Nat.le_add_right _ _) hbd), hr]
  have h4t : (BitVec.setWidth 64 t * 4).toNat = 4 * t.toNat := by
    rw [bv64_mul4_nat _ (by rw [bv_sw64_nat]; exact Nat.lt_trans t.isLt (by decide)),
      bv_sw64_nat, Nat.mul_comm]
  exact (bv64_add_nat _ _ (by rw [h12, h4t]; exact hbd)).trans (by rw [h12, h4t])

private theorem bv32_succ_sw (t : BitVec 32) (ht : t.toNat + 1 < 2 ^ 32) :
    (BitVec.setWidth 32 (BitVec.setWidth 64 t + 1#64)).toNat = t.toNat + 1 := by
  rw [Common.bv32_zext64_add1_trunc32, bv32_add1_bv_toNat ht]

private theorem bv64_mul4_of_u32 (x : BitVec 32) :
    BitVec.setWidth 64 x * 4#64 = BitVec.ofNat 64 (4 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  have hlt : 4 * x.toNat < 2 ^ 64 :=
    Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left x.isLt (by decide)) (by decide)
  rw [Common.bv64_mul4_toNat (by rw [bv_sw64_nat]; exact hlt), bv_sw64_nat,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]

private theorem bv64_gm_addr (memBase : BitVec 64) (gmOff : Nat) (b : BitVec 32) :
    memBase + BitVec.ofNat 64 gmOff + BitVec.setWidth 64 b * 4#64 =
      memBase + BitVec.ofNat 64 (gmOff + 4 * b.toNat) := by
  rw [bv64_mul4_of_u32, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem bv64_ar_addr (ar cref : BitVec 64) (j : BitVec 32)
    (hbd : cref.toNat + 3 + j.toNat < 2 ^ 64) :
    ar + (cref + 3#64 + BitVec.setWidth 64 j) * 4#64 =
      ar + BitVec.ofNat 64 (4 * (cref.toNat + 3 + j.toNat)) := by
  rw [← Common.bv64_mul4_eq, Common.bv64_add3_zext_toNat hbd]

private theorem bv64_val_addr (vals : BitVec 64) (lit : BitVec 32) :
    vals + BitVec.setWidth 64 lit = vals + BitVec.ofNat 64 (1 * lit.toNat) := by
  congr 1; apply BitVec.eq_of_toNat_eq
  rw [bv_sw64_nat, Nat.one_mul, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (Nat.lt_trans lit.isLt (by decide))]

public theorem bv32_and_524288_eq_zero {x : BitVec 32}
    (h : x &&& (524288#32 ||| 4194304#32) = 0#32) : x &&& 524288#32 = 0#32 := by
  have h1 := congrArg (· &&& 524288#32) h
  rw [BitVec.and_assoc, show ((524288#32 ||| 4194304#32) &&& 524288#32) = 524288#32 from rfl,
    BitVec.zero_and] at h1
  exact h1

public theorem baseRec_frame_eq {wmem wmem_c : List UInt8} {baseOff gmOff b0 : Nat}
    (hEqLt : ∀ k < gmOff, wmem_c[k]? = wmem[k]?) (hb : baseOff + 32 * b0 + 32 ≤ gmOff)
    (hk5 : baseRecK wmem baseOff b0 ≤ 5) :
    baseRecKind wmem_c baseOff b0 = baseRecKind wmem baseOff b0 ∧
    baseRecK wmem_c baseOff b0 = baseRecK wmem baseOff b0 ∧
    baseRecRhs wmem_c baseOff b0 = baseRecRhs wmem baseOff b0 ∧
    baseRecVars wmem_c baseOff b0 = baseRecVars wmem baseOff b0 :=
  baseRec_congr (fun _ hj => hEqLt _ (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hj _) hb)) hk5

private theorem mem_xorMaskClause_of_eq {wmem : List UInt8} {baseOff b : Nat}
    {t32 lit mask : BitVec 32} (hkLe : baseRecK wmem baseOff b ≤ 5)
    (ht : t32.toNat < baseRecK wmem baseOff b)
    (hVar : (lit >>> 1#32) = rdU32At wmem (baseOff + 32 * b + 12 + 4 * t32.toNat))
    (hPol : (lit &&& 1#32) = (mask >>> (t32.toNat % 32) &&& 1#32)) :
    lit.toNat ∈ xorMaskClause (baseRecVars wmem baseOff b) mask.toNat := by
  dsimp only [xorMaskClause]
  rw [List.mem_map]
  dsimp only [baseRecK] at ht hkLe
  refine ⟨t32.toNat, ?_, ?_⟩
  · rw [List.mem_range]; dsimp only [baseRecVars]
    rw [List.length_map, List.length_range]; exact ht
  · have hk : (baseRecVars wmem baseOff b)[t32.toNat]?.getD 0 =
        (rdU32At wmem (baseOff + 32 * b + 12 + 4 * t32.toNat)).toNat := by
      dsimp only [baseRecVars]
      rw [List.getElem?_map, List.getElem?_range ht, Option.map_some, Option.getD_some]
    rw [hk]
    have hVarNat : lit.toNat / 2 =
        (rdU32At wmem (baseOff + 32 * b + 12 + 4 * t32.toNat)).toNat :=
      (bv32_lshr1_toNat lit).symm.trans (congrArg BitVec.toNat hVar)
    have ht32 : t32.toNat < 32 := Nat.lt_of_lt_of_le ht (Nat.le_trans hkLe (by decide))
    have hPolNat : lit.toNat % 2 = (mask.toNat >>> t32.toNat) % 2 := by
      have hbv := congrArg BitVec.toNat hPol
      rw [BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_ushiftRight,
        show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt ht32,
        Nat.and_one_is_mod, Nat.and_one_is_mod] at hbv
      exact hbv
    rw [← hVarNat]; dsimp only [mkLit]
    have hdm := Nat.div_add_mod lit.toNat 2
    rcases Nat.mod_two_eq_zero_or_one lit.toNat with h0 | h1
    · have hm0 : (mask.toNat >>> t32.toNat) % 2 = 0 := hPolNat.symm.trans h0
      rw [hm0]; simp only [show (0 == 1) = false from rfl, Bool.not_false, ↓reduceIte]
      rw [h0, Nat.add_zero] at hdm; exact hdm
    · have hm1 : (mask.toNat >>> t32.toNat) % 2 = 1 := hPolNat.symm.trans h1
      rw [hm1]; simp only [show (1 == 1) = true from rfl, Bool.not_true, Bool.false_eq_true,
        ↓reduceIte]
      rw [h1] at hdm; exact hdm

public theorem cev_arenaRefs_zero {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (hAr : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hLen : 3 ≤ h.arena_len.toNat) :
    0 ∈ arenaClauseRefs vs.arena h.arena_len.toNat :=
  arenaClauseRefs_zero_mem hAr (Nat.lt_of_lt_of_le (by decide) hLen)

public theorem cev_arenaRefs_next {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (hAr : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    {r : Nat} (hr : r ∈ arenaClauseRefs vs.arena h.arena_len.toNat) :
    r < arenaNextOff vs.arena h.arena_len.toNat r ∧
      arenaNextOff vs.arena h.arena_len.toNat r ≤ h.arena_len.toNat ∧
      (arenaNextOff vs.arena h.arena_len.toNat r + 3 ≤ h.arena_len.toNat →
        arenaNextOff vs.arena h.arena_len.toNat r ∈
          arenaClauseRefs vs.arena h.arena_len.toNat) := by
  have hWf := hAr.refs_wf r hr
  have hB := arenaNextOff_bounds (ar := vs.arena) (alen := h.arena_len.toNat) (cref := r) hWf.1
  refine ⟨Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (by decide)) hB.1, hB.2, fun h3 => ?_⟩
  rcases arenaClauseRefs_next_mem hAr hr with hend | hmem
  · rw [hend] at h3
    exact absurd h3 (Nat.not_le_of_gt (Nat.lt_add_of_pos_right (by decide)))
  · exact hmem

private theorem cev_lit_is_255 {F0 : CNF Nat} {F_cur : List (List Nat)} {hp : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    (hx : XgHdrInv F0 F_cur hp h ext vs) {lit32 : BitVec 32}
    (hLitLt2V : lit32.toNat < 2 * h.cur_vars.toNat) (hIdxVals : lit32.toNat < vs.values.length)
    (hNotSgt : (BitVec.signExtend 32 0#8).slt (BitVec.signExtend 32 vs.values[lit32.toNat]) = false)
    (hValNeZero : BitVec.signExtend 32 vs.values[lit32.toNat] ≠ BitVec.signExtend 32 0#8) :
    vs.values[lit32.toNat]?.getD 0#8 = 255#8 := by
  rcases hx.inv.witness.vals_domain lit32.toNat hLitLt2V with h0 | h1 | h255
  · rw [List.getElem?_eq_getElem hIdxVals, Option.getD_some] at h0
    exact absurd (congrArg (BitVec.signExtend 32) h0) hValNeZero
  · rw [List.getElem?_eq_getElem hIdxVals, Option.getD_some] at h1
    rw [h1,
      show (BitVec.signExtend 32 0#8).slt (BitVec.signExtend 32 1#8) = true from rfl] at hNotSgt
    cases hNotSgt
  · exact h255

private theorem cev_gotMask_sound_step {F_cur : List (List Nat)}
    {h : FullHdr} {vs : ArrVals} {wmem wmem_c : List UInt8}
    {baseOff gmOff nBase : Nat} {bidx32 mask32 : BitVec 32}
    (hwclen : wmem_c.length = wmem.length)
    (hEqLt : ∀ k < gmOff, wmem_c[k]? = wmem[k]?)
    (hGmBound : baseOff + 32 * nBase ≤ gmOff)
    (hGmCap : gmOff + 4 * nBase ≤ wmem.length)
    (hbLt : bidx32.toNat < nBase)
    (hFrame : baseRecKind wmem_c baseOff bidx32.toNat = baseRecKind wmem baseOff bidx32.toNat ∧
      baseRecK wmem_c baseOff bidx32.toNat = baseRecK wmem baseOff bidx32.toNat ∧
      baseRecRhs wmem_c baseOff bidx32.toNat = baseRecRhs wmem baseOff bidx32.toNat ∧
      baseRecVars wmem_c baseOff bidx32.toNat = baseRecVars wmem baseOff bidx32.toNat)
    (hknd3_w : baseRecKind wmem baseOff bidx32.toNat = 3)
    (hMaskLt : mask32.toNat < 2 ^ baseRecK wmem baseOff bidx32.toNat)
    (hPopOk : (swarPopcnt32 (BitVec.ofNat 32 mask32.toNat) &&& 1#32).toNat =
      (baseRecRhs wmem_c baseOff bidx32.toNat).toNat ^^^ 1)
    (hBaseWf : ∀ b < nBase, BaseRecWf wmem baseOff h.cur_vars.toNat vs.values b)
    (hSound : GotMaskSound wmem_c baseOff gmOff nBase F_cur)
    (hEnt : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (xorMaskClause (baseRecVars wmem baseOff bidx32.toNat) mask32.toNat))) :
    let newVal := rdU32At wmem_c (gmOff + 4 * bidx32.toNat) ||| (1#32 <<< mask32)
    GotMaskSound (wrU32Bytes wmem_c (gmOff + 4 * bidx32.toNat) newVal)
      baseOff gmOff nBase F_cur := by
  have hkLe5_c : ∀ b' < nBase,
      baseRecKind wmem_c baseOff b' = 2 ∨ baseRecKind wmem_c baseOff b' = 3 →
      baseRecK wmem_c baseOff b' ≤ 5 := fun b' hb' _ => by
    have hb'B := rec_end_le hb' hGmBound
    have hkkEq : baseRecK wmem_c baseOff b' = baseRecK wmem baseOff b' :=
      congrArg UInt8.toNat (rdU8_eq_of_lt hEqLt
        (Nat.lt_of_lt_of_le (Nat.add_lt_add_left (by decide : 1 < 32) _) hb'B))
    exact hkkEq ▸ baseRecWf_k_le5 (hBaseWf b' hb')
  have hbm : BitVec.ofNat 32 mask32.toNat = mask32 :=
    BitVec.eq_of_toNat_eq (by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt mask32.isLt])
  have hs := got_mask_sound_set hbLt hGmBound (by rw [hwclen]; exact hGmCap)
    hkLe5_c hSound (Or.inr (hFrame.1.trans hknd3_w)) (by rw [hFrame.2.1]; exact hMaskLt)
    hPopOk (by rw [hFrame.2.2.2]; exact hEnt)
  rwa [hbm] at hs

/-! ## 3. Direct `FC.Head` Memory Combinators over `CevMemInv` -/

private theorem cev_load_u32_gm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {hp memBase : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {R : Mem 64 → Prop} {w : List UInt8} {m : Mem 64} {off : Nat} {a : Arg Val i64}
    {k : Val i32 → Expr Val Cont rs}
    (hoff : off + 4 ≤ w.length) (hw64 : w.length < 2 ^ 64)
    (hm : CevMemInv hp h ext vs memBase R w m) (ha : a.val = memBase + BitVec.ofNat 64 off)
    (hk : wp Γ Q X (k (rdU32At w off)) m) : wp Γ Q X (.load i32 a k) m := by
  unfold CevMemInv at hm
  rw [sep_comm (p := CevCarvedMem hp h ext vs), sep_assoc,
    bytes_slice memBase w off 4 hoff (Nat.le_of_lt hw64), sep_assoc] at hm
  have h4 : ((w.drop off).take 4).length = 4 :=
    List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hoff)
  have hli := Mem.loadInt_sep _ (memBase + BitVec.ofNat 64 off) 4 _ m hm h4 (by decide)
  have hlv : loadVal m i32 (memBase + BitVec.ofNat 64 off) = some (rdU32At w off) := by
    change ((m.loadInt (memBase + BitVec.ofNat 64 off) 4).bind
      fun i => some (BitVec.ofInt 32 i)) = some (rdU32At w off)
    rw [hli]; exact congrArg some (int_ofBytes_take4_drop_eq_rdU32At hoff)
  exact head_wp_load ha hlv hk

private theorem cev_store_u32_gm {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {hp memBase : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {R : Mem 64 → Prop} {w : List UInt8} {m : Mem 64} {off : Nat} {v : Arg Val i32}
    {a : Arg Val i64} {val : BitVec 32} {k : Expr Val Cont rs}
    (hoff : off + 4 ≤ w.length) (hw64 : w.length < 2 ^ 64)
    (hm : CevMemInv hp h ext vs memBase R w m) (ha : a.val = memBase + BitVec.ofNat 64 off)
    (hv : v.val = val)
    (hk : ∀ m', CevMemInv hp h ext vs memBase R (wrU32Bytes w off val) m' → wp Γ Q X k m') :
    wp Γ Q X (.store (t := i32) v a k) m := by
  unfold CevMemInv at hm
  rw [sep_comm (p := CevCarvedMem hp h ext vs), sep_assoc,
    bytes_slice memBase w off 4 hoff (Nat.le_of_lt hw64), sep_assoc] at hm
  have h4 : ((w.drop off).take 4).length = 4 :=
    List.length_take_of_le (by rw [List.length_drop]; exact Nat.le_sub_of_add_le' hoff)
  have hok : storeOk m i32 (memBase + BitVec.ofNat 64 off) :=
    ⟨_, Mem.loadInt_sep _ _ 4 _ m hm h4 (by decide)⟩
  have hst := storeInt_bytes_sep (memBase + BitVec.ofNat 64 off) 4 _ _ m hm h4 val.toInt
  rw [← sep_assoc, ← bytes_slice_replace memBase w _ off 4 hoff (Int.toBytes_length 4 _)
    (Nat.le_of_lt hw64), take_toBytes4_drop_eq_wrU32Bytes val,
    ← sep_assoc, sep_comm (p := bytes memBase _)] at hst
  have hsm : storeMem m i32 (memBase + BitVec.ofNat 64 off) val =
      m.storeInt (memBase + BitVec.ofNat 64 off) 4 val.toInt := by
    change m.storeInt (memBase + BitVec.ofNat 64 off) 4 (val.setWidth 32).toInt = _
    rw [BitVec.setWidth_eq]
  exact ⟨ha ▸ hok, hk _ (by rw [ha, hv, hsm]; exact hst)⟩

private theorem cev_load_arena {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {hp memBase : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {R : Mem 64 → Prop} {w : List UInt8} {m : Mem 64} {i : Nat} {a : Arg Val i64}
    {k : Val i32 → Expr Val Cont rs}
    (hi : i < vs.arena.length) (hm : CevMemInv hp h ext vs memBase R w m)
    (ha : a.val = h.arena + BitVec.ofNat 64 (4 * i))
    (hk : wp Γ Q X (k (vs.arena[i]'hi)) m) : wp Γ Q X (.load i32 a k) m := by
  unfold CevMemInv CevCarvedMem at hm
  rw [sep_assoc, sep_assoc, sep_comm (p := array (t := i8) h.values vs.values), sep_assoc] at hm
  exact head_wp_load ha (loadVal_array (t := i32) (by decide) hi hm) hk

private theorem cev_load_values {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {hp memBase : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {R : Mem 64 → Prop} {w : List UInt8} {m : Mem 64} {i : Nat} {a : Arg Val i64}
    {k : Val i8 → Expr Val Cont rs}
    (hi : i < vs.values.length) (hm : CevMemInv hp h ext vs memBase R w m)
    (ha : a.val = h.values + BitVec.ofNat 64 (1 * i))
    (hk : wp Γ Q X (k (vs.values[i]'hi)) m) : wp Γ Q X (.load i8 a k) m := by
  unfold CevMemInv CevCarvedMem at hm
  rw [sep_assoc, sep_assoc, sep_assoc] at hm
  exact head_wp_load ha (loadVal_array (t := i8) (by decide) hi hm) hk

/-! ## 4. Mask-Check & Scan Helper (`vgCevCheckMaskAndScanExpr` & `cev_check_mask_and_scan_wp`) -/

c0_subexpr! vgCevCheckMaskSub from Part1.vg_check_clause_evs_body at [
  letSkip 1, callSkip 1, letSkip 2, callSkip 1, letSkip 2, jnzF,
  letSkip 4, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1, letSkip 1, loadSkip 1,
  body 0, entry, letSkip 1, jnzT, letSkip 2, jnzT,
  letSkip 2, callSkip 1, body 0, letSkip 2, jnzF, letSkip 2, jnzF, letSkip 2,
  loadSkip 1, letSkip 3, loadSkip 1, letSkip 3, jnzF, letSkip 1, jnzF, letSkip 4, jnzF,
  letSkip 1, callSkip 1, letSkip 1, callSkip 1,
  letSkip 2, jnzF, letSkip 3, callSkip 1, letSkip 1, jnzF, letSkip 1, callSkip 1,
  letSkip 1, callSkip 1,
  letSkip 2, jnzF, callSkip 1, letSkip 3, jnzF]

@[expose] public noncomputable def vgCevCheckMaskAndScanExpr
    (hp memBase recAddr gotMaskAddr nCev64 cref64 i64v : Val i64) (h : FullHdr)
    (sz32 k32 bidx32 mask32 targetCref32 : Val i32)
    (outerJ : Cont [i64, i64, i32]) : Expr Val Cont [Ty.bool] :=
  vgCevCheckMaskSub hp memBase gotMaskAddr nCev64 h.cur_vars h.values h.arena
    (outerJ, ()) cref64 i64v targetCref32 sz32 bidx32 mask32 recAddr k32

public theorem cev_check_mask_and_scan_wp {Γ : Env}
    (hRd32 : Γ.Has "vg_rd32" vgRd32Spec)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)}
    {hp memBase recAddr gotMaskAddr cref64 i64v : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {wmem wmem_c : List UInt8} {baseOff gmOff nBase nCev : Nat}
    {R : Mem 64 → Prop} {ml : Mem 64}
    {sz32 k32 bidx32 mask32 targetCref32 : BitVec 32}
    {outerJ : Cont [i64, i64, i32]} {Q : Post [.bool]} {X : XPost}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (hwclen : wmem_c.length = wmem.length)
    (hEqLt : ∀ k < gmOff, wmem_c[k]? = wmem[k]?)
    (hEqGe : ∀ k, gmOff + 4 * nBase ≤ k → k < wmem.length → wmem_c[k]? = wmem[k]?)
    (hGotAddr : gotMaskAddr = memBase + BitVec.ofNat 64 gmOff)
    (hGmBound : baseOff + 32 * nBase ≤ gmOff)
    (hGmCap : gmOff + 4 * nBase ≤ wmem.length) (hw64 : wmem.length < 2 ^ 32)
    (hbLt : bidx32.toNat < nBase)
    (hkLe5 : baseRecK wmem baseOff bidx32.toNat ≤ 5)
    (hRecAddr : recAddr.toNat = baseOff + 32 * bidx32.toNat)
    (hkEq : k32.toNat = baseRecK wmem baseOff bidx32.toNat)
    (hknd3_w : baseRecKind wmem baseOff bidx32.toNat = 3)
    (hMaskLt : mask32.toNat < 2 ^ baseRecK wmem baseOff bidx32.toNat)
    (hPopOk : (swarPopcnt32 (BitVec.ofNat 32 mask32.toNat) &&& 1#32).toNat =
      (baseRecRhs wmem_c baseOff bidx32.toNat).toNat ^^^ 1)
    (hFrame : baseRecKind wmem_c baseOff bidx32.toNat = baseRecKind wmem baseOff bidx32.toNat ∧
      baseRecK wmem_c baseOff bidx32.toNat = baseRecK wmem baseOff bidx32.toNat ∧
      baseRecRhs wmem_c baseOff bidx32.toNat = baseRecRhs wmem baseOff bidx32.toNat ∧
      baseRecVars wmem_c baseOff bidx32.toNat = baseRecVars wmem baseOff bidx32.toNat)
    (hBaseWf : ∀ b < nBase, BaseRecWf wmem baseOff h.cur_vars.toNat vs.values b)
    (hSound : GotMaskSound wmem_c baseOff gmOff nBase F_cur)
    (hCrefInRefs : cref64.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hNotGarb : arenaClauseGarb vs.arena cref64.toNat = false)
    (hSzEq : sz32.toNat = arenaClauseSize vs.arena cref64.toNat)
    (hCrefSzBound : cref64.toNat + 3 + sz32.toNat ≤ h.arena_len.toNat)
    (hm_c : CevMemInv hp h ext vs memBase R wmem_c ml)
    (hFail : ∀ w' m', w'.length = wmem.length →
      (∀ k < gmOff, w'[k]? = wmem[k]?) →
      (∀ k, gmOff + 4 * nBase ≤ k → k < wmem.length → w'[k]? = wmem[k]?) →
      CevMemInv hp h ext vs memBase R w' m' → Q (false, ()) m')
    (hOuter : ∀ w' m', w'.length = wmem.length →
      (∀ k < gmOff, w'[k]? = wmem[k]?) →
      (∀ k, gmOff + 4 * nBase ≤ k → k < wmem.length → w'[k]? = wmem[k]?) →
      GotMaskSound w' baseOff gmOff nBase F_cur →
      CevMemInv hp h ext vs memBase R w' m' →
      ∀ nxt : Nat, nxt = arenaNextOff vs.arena h.arena_len.toNat cref64.toNat →
        nxt ≤ h.arena_len.toNat → cref64.toNat < nxt →
        outerJ (BitVec.setWidth 64 (BitVec.ofNat 32 nxt), i64v + 1#64, targetCref32, ()) m') :
    wp Γ Q X (vgCevCheckMaskAndScanExpr hp memBase recAddr gotMaskAddr (BitVec.ofNat 64 nCev)
      cref64 i64v h sz32 k32 bidx32 mask32 targetCref32 outerJ) ml := by
  subst hGotAddr
  have hFail0 : Q (false, ()) ml := hFail wmem_c ml hwclen hEqLt hEqGe hm_c
  have hGmBndB : gmOff + 4 * bidx32.toNat + 4 ≤ wmem_c.length :=
    hwclen.symm ▸ gm_end_le hbLt hGmCap
  have hw64c : wmem_c.length < 2 ^ 64 := hwclen.symm ▸ Nat.lt_trans hw64 (by decide)
  have h32 : mask32.toNat < 32 :=
    Nat.lt_of_lt_of_le hMaskLt (Nat.pow_le_pow_right (by decide) hkLe5)
  have hShlMod : (1#32 <<< (mask32.toNat % 32)) = 1#32 <<< mask32 := by
    apply BitVec.eq_of_toNat_eq
    rw [show (1#32 <<< mask32).toNat = (1#32 <<< mask32.toNat).toNat from rfl,
      BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt h32]
  have hGmAddr := bv64_gm_addr memBase gmOff bidx32
  unfold vgCevCheckMaskAndScanExpr vgCevCheckMaskSub
  refine head_wp_shl rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <|
    head_wp_add rfl rfl <| cev_load_u32_gm hGmBndB hw64c hm_c hGmAddr <|
    head_wp_and rfl rfl <| head_wp_cmp_ne rfl rfl <|
    head_wp_jnz rfl (fun _ => head_wp_ret rfl hFail0) fun _ =>
    head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <| head_wp_add rfl rfl <|
    cev_load_u32_gm hGmBndB hw64c hm_c hGmAddr <| head_wp_or rfl rfl <|
    cev_store_u32_gm hGmBndB hw64c hm_c hGmAddr
      (congrArg (rdU32At wmem_c (gmOff + 4 * bidx32.toNat) ||| ·) hShlMod) fun m' hm_c' => ?_
  let newVal := rdU32At wmem_c (gmOff + 4 * bidx32.toNat) ||| (1#32 <<< mask32)
  let wmem_c' := wrU32Bytes wmem_c (gmOff + 4 * bidx32.toNat) newVal
  have hwlen' : wmem_c'.length = wmem.length := (wrU32Bytes_length hGmBndB).trans hwclen
  have hw64' : wmem_c'.length < 2 ^ 64 := hwlen'.symm ▸ Nat.lt_trans hw64 (by decide)
  have hEqLt' : ∀ k < gmOff, wmem_c'[k]? = wmem[k]? := fun k hk => by
    rw [wrU32Bytes_getElem?_ne hGmBndB (Or.inl (Nat.lt_of_lt_of_le hk (Nat.le_add_right _ _))),
      hEqLt k hk]
  have hEqGe' : ∀ k, gmOff + 4 * nBase ≤ k → k < wmem.length → wmem_c'[k]? = wmem[k]? :=
    fun k hk1 hk2 => by
      rw [wrU32Bytes_getElem?_ne hGmBndB
        (Or.inr (Nat.le_trans (gm_end_le hbLt (Nat.le_refl _)) hk1)), hEqGe k hk1 hk2]
  have hFail' : Q (false, ()) m' := hFail wmem_c' m' hwlen' hEqLt' hEqGe' hm_c'
  have hGmW : gmOff ≤ wmem.length := Nat.le_trans (Nat.le_add_right _ _) hGmCap
  have hRecBnd := rec_end_le hbLt hGmBound
  have hArenaCap : h.arena_len.toNat < 2 ^ 29 :=
    Nat.lt_of_le_of_lt hx.bounds.dense.arena_len_le hx.bounds.dense.arena_cap_lt
  have hArenaLen : vs.arena.length = h.arena_cap.toNat := hx.lens .arena (by decide)
  have hArenaArr : h.arena_len.toNat ≤ vs.arena.length :=
    hArenaLen.symm ▸ hx.bounds.dense.arena_len_le
  have hValsLen : vs.values.length = 2 * h.max_vars.toNat := hx.lens .values (by decide)
  have hCurVarsLe : h.cur_vars.toNat ≤ h.max_vars.toNat := hx.bounds.dense.cur_vars_le
  let sz := sz32.toNat
  let lits := arenaClauseLits vs.arena cref64.toNat
  have hLitsLen : lits.length = sz :=
    (arenaClauseLits_length (hSzEq ▸ Nat.le_trans hCrefSzBound hArenaArr)).trans hSzEq.symm
  let k := baseRecK wmem baseOff bidx32.toNat
  let Inv : Tup Val [i32, i32] → Mem 64 → Prop := fun (seen32, j32, ()) mj =>
    mj = m' ∧ j32.toNat ≤ sz ∧
    ∀ r < j32.toNat, lits[r]?.getD 0 < 2 * h.cur_vars.toNat ∧
      (vs.values[lits[r]?.getD 0]?.getD 0#8 = 255#8 ∨
        lits[r]?.getD 0 ∈ xorMaskClause (baseRecVars wmem baseOff bidx32.toNat) mask32.toNat)
  refine wp_loop_inv Inv (fun (_, j32, ()) _ => sz - j32.toNat)
    (fun _ hJ => head_wp_jump rfl rfl
      (hJ (0#32, 0#32, ()) m' ⟨rfl, Nat.zero_le _, fun _ h0 => absurd h0 (Nat.not_lt_zero _)⟩))
    ?_
  rintro _ ⟨seen32, j32, ⟨⟩⟩ mj ⟨rfl, hjLe, hjOk⟩ hJRec
  rw [Blocks.get_here]
  refine head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl (fun hjLt_b => ?_) (fun hjGe_b => ?_)
  · have hjLt : j32.toNat < sz := of_decide_eq_true hjLt_b
    have hIdx3 : cref64.toNat + 3 + j32.toNat < vs.arena.length :=
      Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjLt _) (Nat.le_trans hCrefSzBound hArenaArr)
    have hArAddr := bv64_ar_addr h.arena cref64 j32
      (Nat.lt_trans (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hjLt _)
        (Nat.le_of_lt (Nat.lt_of_le_of_lt hCrefSzBound hArenaCap))) (by decide))
    let lit32 := vs.arena[cref64.toNat + 3 + j32.toNat]'hIdx3
    have hLitAtJ : lits[j32.toNat]?.getD 0 = lit32.toNat := by
      rw [List.getElem?_eq_getElem (hLitsLen.symm ▸ hjLt), Option.getD_some]
      exact arenaClauseLits_getElem (hSzEq ▸ hjLt) (hSzEq ▸ Nat.le_trans hCrefSzBound hArenaArr)
    refine head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
      head_wp_mul rfl rfl <| head_wp_add rfl rfl <| cev_load_arena hIdx3 hm_c' hArAddr <|
      head_wp_lshr_imm rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_cmp_uge rfl rfl <|
      head_wp_jnz rfl (fun _ => head_wp_ret rfl hFail') fun hvLt_b => ?_
    have hvLt : (lit32 >>> 1#32).toNat < h.cur_vars.toNat := by
      have hlt : (BitVec.setWidth 64 (lit32 >>> 1#32)).toNat < h.cur_vars.toNat :=
        Nat.lt_of_not_le (of_decide_eq_false hvLt_b)
      rwa [bv_sw64_nat] at hlt
    have hLitLt2V : lit32.toNat < 2 * h.cur_vars.toNat :=
      Nat.mul_comm h.cur_vars.toNat 2 ▸
        (Nat.div_lt_iff_lt_mul (by decide : 0 < 2)).mp (bv32_lshr1_toNat lit32 ▸ hvLt)
    have hIdxVals : lit32.toNat < vs.values.length :=
      hValsLen.symm ▸ Nat.lt_of_lt_of_le hLitLt2V (Nat.mul_le_mul_left 2 hCurVarsLe)
    refine head_wp_zext rfl (by decide) <| head_wp_add rfl rfl <|
      cev_load_values hIdxVals hm_c' (bv64_val_addr h.values lit32) <|
      head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <|
      head_wp_sext rfl (by decide) <| head_wp_cmp_sgt rfl rfl <|
      head_wp_jnz rfl (fun _ => head_wp_ret rfl hFail') fun hNotSgt => ?_
    refine wp_join_group (ts := [i32])
      (fun (newSeen, ()) m_next => m_next = mj ∧
        (vs.values[lit32.toNat]?.getD 0#8 = 255#8 ∨
          lit32.toNat ∈ xorMaskClause (baseRecVars wmem baseOff bidx32.toNat) mask32.toNat))
      (fun _ ⟨newSeen, ⟨⟩⟩ m_next ⟨hm_eq, hLitNext⟩ => by
        subst hm_eq; rw [Blocks.get_here]
        have hj1 := bv32_succ_sw j32
          (Nat.lt_of_le_of_lt (Nat.le_trans hjLt (Nat.le_trans (Nat.le_add_left _ _)
            hCrefSzBound)) (Nat.lt_trans hArenaCap (by decide)))
        refine head_wp_zext (va := j32) rfl (by decide) <| head_wp_add rfl rfl <|
          head_wp_trunc rfl (by decide) <|
          head_wp_jump (vs := (newSeen, BitVec.setWidth 32 (BitVec.setWidth 64 j32 + 1#64), ()))
            rfl rfl <|
          hJRec _ _ (by dsimp only; rw [hj1]; exact Nat.sub_succ_lt_self sz _ hjLt)
          ⟨rfl, hj1 ▸ hjLt, fun r hr => ?_⟩
        rw [hj1] at hr
        rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hlt | rfl
        · exact hjOk r hlt
        · rw [hLitAtJ]; exact ⟨hLitLt2V, hLitNext⟩)
      fun _ hJnext => head_wp_trunc rfl (by decide) <| head_wp_sext rfl (by decide) <|
        head_wp_sext rfl (by decide) <| head_wp_cmp_eq rfl rfl <|
        head_wp_jnz rfl (fun _ => ?_) fun hNe0_b =>
        head_wp_jump rfl rfl <| hJnext (seen32, ()) mj ⟨rfl, Or.inl (cev_lit_is_255 hx hLitLt2V
          hIdxVals hNotSgt (beq_eq_false_iff_ne.mp hNe0_b))⟩
    refine wp_join_group (ts := [i32, Ty.bool, i32])
      (fun p m_j4 => m_j4 = mj ∧ (p.snd.fst = true →
        lit32.toNat ∈ xorMaskClause (baseRecVars wmem baseOff bidx32.toNat) mask32.toNat))
      (fun _ ⟨ns, found, tOut, ⟨⟩⟩ m_j4 ⟨hm_eq, hFound⟩ => by
        subst hm_eq; rw [Blocks.get_here]
        exact head_wp_jnz rfl (fun hf => head_wp_jump rfl rfl (hJnext (ns, ()) m_j4
          ⟨rfl, Or.inr (hFound hf)⟩)) (fun _ => head_wp_ret rfl hFail'))
      fun _ hJ4 => ?_
    refine wp_loop_inv (fun (t32, ()) m_t => m_t = mj ∧ t32.toNat ≤ k)
      (fun (t32, ()) _ => k - t32.toNat)
      (fun _ hT => head_wp_jump rfl rfl (hT (0#32, ()) mj ⟨rfl, Nat.zero_le _⟩)) ?_
    rintro _ ⟨t32, ⟨⟩⟩ m_t ⟨rfl, htLe⟩ hTRec
    rw [Blocks.get_here]
    refine head_wp_cmp_ult rfl rfl <| head_wp_jnz rfl (fun htLt_b => ?_)
      (fun _ => head_wp_jump rfl rfl (hJ4 (seen32, false, t32, ()) m_t
        ⟨rfl, fun hf => Bool.noConfusion hf⟩))
    have htLt : t32.toNat < k :=
      show t32.toNat < baseRecK wmem baseOff bidx32.toNat from hkEq ▸ of_decide_eq_true htLt_b
    have ht5 : t32.toNat < 5 := Nat.lt_of_lt_of_le htLt hkLe5
    have hEndGm := rec_var_end_le hRecBnd ht5
    have hEndW : baseOff + 32 * bidx32.toNat + 12 + 4 * t32.toNat + 4 ≤ wmem_c'.length :=
      Nat.le_trans hEndGm (hwlen'.symm ▸ hGmW)
    have hOffT := bv64_rec_var_off hRecAddr
      (Nat.lt_of_le_of_lt (Nat.le_trans (Nat.le_add_right _ 4) hEndW) hw64')
    have ht1 := bv32_succ_sw t32 (Nat.lt_of_le_of_lt ht5 (by decide))
    refine head_wp_add rfl rfl <| head_wp_zext rfl (by decide) <| head_wp_mul rfl rfl <|
      head_wp_add rfl rfl <|
      wasm_vg_rd32 hRd32 (P := CevCarvedMem hp h ext vs) (hOffT ▸ hEndW) hw64' hm_c' ?_
    dsimp only [Arg.val, Prod.fst]
    rw [hOffT, rdU32At_eq_of_lt hEqLt' hEndGm]
    refine head_wp_cmp_eq rfl rfl <| head_wp_jnz rfl (fun hVarEq_b => ?_)
      (fun _ => head_wp_zext (va := t32) rfl (by decide) <| head_wp_add rfl rfl <|
        head_wp_trunc rfl (by decide) <|
        head_wp_jump (vs := (BitVec.setWidth 32 (BitVec.setWidth 64 t32 + 1#64), ())) rfl rfl <|
        hTRec _ _ (by dsimp only; rw [ht1]; exact Nat.sub_succ_lt_self k _ htLt) ⟨rfl, ht1 ▸ htLt⟩)
    refine head_wp_and rfl rfl <| head_wp_lshr rfl rfl <| head_wp_and rfl rfl <|
      head_wp_cmp_ne rfl rfl <| head_wp_jnz rfl (fun _ => head_wp_ret rfl hFail') fun hPol_b =>
      head_wp_shl rfl rfl <| head_wp_or rfl rfl <| head_wp_jump rfl rfl <|
        hJ4 _ m_t ⟨rfl, fun _ => mem_xorMaskClause_of_eq hkLe5 htLt
          (beq_iff_eq.mp hVarEq_b).symm (eq_of_bne_false hPol_b)⟩
  · have hjEqSz : j32.toNat = sz :=
      Nat.le_antisymm hjLe (Nat.le_of_not_lt (of_decide_eq_false hjGe_b))
    have hAllLits : ∀ l ∈ lits, l < 2 * h.cur_vars.toNat ∧
        (vs.values[l]?.getD 0#8 = 255#8 ∨
          l ∈ xorMaskClause (baseRecVars wmem baseOff bidx32.toNat) mask32.toNat) := by
      intro l hl
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hl
      have okr := hjOk r (hjEqSz.symm ▸ hLitsLen ▸ hr)
      rw [List.getElem?_eq_getElem hr, Option.getD_some] at okr
      exact okr
    have hXorEnt := entailsClause_filter_vals_false hx.inv.witness hx.level0
      (hx.inv.witness.arena.entails cref64.toNat hCrefInRefs hNotGarb) hAllLits
    have hSound1 := cev_gotMask_sound_step hwclen hEqLt hGmBound hGmCap hbLt hFrame hknd3_w
      hMaskLt hPopOk hBaseWf hSound hXorEnt
    have hCrefTrunc : (BitVec.setWidth 32 cref64).toNat = cref64.toNat :=
      bv64_setWidth32_toNat (Nat.lt_trans (Nat.lt_of_le_of_lt
        (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ 3) (Nat.le_add_right _ _))
          hCrefSzBound) hArenaCap) (by decide))
    have hNxt := cev_arenaRefs_next hx.inv.witness.arena hCrefInRefs
    refine head_wp_shl rfl rfl <| head_wp_sub rfl rfl <| head_wp_cmp_ne rfl rfl <|
      head_wp_jnz rfl (fun _ => head_wp_ret rfl hFail') fun _ =>
      head_wp_add rfl rfl <| head_wp_trunc (va := cref64) rfl (by decide) <|
      cev_arena_next hNext hx.bounds hx.lens hm_c' ?_
    dsimp only [Prod.fst]
    rw [hCrefTrunc]
    have hNxt32 := bv64_sw32_nat (arenaNextOff vs.arena h.arena_len.toNat cref64.toNat)
      (Nat.lt_trans (Nat.lt_of_le_of_lt hNxt.2.1 hArenaCap) (by decide))
    refine head_wp_zext rfl (by decide) <| head_wp_cmp_ule rfl rfl <| head_wp_jnz rfl
      (fun hle_b => absurd (hNxt32 ▸ of_decide_eq_true hle_b) (Nat.not_le_of_gt hNxt.1))
      fun _ => head_wp_jump rfl rfl
        (hOuter wmem_c' mj hwlen' hEqLt' hEqGe' hSound1 hm_c' _ rfl hNxt.2.1 hNxt.1)

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
