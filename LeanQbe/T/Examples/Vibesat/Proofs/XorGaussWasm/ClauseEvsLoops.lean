/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm.Basic
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_check_clause_evs
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_rd32
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_rd16
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_rd8
public import LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm.vg_popcnt32
public import LeanQbe.T.Examples.Kissat.Spec.Arena.kissat_arena_next
public import LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm
public import LeanQbe.T.Logic.CanonicalEnv
import LeanQbe.T.Examples.Kissat.Proofs.Dense.Basic
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper

/-!
# Framing, Byte-List & Inner-Loop Helpers for `vg_check_clause_evs`
(`Vibesat.Proofs.XorGaussWasm.ClauseEvsLoops`)
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm

open Std Std.Sat Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open scoped LeanQbe.T.FC
open LeanQbe.T.Examples.Kissat.Ref
open LeanQbe.T.Examples.Kissat.Spec
open LeanQbe.T.Examples.Kissat.Spec.Arena
open LeanQbe.T.Examples.Kissat.Spec.Dense
open LeanQbe.T.Examples.Kissat.Spec.Search
open LeanQbe.T.Examples.Kissat.Proofs.Dense
open LeanQbe.T.Examples.Vibesat.Ref
open LeanQbe.T.Examples.Vibesat.Spec
open LeanQbe.T.Examples.Vibesat.Spec.XorGaussWasm
open LeanQbe.T.Examples.Vibesat.Src.XorGaussWasm

/-! ## 1. Carved `SearchPrepMem` & Spec Call Adapters -/

@[expose] public def hasClauseEvsArrs : List ArrayFieldTag := [.values, .arena]

public abbrev CevCarvedMem (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) : Mem 64 → Prop :=
  Eq (h.At hp) ⋆ array (t := i8) h.values vs.values ⋆
    array (t := i32) h.arena vs.arena ⋆ array64 (hp - 2304#64) ext ⋆
    ArrSet h (preprocessArrs.filter (· ∉ hasClauseEvsArrs)) vs ⋆ swpSchedRegion h

private theorem preprocessArrs_has_cevArrs :
    ∀ a ∈ hasClauseEvsArrs, a ∈ preprocessArrs := by decide

public theorem cevCarvedMem_eq (hp : BitVec 64) (h : FullHdr)
    (ext : List (BitVec 64)) (vs : ArrVals) :
    SearchPrepMem hp h ext vs = CevCarvedMem hp h ext vs := by
  unfold SearchPrepMem
  rw [ArrSet.carve hasClauseEvsArrs preprocessArrs_has_cevArrs preprocessArrs_nodup (by decide)]
  simp only [hasClauseEvsArrs, ArrSet.cons, ArrSet.nil, arrAtom, sep_emp, sep_assoc]
  funext m; apply propext
  exact ⟨fun hm => sep_cast hm (by ac_rfl), fun hm => sep_cast hm (by ac_rfl)⟩

@[expose] public def CevMemInv (hp : BitVec 64) (h : FullHdr) (ext : List (BitVec 64))
    (vs : ArrVals) (memBase : BitVec 64) (R : Mem 64 → Prop)
    (w : List UInt8) (m : Mem 64) : Prop :=
  (CevCarvedMem hp h ext vs ⋆ bytes memBase w ⋆ R) m

public theorem cevMemInv_restore {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)}
    {vs : ArrVals} {memBase : BitVec 64} {R : Mem 64 → Prop} {w : List UInt8} {m : Mem 64}
    (hm : CevMemInv hp h ext vs memBase R w m) :
    (SearchPrepMem hp h ext vs ⋆ wasmMemBytes memBase w ⋆ R) m := by
  rw [cevCarvedMem_eq]; unfold wasmMemBytes; exact hm

public theorem cev_vg_rd32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {memBase off : BitVec 64} {R : Mem 64 → Prop} {w : List UInt8} {m' : Mem 64}
    (hRd32 : Γ.Has "vg_rd32" vgRd32Spec) (hoff : off.toNat + 4 ≤ w.length)
    (hw64 : w.length < 2 ^ 64)
    (hm : CevMemInv hp h ext vs memBase R w m')
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (rdU32At w off.toNat, ())) m') :
    wp Γ Q X (.call (as := [i64, i64]) "vg_rd32" (Arg.var memBase, Arg.var off, ()) k) m' := by
  refine wp_call_of_spec _ _ (hRd32 (memBase, off, ()) m' _ X ?_)
  refine ⟨w, CevCarvedMem hp h ext vs ⋆ R, hoff, hw64, ?_, hk⟩
  unfold wasmMemBytes; unfold CevMemInv at hm; exact sep_cast hm (by ac_rfl)

public theorem cev_vg_rd16 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {memBase off : BitVec 64} {R : Mem 64 → Prop} {w : List UInt8} {m' : Mem 64}
    (hRd16 : Γ.Has "vg_rd16" vgRd16Spec) (hoff : off.toNat + 2 ≤ w.length)
    (hw64 : w.length < 2 ^ 64)
    (hm : CevMemInv hp h ext vs memBase R w m')
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (rdU16At w off.toNat, ())) m') :
    wp Γ Q X (.call (as := [i64, i64]) "vg_rd16" (Arg.var memBase, Arg.var off, ()) k) m' := by
  refine wp_call_of_spec _ _ (hRd16 (memBase, off, ()) m' _ X ?_)
  refine ⟨w, CevCarvedMem hp h ext vs ⋆ R, hoff, hw64, ?_, hk⟩
  unfold wasmMemBytes; unfold CevMemInv at hm; exact sep_cast hm (by ac_rfl)

public theorem cev_vg_rd8 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {hp : BitVec 64} {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {memBase off : BitVec 64} {R : Mem 64 → Prop} {w : List UInt8} {m' : Mem 64}
    (hRd8 : Γ.Has "vg_rd8" vgRd8Spec) (hoff : off.toNat + 1 ≤ w.length)
    (hw64 : w.length < 2 ^ 64)
    (hm : CevMemInv hp h ext vs memBase R w m')
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (BitVec.ofNat 32 (rdU8 w off.toNat).toNat, ())) m') :
    wp Γ Q X (.call (as := [i64, i64]) "vg_rd8" (Arg.var memBase, Arg.var off, ()) k) m' := by
  refine wp_call_of_spec _ _ (hRd8 (memBase, off, ()) m' _ X ?_)
  refine ⟨w, CevCarvedMem hp h ext vs ⋆ R, hoff, hw64, ?_, hk⟩
  unfold wasmMemBytes; unfold CevMemInv at hm; exact sep_cast hm (by ac_rfl)

public theorem cev_vg_popcnt32 {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost}
    {x : BitVec 32} {m' : Mem 64}
    (hPop : Γ.Has "vg_popcnt32" vgPopcnt32Spec)
    {k : Tup Val [i32] → Expr Val Cont rs}
    (hk : wp Γ Q X (k (swarPopcnt32 x, ())) m') :
    wp Γ Q X (.call (as := [i32]) "vg_popcnt32" (Arg.var x, ()) k) m' :=
  wp_call_of_spec _ _ (hPop (x, ()) m' _ X hk)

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
  have haOk : ArenaOk h vs.arena :=
    { len_le := hb.dense.arena_len_le
      cap := hl .arena (by decide)
      cap_lt := by have hlt := hb.dense.arena_cap_lt; unfold dimacsBound at hlt; omega }
  refine wp_call_of_spec _ _ (hNext (hp, cref, ()) m' _ X ⟨h, vs.arena,
    array (t := i8) h.values vs.values ⋆ array64 (hp - 2304#64) ext ⋆
      ArrSet h (preprocessArrs.filter (· ∉ hasClauseEvsArrs)) vs ⋆
      swpSchedRegion h ⋆ bytes memBase w ⋆ R,
    haOk, by
      dsimp only [CevMemInv, CevCarvedMem] at hm
      exact sep_cast hm (by ac_rfl),
    hk⟩)

/-! ## 2. Pure Byte-List, `wrU32Bytes`, `GotMaskSound` & Arena Helpers -/

public theorem bv64_add_sub_left (a x : BitVec 64) : (a + x) - a = x := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub, BitVec.toNat_add]
  have ha := a.isLt; have hx := x.isLt
  rcases Nat.lt_or_ge (a.toNat + x.toNat) (2 ^ 64) with hlt | hge
  · rw [Nat.mod_eq_of_lt hlt]
    have h2 : (2 ^ 64 - a.toNat + (a.toNat + x.toNat)) = 2 ^ 64 + x.toNat := by omega
    rw [h2, Nat.add_mod, Nat.mod_self, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hx]
  · have hmod : (a.toNat + x.toNat) % 2 ^ 64 = a.toNat + x.toNat - 2 ^ 64 := by
      rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
    rw [hmod]
    have h2 : 2 ^ 64 - a.toNat + (a.toNat + x.toNat - 2 ^ 64) = x.toNat := by omega
    rw [h2, Nat.mod_eq_of_lt hx]

public theorem rdU8_eq_of_lt {w1 w2 : List UInt8} {bound off : Nat}
    (h : ∀ i < bound, w1[i]? = w2[i]?) (hoff : off < bound) :
    rdU8 w1 off = rdU8 w2 off := by
  simp [rdU8, h off hoff]

public theorem rdU16At_eq_of_lt {w1 w2 : List UInt8} {bound off : Nat}
    (h : ∀ i < bound, w1[i]? = w2[i]?) (hoff : off + 2 ≤ bound) :
    rdU16At w1 off = rdU16At w2 off := by
  simp [rdU16At, rdU8, h off (by omega), h (off + 1) (by omega)]

public theorem rdU32At_eq_of_lt {w1 w2 : List UInt8} {bound off : Nat}
    (h : ∀ i < bound, w1[i]? = w2[i]?) (hoff : off + 4 ≤ bound) :
    rdU32At w1 off = rdU32At w2 off := by
  simp [rdU32At, rdU8, h off (by omega), h (off + 1) (by omega),
    h (off + 2) (by omega), h (off + 3) (by omega)]

@[expose] public def wrU32Bytes (wmem : List UInt8) (off : Nat) (v : BitVec 32) : List UInt8 :=
  List.take off wmem ++
    [UInt8.ofBitVec (BitVec.setWidth 8 v),
     UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 8)),
     UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 16)),
     UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 24))] ++
    List.drop (off + 4) wmem

public theorem wrU32Bytes_length {wmem : List UInt8} {off : Nat} {v : BitVec 32}
    (hoff : off + 4 ≤ wmem.length) :
    (wrU32Bytes wmem off v).length = wmem.length := by
  simp [wrU32Bytes, List.length_take, List.length_drop]; omega

public theorem wrU32Bytes_getElem?_ne {wmem : List UInt8} {off : Nat} {v : BitVec 32}
    (hoff : off + 4 ≤ wmem.length) {i : Nat} (hi : i < off ∨ off + 4 ≤ i) :
    (wrU32Bytes wmem off v)[i]? = wmem[i]? := by
  unfold wrU32Bytes
  have htlen : (List.take off wmem).length = off := List.length_take_of_le (by omega)
  rcases hi with hlt | hge
  · rw [List.append_assoc, List.getElem?_append_left (by simp [htlen]; omega)]
    rw [List.getElem?_take_of_lt hlt]
  · have hlen1 : (List.take off wmem ++
        [UInt8.ofBitVec (BitVec.setWidth 8 v),
         UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 8)),
         UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 16)),
         UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 24))]).length = off + 4 := by
      simp [htlen]
    rw [List.getElem?_append_right (by rw [hlen1]; exact hge), hlen1, List.getElem?_drop]
    congr 1; omega

private theorem wrU32Bytes_getElem?_in {wmem : List UInt8} {off : Nat} {v : BitVec 32}
    (hoff : off + 4 ≤ wmem.length) :
    (wrU32Bytes wmem off v)[off]? = some (UInt8.ofBitVec (BitVec.setWidth 8 v)) ∧
    (wrU32Bytes wmem off v)[off + 1]? = some (UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 8))) ∧
    (wrU32Bytes wmem off v)[off + 2]? = some (UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 16))) ∧
    (wrU32Bytes wmem off v)[off + 3]? = some (UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 24))) := by
  have htlen : (List.take off wmem).length = off := List.length_take_of_le (by omega)
  have hlen1 : (List.take off wmem ++
      [UInt8.ofBitVec (BitVec.setWidth 8 v),
       UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 8)),
       UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 16)),
       UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 24))]).length = off + 4 := by
    simp [htlen]
  unfold wrU32Bytes
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [List.getElem?_append_left (by rw [hlen1]; omega),
      List.getElem?_append_right (by simp [htlen]), htlen, Nat.sub_self]; rfl
  · rw [List.getElem?_append_left (by rw [hlen1]; omega),
      List.getElem?_append_right (by rw [htlen]; omega), htlen,
      show off + 1 - off = 1 by omega]; rfl
  · rw [List.getElem?_append_left (by rw [hlen1]; omega),
      List.getElem?_append_right (by rw [htlen]; omega), htlen,
      show off + 2 - off = 2 by omega]; rfl
  · rw [List.getElem?_append_left (by rw [hlen1]; omega),
      List.getElem?_append_right (by rw [htlen]; omega), htlen,
      show off + 3 - off = 3 by omega]; rfl

public theorem rdU32At_wrU32Bytes_self {wmem : List UInt8} {off : Nat} {v : BitVec 32}
    (hoff : off + 4 ≤ wmem.length) :
    rdU32At (wrU32Bytes wmem off v) off = v := by
  obtain ⟨h0, h1, h2, h3⟩ := wrU32Bytes_getElem?_in (v := v) hoff
  have hv : v.toNat < 4294967296 := v.isLt
  apply BitVec.eq_of_toNat_eq
  simp only [rdU32At, rdU8, h0, h1, h2, h3, Option.getD_some, UInt8.toNat_ofBitVec,
    BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  have hp8 : (2 ^ 8 : Nat) = 256 := rfl
  have hp16 : (2 ^ 16 : Nat) = 65536 := rfl
  have hp24 : (2 ^ 24 : Nat) = 16777216 := rfl
  have hp32 : (2 ^ 32 : Nat) = 4294967296 := rfl
  rw [hp8, hp16, hp24, hp32]
  omega

public theorem rdU32At_wrU32Bytes_of_disjoint {wmem : List UInt8} {off j : Nat} {v : BitVec 32}
    (hoff : off + 4 ≤ wmem.length) (hdisj : j + 4 ≤ off ∨ off + 4 ≤ j) :
    rdU32At (wrU32Bytes wmem off v) j = rdU32At wmem j := by
  have heq : ∀ k < 4, (wrU32Bytes wmem off v)[j + k]? = wmem[j + k]? := fun k hk =>
    wrU32Bytes_getElem?_ne hoff (by omega)
  have h0 : (wrU32Bytes wmem off v)[j]? = wmem[j]? := by simpa using heq 0 (by omega)
  simp [rdU32At, rdU8, h0, heq 1 (by omega), heq 2 (by omega), heq 3 (by omega)]

public theorem toBytes4_bv32 (v : BitVec 32) :
    Int.toBytes 4 v.toInt =
      [UInt8.ofBitVec (BitVec.setWidth 8 v),
       UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 8)),
       UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 16)),
       UInt8.ofBitVec (BitVec.setWidth 8 (v >>> 24))] := by
  have hu8 : ∀ n : Nat, (UInt8.ofNat n).toNat = n % 256 := fun n => by
    change (BitVec.ofNat 8 n).toNat = n % 256
    simp [BitVec.toNat_ofNat]
  simp only [Int.toBytes, Int.take, List.cons.injEq, and_true]
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (UInt8.ofNat _).toNat = (UInt8.ofBitVec _).toNat
    rw [hu8, UInt8.toNat_ofBitVec, BitVec.toNat_setWidth, BitVec.toInt_eq_toNat_cond]
    split <;> omega
  all_goals
    apply UInt8.eq_of_toBitVec_eq; apply BitVec.eq_of_toNat_eq
    change (UInt8.ofNat _).toNat = (UInt8.ofBitVec _).toNat
    rw [hu8, UInt8.toNat_ofBitVec, BitVec.toNat_setWidth, BitVec.toNat_ushiftRight,
      Nat.shiftRight_eq_div_pow, BitVec.toInt_eq_toNat_cond]
    split <;> omega

public theorem take_toBytes4_drop_eq_wrU32Bytes {wmem : List UInt8} {off : Nat} (v : BitVec 32) :
    List.take off wmem ++ Int.toBytes 4 v.toInt ++ List.drop (off + 4) wmem =
      wrU32Bytes wmem off v := by
  rw [toBytes4_bv32, wrU32Bytes]

public theorem got_mask_sound_set {wmem : List UInt8} {baseOff gmOff nBase b0 mask : Nat}
    {F_cur : List (List Nat)}
    (hb0 : b0 < nBase) (hBaseBnd : baseOff + 32 * nBase ≤ gmOff)
    (hGmBnd : gmOff + 4 * nBase ≤ wmem.length)
    (hkLe5 : ∀ b < nBase, baseRecKind wmem baseOff b = 2 ∨ baseRecKind wmem baseOff b = 3 →
      baseRecK wmem baseOff b ≤ 5)
    (hSound : GotMaskSound wmem baseOff gmOff nBase F_cur)
    (hKnd : baseRecKind wmem baseOff b0 = 2 ∨ baseRecKind wmem baseOff b0 = 3)
    (hMaskLt : mask < 2 ^ baseRecK wmem baseOff b0)
    (hPop : (swarPopcnt32 (BitVec.ofNat 32 mask) &&& 1#32).toNat =
      (baseRecRhs wmem baseOff b0).toNat ^^^ 1)
    (hEnt : (cnfOfClauses F_cur).EntailsClause
      (cnfClause (xorMaskClause (baseRecVars wmem baseOff b0) mask))) :
    GotMaskSound
      (wrU32Bytes wmem (gmOff + 4 * b0)
        (rdU32At wmem (gmOff + 4 * b0) ||| (1#32 <<< BitVec.ofNat 32 mask)))
      baseOff gmOff nBase F_cur := by
  let w' := wrU32Bytes wmem (gmOff + 4 * b0)
    (rdU32At wmem (gmOff + 4 * b0) ||| (1#32 <<< BitVec.ofNat 32 mask))
  have hb0_4 : 4 * b0 + 4 ≤ 4 * nBase := by omega
  have hoff : gmOff + 4 * b0 + 4 ≤ wmem.length := by omega
  have hpre : ∀ i < gmOff, w'[i]? = wmem[i]? := fun i hi =>
    wrU32Bytes_getElem?_ne hoff (Or.inl (by omega))
  have hbaseRecEq : ∀ b < nBase, baseRecKind w' baseOff b = baseRecKind wmem baseOff b ∧
      baseRecK w' baseOff b = baseRecK wmem baseOff b ∧
      baseRecRhs w' baseOff b = baseRecRhs wmem baseOff b := by
    intro b hb
    have h32 := Nat.mul_le_mul_left 32 (by omega : b + 1 ≤ nBase)
    have hrecBnd : baseOff + 32 * b + 3 ≤ gmOff := by omega
    refine ⟨?_, ?_, ?_⟩
    · simp only [baseRecKind]; rw [rdU8_eq_of_lt hpre (off := baseOff + 32 * b) (by omega)]
    · simp only [baseRecK]; rw [rdU8_eq_of_lt hpre (off := baseOff + 32 * b + 1) (by omega)]
    · simp only [baseRecRhs]; rw [rdU8_eq_of_lt hpre (off := baseOff + 32 * b + 2) (by omega)]
  have hvarsEq : ∀ b < nBase, baseRecKind wmem baseOff b = 2 ∨ baseRecKind wmem baseOff b = 3 →
      baseRecVars w' baseOff b = baseRecVars wmem baseOff b := by
    intro b hb hkb
    have hk5 := hkLe5 b hb hkb
    have h32 := Nat.mul_le_mul_left 32 (by omega : b + 1 ≤ nBase)
    have hkeq := (hbaseRecEq b hb).2.1
    dsimp only [baseRecVars]
    have hkeq' : (rdU8 w' (baseOff + 32 * b + 1)).toNat =
        (rdU8 wmem (baseOff + 32 * b + 1)).toNat := hkeq
    rw [hkeq']
    apply List.map_congr_left
    intro t ht
    rw [List.mem_range] at ht
    have htl : t < baseRecK wmem baseOff b := ht
    exact congrArg BitVec.toNat (rdU32At_eq_of_lt hpre (by omega))
  dsimp only [GotMaskSound]
  intro b hb hkb' midx hmidx hbit
  obtain ⟨hkndE, hkE, hrhsE⟩ := hbaseRecEq b hb
  have hkb : baseRecKind wmem baseOff b = 2 ∨ baseRecKind wmem baseOff b = 3 := by
    change baseRecKind w' baseOff b = 2 ∨ baseRecKind w' baseOff b = 3 at hkb'
    rwa [hkndE] at hkb'
  have hvars := hvarsEq b hb hkb
  have hkE' : baseRecK w' baseOff b = baseRecK wmem baseOff b := hkE
  have hrhsE' : baseRecRhs w' baseOff b = baseRecRhs wmem baseOff b := hrhsE
  rw [hkE'] at hmidx; rw [hrhsE']; rw [hvars]
  by_cases hbe : b = b0
  · subst hbe
    rw [rdU32At_wrU32Bytes_self hoff] at hbit
    have hk5 : baseRecK wmem baseOff b ≤ 5 := hkLe5 b hb hkb
    have hpow : 2 ^ baseRecK wmem baseOff b ≤ 32 := Nat.pow_le_pow_right (by decide) hk5
    have hmask32 : mask < 32 := Nat.lt_of_lt_of_le hMaskLt hpow
    have hmidx32 : midx < 32 := Nat.lt_of_lt_of_le hmidx hpow
    have hshl : (1#32 <<< BitVec.ofNat 32 mask).getLsbD midx = decide (midx = mask) := by
      have hshl_nat : (1#32 <<< BitVec.ofNat 32 mask) = BitVec.ofNat 32 (2 ^ mask) := by
        apply BitVec.eq_of_toNat_eq
        have hp32 : 2 ^ mask < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) hmask32
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hp32]
        rw [show (1#32 <<< BitVec.ofNat 32 mask).toNat =
            (1#32 <<< (BitVec.ofNat 32 mask).toNat).toNat from rfl,
          BitVec.toNat_shiftLeft, show (BitVec.ofNat 32 mask).toNat = mask from
            by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : mask < 2 ^ 32)],
          show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.one_mul,
          Nat.mod_eq_of_lt hp32]
      rw [hshl_nat, BitVec.getLsbD_ofNat]
      simp only [hmidx32, decide_true, Bool.true_and, Nat.testBit_two_pow]
      exact decide_eq_decide.mpr eq_comm
    rw [BitVec.getLsbD_or, hshl] at hbit
    cases hme : decide (midx = mask)
    · rw [hme, Bool.or_false] at hbit
      exact hSound b hb hkb midx hmidx hbit
    · have hmeq : midx = mask := of_decide_eq_true hme
      subst hmeq
      exact ⟨hPop, hEnt⟩
  · rw [rdU32At_wrU32Bytes_of_disjoint hoff (by omega)] at hbit
    exact hSound b hb hkb midx hmidx hbit

public theorem bv32_and_524288_eq_zero {x : BitVec 32}
    (h : x &&& (524288#32 ||| 4194304#32) = 0#32) : x &&& 524288#32 = 0#32 := by
  have h1 := congrArg (· &&& 524288#32) h
  have hm : (524288#32 ||| 4194304#32) &&& 524288#32 = 524288#32 := by decide
  rw [BitVec.and_assoc, hm] at h1
  simpa using h1

public theorem baseRec_frame_eq {wmem wmem_c : List UInt8} {baseOff gmOff b0 : Nat}
    (hEqLt : ∀ k < gmOff, wmem_c[k]? = wmem[k]?) (hb : baseOff + 32 * b0 + 32 ≤ gmOff)
    (hk5 : baseRecK wmem baseOff b0 ≤ 5) :
    baseRecKind wmem_c baseOff b0 = baseRecKind wmem baseOff b0 ∧
    baseRecK wmem_c baseOff b0 = baseRecK wmem baseOff b0 ∧
    baseRecRhs wmem_c baseOff b0 = baseRecRhs wmem baseOff b0 ∧
    baseRecVars wmem_c baseOff b0 = baseRecVars wmem baseOff b0 := by
  have hknd : baseRecKind wmem_c baseOff b0 = baseRecKind wmem baseOff b0 := by
    dsimp only [baseRecKind]; rw [rdU8_eq_of_lt hEqLt (by omega)]
  have hkk : baseRecK wmem_c baseOff b0 = baseRecK wmem baseOff b0 := by
    dsimp only [baseRecK]; rw [rdU8_eq_of_lt hEqLt (by omega)]
  have hrhs : baseRecRhs wmem_c baseOff b0 = baseRecRhs wmem baseOff b0 := by
    dsimp only [baseRecRhs]; rw [rdU8_eq_of_lt hEqLt (by omega)]
  have hvars : baseRecVars wmem_c baseOff b0 = baseRecVars wmem baseOff b0 := by
    dsimp only [baseRecVars]; dsimp only [baseRecK] at hkk hk5; rw [hkk]
    apply List.map_congr_left; intro t ht; rw [List.mem_range] at ht
    rw [rdU32At_eq_of_lt hEqLt (by omega)]
  exact ⟨hknd, hkk, hrhs, hvars⟩

public theorem mem_xorMaskClause_of_eq {wmem : List UInt8} {baseOff b : Nat}
    {t32 lit mask : BitVec 32} (hkLe : baseRecK wmem baseOff b ≤ 5)
    (ht : t32.toNat < baseRecK wmem baseOff b)
    (hVar : (lit >>> 1#32) = rdU32At wmem (baseOff + 32 * b + 12 + 4 * t32.toNat))
    (hPol : (lit &&& 1#32) = (mask >>> (t32.toNat % 32) &&& 1#32)) :
    lit.toNat ∈ xorMaskClause (baseRecVars wmem baseOff b) mask.toNat := by
  dsimp only [xorMaskClause]
  rw [List.mem_map]
  dsimp only [baseRecK] at ht
  refine ⟨t32.toNat, ?_, ?_⟩
  · rw [List.mem_range]; dsimp only [baseRecVars]
    simpa [List.length_map, List.length_range] using ht
  · have hk : (baseRecVars wmem baseOff b)[t32.toNat]?.getD 0 =
        (rdU32At wmem (baseOff + 32 * b + 12 + 4 * t32.toNat)).toNat := by
      dsimp only [baseRecVars]; simp [ht]
    rw [hk]
    have hVarNat : lit.toNat / 2 =
        (rdU32At wmem (baseOff + 32 * b + 12 + 4 * t32.toNat)).toNat := by
      have hbv := congrArg BitVec.toNat hVar
      have hdiv : (lit >>> 1#32).toNat = lit.toNat / 2 := by simp [Nat.shiftRight_eq_div_pow]
      omega
    have ht32 : t32.toNat < 32 := by dsimp only [baseRecK] at hkLe; omega
    have hPolNat : lit.toNat % 2 = (mask.toNat >>> t32.toNat) % 2 := by
      have hbv := congrArg BitVec.toNat hPol
      rw [BitVec.toNat_and, BitVec.toNat_and, BitVec.toNat_ushiftRight,
        show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt ht32,
        Nat.and_one_is_mod, Nat.and_one_is_mod] at hbv
      exact hbv
    rw [← hVarNat]; dsimp only [mkLit]
    cases hbit : ((mask.toNat >>> t32.toNat) % 2 == 1) <;> simp_all <;> omega

public theorem cev_arenaRefs_zero {F_cur : List (List Nat)} {h : FullHdr} {vs : ArrVals}
    (hAr : ArenaClausesInv F_cur h.cur_vars.toNat h.arena_len.toNat vs.arena)
    (hLen : 3 ≤ h.arena_len.toNat) :
    0 ∈ arenaClauseRefs vs.arena h.arena_len.toNat :=
  arenaClauseRefs_zero_mem hAr (by omega)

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
  refine ⟨by omega, hB.2, fun h3 => ?_⟩
  rcases arenaClauseRefs_next_mem hAr hr with hend | hmem
  · omega
  · exact hmem

/-! ## 3. Variable-Matching Inner Loop (`vgCevMatchVarExpr` & `cev_match_var_wp`) -/

@[expose] public def vgCevMatchVarExpr (memBase recAddr : Val i64)
    (k32 mask32 lit32 v32 seen32 : Val i32)
    (outJ : Cont [i32, Ty.bool, i32]) : Expr Val Cont [Ty.bool] :=
  Expr.group (sig := [[i32]])
    (fun Js_4 => Blocks.cons
      (fun p_87 =>
        Expr.let_ ⟨OpCode.cmp CmpOp.ult i32 Ty.bool, (Arg.var p_87.fst, Arg.var k32, ())⟩
          fun p_88 =>
        Expr.jnz (Arg.var p_88.fst)
          (Expr.let_ ⟨OpCode.add i64, (Arg.var recAddr, Arg.imm 12, ())⟩ fun p =>
          Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_87.fst, ())⟩ fun p_89 =>
          Expr.let_ ⟨OpCode.mul i64, (Arg.var p_89.fst, Arg.imm 4, ())⟩ fun p_90 =>
          Expr.let_ ⟨OpCode.add i64, (Arg.var p.fst, Arg.var p_90.fst, ())⟩ fun p =>
          Expr.call (as := [i64, i64]) (bs := [i32]) "vg_rd32"
            (Arg.var memBase, Arg.var p.fst, ()) fun p =>
          Expr.let_ ⟨OpCode.cmp CmpOp.eq i32 Ty.bool, (Arg.var p.fst, Arg.var v32, ())⟩ fun p =>
          Expr.jnz (Arg.var p.fst)
            (Expr.let_ ⟨OpCode.and i32, (Arg.var lit32, Arg.imm 1, ())⟩ fun p =>
            Expr.let_ ⟨OpCode.lshr i32, (Arg.var mask32, Arg.var p_87.fst, ())⟩ fun p_91 =>
            Expr.let_ ⟨OpCode.and i32, (Arg.var p_91.fst, Arg.imm 1, ())⟩ fun p_92 =>
            Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 Ty.bool, (Arg.var p.fst, Arg.var p_92.fst, ())⟩
              fun p =>
            Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm false, ()))
              (Expr.let_ ⟨OpCode.shl i32, (Arg.imm 1, Arg.var p_87.fst, ())⟩ fun p =>
              Expr.let_ ⟨OpCode.or i32, (Arg.var seen32, Arg.var p.fst, ())⟩ fun p =>
              Expr.jump outJ (Arg.var p.fst, Arg.imm true, Arg.var p_87.fst, ())))
            (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_87.fst, ())⟩ fun p =>
            Expr.let_ ⟨OpCode.add i64, (Arg.var p.fst, Arg.imm 1, ())⟩ fun p =>
            Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var p.fst, ())⟩ fun p =>
            Expr.jump Js_4.fst (Arg.var p.fst, ())))
          (Expr.jump outJ (Arg.var seen32, Arg.imm false, Arg.var p_87.fst, ())))
      Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, ())

public theorem cev_match_var_wp {Γ : Env} (hRd32 : Γ.Has "vg_rd32" vgRd32Spec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp memBase recAddr : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {wmem wmem_c : List UInt8} {baseOff gmOff nBase b : Nat}
    {R : Mem 64 → Prop} {ml : Mem 64}
    {k32 mask32 lit32 v32 seen32 : BitVec 32} {outJ : Cont [i32, Ty.bool, i32]}
    {Q : Post [.bool]} {X : XPost}
    (_hx : XgHdrInv F0 F_cur hp h ext vs)
    (hwclen : wmem_c.length = wmem.length)
    (hEqLt : ∀ k < gmOff, wmem_c[k]? = wmem[k]?)
    (hGmBound : baseOff + 32 * nBase ≤ gmOff)
    (hGmCap : gmOff ≤ wmem.length) (hw64 : wmem_c.length < 2 ^ 64)
    (hbLt : b < nBase) (hkLe5 : baseRecK wmem baseOff b ≤ 5)
    (hRecAddr : recAddr.toNat = baseOff + 32 * b)
    (hkEq : k32.toNat = baseRecK wmem baseOff b)
    (hvEq : v32 = lit32 >>> 1#32)
    (hm_c : CevMemInv hp h ext vs memBase R wmem_c ml)
    (hFail : Q (false, ()) ml)
    (hOut : ∀ newSeen (found : Bool) tOut,
      (found = true → lit32.toNat ∈ xorMaskClause (baseRecVars wmem baseOff b) mask32.toNat) →
      outJ (newSeen, found, tOut, ()) ml) :
    wp Γ Q X (vgCevMatchVarExpr memBase recAddr k32 mask32 lit32 v32 seen32 outJ) ml := by
  subst hvEq
  let k := baseRecK wmem baseOff b
  let Inv : Tup Val [i32] → Mem 64 → Prop := fun (t32, ()) m_t =>
    m_t = ml ∧ t32.toNat ≤ k
  dsimp only [vgCevMatchVarExpr]
  refine wp_loop_inv Inv (fun (t32, ()) _ => k - t32.toNat) ?_ ?_
  · intro _ hJ
    sym =>
      fsteps_nogrp
      ftactic => exact ⟨rfl, Nat.zero_le _⟩
  · rintro _ ⟨t32, ⟨⟩⟩ m_t ⟨rfl, htLe⟩ hTRec
    rw [Blocks.get_here]; dsimp only
    sym =>
      fsteps_nogrp
      · ftactic =>
          have htLt : t32.toNat < k := by
            have hlt : t32.toNat < k32.toNat := by assumption
            omega
          have hOffT : (recAddr + 12 + BitVec.setWidth 64 t32 * 4).toNat =
              baseOff + 32 * b + 12 + 4 * t32.toNat := by
            have ht32 : t32.toNat < 2 ^ 32 := BitVec.isLt _
            have h12 : (12 : BitVec 64).toNat = 12 := rfl
            have h4 : (4 : BitVec 64).toNat = 4 := rfl
            rw [BitVec.toNat_add, BitVec.toNat_add, hRecAddr, BitVec.toNat_mul,
              BitVec.toNat_setWidth, h12, h4,
              Nat.mod_eq_of_lt (by omega : t32.toNat < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : t32.toNat * 4 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
            omega
          refine cev_vg_rd32 hRd32 (by rw [hOffT]; omega) hw64 hm_c ?_
          rw [hOffT]
          have hRdEq : rdU32At wmem_c (baseOff + 32 * b + 12 + 4 * t32.toNat) =
              rdU32At wmem (baseOff + 32 * b + 12 + 4 * t32.toNat) :=
            rdU32At_eq_of_lt hEqLt (by omega)
          rw [hRdEq]
          sym =>
            fsteps_nogrp
            · ftactic =>
                intro _
                have hVarEq : rdU32At wmem (baseOff + 32 * b + 12 + 4 * t32.toNat) =
                    lit32 >>> 1#32 := by assumption
                have hPolEq : (lit32 &&& 1#32) = (mask32 >>> t32 &&& 1#32) := by
                  have hne : ¬ (lit32 &&& 1#32) ≠ (mask32 >>> t32 &&& 1#32) := by grind
                  exact Classical.not_not.mp hne
                have hPolMod : (mask32 >>> t32 &&& 1#32) =
                    (mask32 >>> (t32.toNat % 32) &&& 1#32) := by
                  congr 1; apply BitVec.eq_of_toNat_eq
                  simp [BitVec.toNat_ushiftRight, Nat.mod_eq_of_lt (by omega : t32.toNat < 32)]
                exact mem_xorMaskClause_of_eq hkLe5 htLt hVarEq.symm (hPolEq.trans hPolMod)
            · ftactic =>
                have htInc : (BitVec.setWidth 32 (BitVec.setWidth 64 t32 + 1)).toNat =
                    t32.toNat + 1 := by
                  have ht32 : t32.toNat < 2 ^ 32 := BitVec.isLt _
                  have h1 : (1 : BitVec 64).toNat = 1 := rfl
                  rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_setWidth, h1,
                    Nat.mod_eq_of_lt (by omega : t32.toNat < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : t32.toNat + 1 < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : t32.toNat + 1 < 2 ^ 32)]
                rw [htInc]; omega
            · ftactic =>
                have htInc : (BitVec.setWidth 32 (BitVec.setWidth 64 t32 + 1)).toNat =
                    t32.toNat + 1 := by
                  have ht32 : t32.toNat < 2 ^ 32 := BitVec.isLt _
                  have h1 : (1 : BitVec 64).toNat = 1 := rfl
                  rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_setWidth, h1,
                    Nat.mod_eq_of_lt (by omega : t32.toNat < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : t32.toNat + 1 < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : t32.toNat + 1 < 2 ^ 32)]
                exact ⟨rfl, by rw [htInc]; omega⟩
      · ftactic => intro hf; exact Bool.noConfusion hf

/-! ## 4. Clause-Literal Scan Loop (`vgCevScanLitsExpr` & `cev_scan_lits_wp`) -/

@[expose] public def vgCevScanLitsExpr (hp memBase recAddr nCev64 cref64 i64v : Val i64)
    (h : FullHdr) (sz32 k32 mask32 targetCref32 : Val i32)
    (outerJ : Cont [i64, i64, i32]) : Expr Val Cont [.bool] :=
  Expr.group (sig := [[i32, i32]])
    (fun Js_3 => Blocks.cons
      (fun p_67 =>
        Expr.let_ ⟨OpCode.cmp CmpOp.ult i32 Ty.bool, (Arg.var p_67.snd.fst, Arg.var sz32, ())⟩
          fun p_68 =>
        Expr.jnz (Arg.var p_68.fst)
          (Expr.let_ ⟨OpCode.add i64, (Arg.var cref64, Arg.imm 3, ())⟩ fun p_69 =>
          Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_67.snd.fst, ())⟩ fun p_70 =>
          Expr.let_ ⟨OpCode.add i64, (Arg.var p_69.fst, Arg.var p_70.fst, ())⟩ fun p_71 =>
          Expr.let_ ⟨OpCode.mul i64, (Arg.var p_71.fst, Arg.imm 4, ())⟩ fun p_72 =>
          Expr.let_ ⟨OpCode.add i64, (Arg.var h.arena, Arg.var p_72.fst, ())⟩ fun p_73 =>
          Expr.load i32 (Arg.var p_73.fst) fun ld_8 =>
          Expr.let_ ⟨OpCode.lshr i32, (Arg.var ld_8, Arg.imm 1, ())⟩ fun p_74 =>
          Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_74.fst, ())⟩ fun p_75 =>
          Expr.let_ ⟨OpCode.cmp CmpOp.uge i64 Ty.bool, (Arg.var p_75.fst, Arg.var h.cur_vars, ())⟩
            fun p_76 =>
          Expr.jnz (Arg.var p_76.fst) (Expr.ret (Arg.imm false, ()))
            (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var ld_8, ())⟩ fun p_77 =>
            Expr.let_ ⟨OpCode.add i64, (Arg.var h.values, Arg.var p_77.fst, ())⟩ fun p_78 =>
            Expr.load i8 (Arg.var p_78.fst) fun ld =>
            Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p_79 =>
            Expr.let_ ⟨OpCode.sext 8 32, (Arg.var ld, ())⟩ fun p_80 =>
            Expr.let_ ⟨OpCode.sext 8 32, (Arg.var p_79.fst, ())⟩ fun p_81 =>
            Expr.let_
              ⟨OpCode.cmp CmpOp.sgt i32 Ty.bool, (Arg.var p_80.fst, Arg.var p_81.fst, ())⟩
              fun p_82 =>
            Expr.jnz (Arg.var p_82.fst) (Expr.ret (Arg.imm false, ()))
              (Expr.group (sig := [[i32]])
                (fun Js => Blocks.cons
                  (fun p =>
                    Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_67.snd.fst, ())⟩ fun p_83 =>
                    Expr.let_ ⟨OpCode.add i64, (Arg.var p_83.fst, Arg.imm 1, ())⟩ fun p_84 =>
                    Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var p_84.fst, ())⟩ fun p_85 =>
                    Expr.jump Js_3.fst (Arg.var p.fst, Arg.var p_85.fst, ()))
                  Blocks.nil)
                fun Js =>
                Expr.let_ ⟨OpCode.trunc 32 8, (Arg.imm 0, ())⟩ fun p_83 =>
                Expr.let_ ⟨OpCode.sext 8 32, (Arg.var ld, ())⟩ fun p_84 =>
                Expr.let_ ⟨OpCode.sext 8 32, (Arg.var p_83.fst, ())⟩ fun p_85 =>
                Expr.let_
                  ⟨OpCode.cmp CmpOp.eq i32 Ty.bool, (Arg.var p_84.fst, Arg.var p_85.fst, ())⟩
                  fun p_86 =>
                Expr.jnz (Arg.var p_86.fst)
                  (Expr.group (sig := [[i32, Ty.bool, i32]])
                    (fun Js_4 => Blocks.cons
                      (fun p =>
                        Expr.jnz (Arg.var p.snd.fst)
                          (Expr.jump Js.fst (Arg.var p.fst, ()))
                          (Expr.ret (Arg.imm false, ())))
                      Blocks.nil)
                    fun Js_4 =>
                    vgCevMatchVarExpr memBase recAddr k32 mask32 ld_8 p_74.fst p_67.fst
                      Js_4.fst)
                  (Expr.jump Js.fst (Arg.var p_67.fst, ())))))
          (Expr.let_ ⟨OpCode.shl i32, (Arg.imm 1, Arg.var k32, ())⟩ fun p =>
          Expr.let_ ⟨OpCode.sub i32, (Arg.var p.fst, Arg.imm 1, ())⟩ fun p =>
          Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 Ty.bool, (Arg.var p_67.fst, Arg.var p.fst, ())⟩
            fun p =>
          Expr.jnz (Arg.var p.fst) (Expr.ret (Arg.imm false, ()))
            (Expr.let_ ⟨OpCode.add i64, (Arg.var i64v, Arg.imm 1, ())⟩ fun p =>
            Expr.let_ ⟨OpCode.trunc 64 32, (Arg.var cref64, ())⟩ fun p_69 =>
            Expr.call (as := [i64, i32]) (bs := [i32]) "kissat_arena_next"
              (Arg.var hp, Arg.var p_69.fst, ()) fun p_70 =>
            Expr.let_ ⟨OpCode.zext 32 64, (Arg.var p_70.fst, ())⟩ fun p_71 =>
            Expr.let_ ⟨OpCode.cmp CmpOp.ule i64 Ty.bool, (Arg.var p_71.fst, Arg.var cref64, ())⟩
              fun p_72 =>
            Expr.jnz (Arg.var p_72.fst)
              (Expr.let_ ⟨OpCode.cmp CmpOp.ult i64 Ty.bool, (Arg.var p.fst, Arg.var nCev64, ())⟩
                fun p_73 =>
                Expr.jnz (Arg.var p_73.fst) (Expr.ret (Arg.imm false, ()))
                  (Expr.jump outerJ
                    (Arg.var p_71.fst, Arg.var p.fst, Arg.var targetCref32, ())))
              (Expr.jump outerJ (Arg.var p_71.fst, Arg.var p.fst, Arg.var targetCref32, ())))))
      Blocks.nil)
    fun Js => Expr.jump Js.fst (Arg.imm 0, Arg.imm 0, ())

public theorem cev_scan_lits_wp {Γ : Env} (hRd32 : Γ.Has "vg_rd32" vgRd32Spec)
    (hNext : Γ.Has "kissat_arena_next" arenaNextSpec)
    {F0 : CNF Nat} {F_cur : List (List Nat)} {hp memBase recAddr : BitVec 64}
    {h : FullHdr} {ext : List (BitVec 64)} {vs : ArrVals}
    {wmem wmem_c : List UInt8} {baseOff gmOff nBase b nCev : Nat}
    {R : Mem 64 → Prop} {ml : Mem 64}
    {cref64 i64v : BitVec 64} {sz32 k32 mask32 targetCref32 : BitVec 32}
    {outerJ : Cont [i64, i64, i32]} {Q : Post [.bool]} {X : XPost}
    (hx : XgHdrInv F0 F_cur hp h ext vs)
    (hwclen : wmem_c.length = wmem.length)
    (hEqLt : ∀ k < gmOff, wmem_c[k]? = wmem[k]?)
    (hGmBound : baseOff + 32 * nBase ≤ gmOff)
    (hGmCap : gmOff ≤ wmem.length) (hw64 : wmem_c.length < 2 ^ 64)
    (hbLt : b < nBase) (hkLe5 : baseRecK wmem baseOff b ≤ 5)
    (hRecAddr : recAddr.toNat = baseOff + 32 * b)
    (hkEq : k32.toNat = baseRecK wmem baseOff b)
    (hCrefInRefs : cref64.toNat ∈ arenaClauseRefs vs.arena h.arena_len.toNat)
    (hNotGarb : arenaClauseGarb vs.arena cref64.toNat = false)
    (hSzEq : sz32.toNat = arenaClauseSize vs.arena cref64.toNat)
    (hCrefSzBound : cref64.toNat + 3 + sz32.toNat ≤ h.arena_len.toNat)
    (hm_c : CevMemInv hp h ext vs memBase R wmem_c ml)
    (hFail : Q (false, ()) ml)
    (hEntailsToSound :
      (cnfOfClauses F_cur).EntailsClause
        (cnfClause (xorMaskClause (baseRecVars wmem baseOff b) mask32.toNat)) →
      GotMaskSound wmem_c baseOff gmOff nBase F_cur)
    (hOuter : GotMaskSound wmem_c baseOff gmOff nBase F_cur →
      ∀ nxt : Nat, nxt = arenaNextOff vs.arena h.arena_len.toNat cref64.toNat →
        nxt ≤ h.arena_len.toNat → cref64.toNat < nxt →
        outerJ (BitVec.setWidth 64 (BitVec.ofNat 32 nxt), i64v + 1#64, targetCref32, ()) ml) :
    wp Γ Q X (vgCevScanLitsExpr hp memBase recAddr (BitVec.ofNat 64 nCev) cref64 i64v
      h sz32 k32 mask32 targetCref32 outerJ) ml := by
  have hArenaCap : h.arena_len.toNat < 2 ^ 29 := by
    have := hx.bounds.dense.arena_len_le
    have := hx.bounds.dense.arena_cap_lt
    unfold dimacsBound at this; omega
  have hArenaLen : vs.arena.length = h.arena_cap.toNat := hx.lens .arena (by decide)
  have hArenaArr : h.arena_len.toNat ≤ vs.arena.length := by
    rw [hArenaLen]; exact hx.bounds.dense.arena_len_le
  have hValsLen : vs.values.length = 2 * h.max_vars.toNat := hx.lens .values (by decide)
  have hCurVarsLe : h.cur_vars.toNat ≤ h.max_vars.toNat := hx.bounds.dense.cur_vars_le
  have hCurVarsCap : h.cur_vars.toNat < 2 ^ 29 := by
    have := hx.bounds.dense.max_vars_lt
    unfold dimacsBound at this; omega
  let sz := sz32.toNat
  let lits := arenaClauseLits vs.arena cref64.toNat
  have hLitsLen : lits.length = sz := by
    dsimp only [lits, arenaClauseLits, sz]
    rw [List.length_map, List.length_take, List.length_drop, ← hSzEq]
    omega
  let Inv : Tup Val [i32, i32] → Mem 64 → Prop := fun (seen32, j32, ()) mj =>
    mj = ml ∧ j32.toNat ≤ sz ∧
    ∀ r < j32.toNat,
      lits[r]?.getD 0 < 2 * h.cur_vars.toNat ∧
      (vs.values[lits[r]?.getD 0]?.getD 0#8 = 255#8 ∨
        lits[r]?.getD 0 ∈ xorMaskClause (baseRecVars wmem baseOff b) mask32.toNat)
  dsimp only [vgCevScanLitsExpr]
  refine wp_loop_inv Inv (fun (_, j32, ()) _ => sz - j32.toNat) ?_ ?_
  · intro _ hJ
    sym =>
      fsteps_nogrp
      ftactic => exact ⟨rfl, Nat.zero_le _, fun _ h0 => absurd h0 (Nat.not_lt_zero _)⟩
  · rintro _ ⟨seen32, j32, ⟨⟩⟩ mj ⟨rfl, hjLe, hjOk⟩ hJRec
    rw [Blocks.get_here]; dsimp only
    have hm_unfold := hm_c
    unfold CevMemInv CevCarvedMem at hm_unfold
    sym =>
      fsteps_nogrp
      · ftactic =>
          have hjLt : j32.toNat < sz := by assumption
          have hIdxArena : cref64.toNat + 3 + j32.toNat < vs.arena.length := by omega
          have hArenaOff : ((cref64 + 3#64 + BitVec.setWidth 64 j32) * 4#64).toNat =
              4 * (cref64.toNat + 3 + j32.toNat) := by
            have hj32 : j32.toNat < 2 ^ 32 := BitVec.isLt _
            have hCrefLt : cref64.toNat ≤ h.arena_len.toNat := by omega
            have h3 : (3#64 : BitVec 64).toNat = 3 := rfl
            have h4 : (4#64 : BitVec 64).toNat = 4 := rfl
            rw [BitVec.toNat_mul, BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_setWidth,
              h3, h4, Nat.mod_eq_of_lt (by omega : j32.toNat < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : cref64.toNat + 3 < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : cref64.toNat + 3 + j32.toNat < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega)]; omega
          have hArenaDiv : ((cref64 + 3#64 + BitVec.setWidth 64 j32) * 4#64).toNat / 4 <
              vs.arena.length := by
            rw [hArenaOff]; omega
          have hLitIdx : vs.arena[((cref64 + 3#64 + BitVec.setWidth 64 j32) * 4#64).toNat / 4] =
              vs.arena[cref64.toNat + 3 + j32.toNat] := by
            congr 1; rw [hArenaOff]; omega
          let lit32 := vs.arena[cref64.toNat + 3 + j32.toNat]
          sym =>
            fsteps_nogrp
            ftactic =>
                have hRawIdx : (cref64.toNat + 3 + j32.toNat) % 2 ^ 64 * (4 % 2 ^ 64) % 2 ^ 64 / 4 =
                    cref64.toNat + 3 + j32.toNat := by
                  rw [show (4 % 2 ^ 64 : Nat) = 4 from rfl,
                    Nat.mod_eq_of_lt (by omega : cref64.toNat + 3 + j32.toNat < 2 ^ 64),
                    Nat.mod_eq_of_lt (by omega : (cref64.toNat + 3 + j32.toNat) * 4 < 2 ^ 64)]
                  omega
                simp only [hRawIdx] at *
                have hvLt : (lit32 >>> 1#32).toNat < h.cur_vars.toNat := by
                  have := (lit32 >>> 1#32).isLt
                  grind
                have hLitLt2V : lit32.toNat < 2 * h.cur_vars.toNat := by
                  have hdiv : (lit32 >>> 1#32).toNat = lit32.toNat / 2 := by
                    simp [Nat.shiftRight_eq_div_pow]
                  omega
                have hIdxVals : lit32.toNat < vs.values.length := by omega
                have hLitAtJ : lits[j32.toNat]?.getD 0 = lit32.toNat := by
                  dsimp only [lits, arenaClauseLits]
                  dsimp only [sz] at hjLt
                  rw [← hSzEq, List.getElem?_map, List.getElem?_take,
                    List.getElem?_drop, List.getElem?_eq_getElem hIdxArena]
                  simp only [hjLt, ↓reduceIte]; rfl
                have hNotSgt : (BitVec.signExtend 32 0#8).slt
                    (BitVec.signExtend 32 vs.values[lit32.toNat]) = false := by
                  have hc0 : (BitVec.ofNat (OfNat.ofNat 32) (OfNat.ofNat 0)).slt
                      (BitVec.signExtend 32 vs.values[lit32.toNat]) = false := by
                    assumption
                  exact hc0
                refine wp_join_group (ts := [i32])
                  (fun (newSeen, ()) m_next => m_next = mj ∧
                    (vs.values[lit32.toNat]?.getD 0#8 = 255#8 ∨
                      lit32.toNat ∈ xorMaskClause (baseRecVars wmem baseOff b)
                        mask32.toNat)) ?_ ?_
                · rintro _ ⟨newSeen, ⟨⟩⟩ m_next ⟨rfl, hLitNext⟩
                  rw [Blocks.get_here]; dsimp only
                  have hj1 : (BitVec.setWidth 32 (BitVec.setWidth 64 j32 + 1)).toNat =
                      j32.toNat + 1 := by
                    have hj32 : j32.toNat < 2 ^ 32 := BitVec.isLt _
                    have h1 : (1 : BitVec 64).toNat = 1 := rfl
                    rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_setWidth, h1,
                      Nat.mod_eq_of_lt (by omega : j32.toNat < 2 ^ 64),
                      Nat.mod_eq_of_lt (by omega : j32.toNat + 1 < 2 ^ 64),
                      Nat.mod_eq_of_lt (by omega : j32.toNat + 1 < 2 ^ 32)]
                  sym =>
                    fsteps_nogrp
                    · ftactic => rw [hj1]; omega
                    · ftactic =>
                        refine ⟨rfl, by rw [hj1]; omega, fun r hr => ?_⟩
                        rw [hj1] at hr
                        by_cases hrj : r = j32.toNat
                        · subst hrj; rw [hLitAtJ]; exact ⟨hLitLt2V, hLitNext⟩
                        · exact hjOk r (by omega)
                · intro _ hJnext
                  sym =>
                    fsteps_nogrp
                    · ftactic =>
                        refine wp_join_group (ts := [i32, Ty.bool, i32])
                          (fun p m_j4 => m_j4 = mj ∧ (p.snd.fst = true →
                            lit32.toNat ∈ xorMaskClause (baseRecVars wmem baseOff b)
                              mask32.toNat)) ?_ ?_
                        · rintro _ ⟨ns, found, tOut, ⟨⟩⟩ m_j4 ⟨rfl, hFound⟩
                          rw [Blocks.get_here]; dsimp only
                          sym =>
                            fsteps_nogrp
                            ftactic => exact ⟨rfl, Or.inr (hFound (by assumption))⟩
                        · intro _ hJ4
                          rw [hLitIdx]
                          exact cev_match_var_wp hRd32 hx hwclen hEqLt hGmBound hGmCap hw64
                            hbLt hkLe5 hRecAddr hkEq
                            (show (lit32 >>> OfNat.ofNat 1, ()).fst = lit32 >>> 1#32 from rfl)
                            hm_c hFail (fun ns found tOut hf =>
                              hJ4 (ns, found, tOut, ()) mj ⟨rfl, hf⟩)
                    · ftactic =>
                        have hValNeZero : vs.values[lit32.toNat] ≠ 0#8 := by
                          have hns : ¬ BitVec.signExtend 32 vs.values[lit32.toNat] =
                              BitVec.signExtend 32 0#8 := by
                            grind
                          intro h0; apply hns; rw [h0]
                        have h255 : vs.values[lit32.toNat]?.getD 0#8 = 255#8 := by
                          rcases hx.inv.witness.vals_domain lit32.toNat hLitLt2V
                              with h0 | h1 | h255
                          · rw [List.getElem?_eq_getElem hIdxVals, Option.getD_some] at h0
                            exact absurd h0 hValNeZero
                          · rw [List.getElem?_eq_getElem hIdxVals, Option.getD_some] at h1
                            have h1s : (BitVec.signExtend 32 0#8).slt
                                (BitVec.signExtend 32 1#8) = true := by decide
                            rw [h1, h1s] at hNotSgt; cases hNotSgt
                          · exact h255
                        exact ⟨rfl, Or.inl h255⟩
      · ftactic =>
          have hjEqSz : j32.toNat = sz := by
            have hn : ¬ j32.toNat < sz := by assumption
            omega
          have hAllLits : ∀ l ∈ lits, l < 2 * h.cur_vars.toNat ∧
              (vs.values[l]?.getD 0#8 = 255#8 ∨
                l ∈ xorMaskClause (baseRecVars wmem baseOff b) mask32.toNat) := by
            intro l hl
            obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hl
            have okr := hjOk r (by omega)
            rw [List.getElem?_eq_getElem hr, Option.getD_some] at okr
            exact okr
          have hArenaEnt := hx.inv.witness.arena.entails cref64.toNat hCrefInRefs hNotGarb
          have hXorEnt := entailsClause_filter_vals_false hx.inv.witness hx.level0
            hArenaEnt hAllLits
          have hSound1 := hEntailsToSound hXorEnt
          have hCrefTrunc : (BitVec.setWidth 32 cref64).toNat = cref64.toNat := by
            rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : cref64.toNat < 2 ^ 32)]
          have hNxt := cev_arenaRefs_next hx.inv.witness.arena hCrefInRefs
          sym =>
            fsteps_nogrp
            ftactic =>
                refine cev_arena_next hNext hx.bounds hx.lens hm_c ?_
                rw [hCrefTrunc]
                have hNxt32 : (BitVec.setWidth 64
                    (BitVec.ofNat 32 (arenaNextOff vs.arena h.arena_len.toNat cref64.toNat))).toNat
                    = arenaNextOff vs.arena h.arena_len.toNat cref64.toNat := by
                  rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega :
                      arenaNextOff vs.arena h.arena_len.toNat cref64.toNat < 2 ^ 32),
                    Nat.mod_eq_of_lt (by omega :
                      arenaNextOff vs.arena h.arena_len.toNat cref64.toNat < 2 ^ 64)]
                rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val]
                rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val]
                rw [wp_jnz]
                refine ⟨by omega, fun hTrue => ?_, fun _ => ?_⟩
                · rw [wp_let]; dsimp only [Op.wp, OpCode.wp, Arg.val]
                  rw [wp_jnz]
                  refine ⟨fun _ => ?_, fun _ => ?_⟩
                  · rw [wp_ret]; exact hFail
                  · rw [wp_jump]; dsimp only [vals, Arg.val]
                    exact hOuter hSound1 _ rfl hNxt.2.1 hNxt.1
                · rw [wp_jump]; dsimp only [vals, Arg.val]
                  exact hOuter hSound1 _ rfl hNxt.2.1 hNxt.1

/-! ## 5. Evidence-Record Verification Helper (`vgCevVerifyRecExpr` & `cev_verify_rec_wp`) -/

private theorem int_ofBytes_take4_drop_eq_rdU32At {w : List UInt8} {off : Nat}
    (hoff : off + 4 ≤ w.length) :
    BitVec.ofInt 32 (Int.ofBytes (List.take 4 (List.drop off w))) = rdU32At w off := by
  have h4 : (w.drop off).take 4 =
      [w[off]'(by omega), w[off + 1]'(by omega),
       w[off + 2]'(by omega), w[off + 3]'(by omega)] := by
    rw [List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons,
      List.drop_eq_getElem_cons (by omega), List.take_succ_cons, List.take_zero]
  dsimp only [rdU32At, rdU8]
  rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega),
    List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)]
  simp only [Option.getD_some]
  rw [h4]
  apply BitVec.eq_of_toNat_eq
  have h0 := (w[off]'(by omega)).toNat_lt
  have h1 := (w[off + 1]'(by omega)).toNat_lt
  have h2 := (w[off + 2]'(by omega)).toNat_lt
  have h3 := (w[off + 3]'(by omega)).toNat_lt
  have hof : Int.ofBytes [w[off]'(by omega), w[off + 1]'(by omega),
      w[off + 2]'(by omega), w[off + 3]'(by omega)] =
      ((w[off]'(by omega)).toNat + 256 * (w[off + 1]'(by omega)).toNat +
       65536 * (w[off + 2]'(by omega)).toNat +
       16777216 * (w[off + 3]'(by omega)).toNat : Nat) := by
    simp [Int.ofBytes]; omega
  rw [hof, BitVec.toNat_ofInt, BitVec.toNat_ofNat]
  have hlt32 : (w[off]'(by omega)).toNat + 256 * (w[off + 1]'(by omega)).toNat +
      65536 * (w[off + 2]'(by omega)).toNat +
      16777216 * (w[off + 3]'(by omega)).toNat < 2 ^ 32 := by omega
  simp [Nat.mod_eq_of_lt hlt32]
  omega

@[expose] public def vgCevCheckMaskAndScanExpr (hp memBase recAddr gotMaskAddr nCev64
    cref64 i64v : Val i64) (h : FullHdr)
    (sz32 k32 bidx32 mask32 targetCref32 : Val i32)
    (outerJ : Cont [i64, i64, i32]) : Expr Val Cont [Ty.bool] :=
  Expr.let_ ⟨OpCode.shl i32, (Arg.imm 1, Arg.var mask32, ())⟩ fun p_54 =>
  Expr.let_ ⟨OpCode.zext 32 64, (Arg.var bidx32, ())⟩ fun p_55 =>
  Expr.let_ ⟨OpCode.mul i64, (Arg.var p_55.fst, Arg.imm 4, ())⟩ fun p_56 =>
  Expr.let_ ⟨OpCode.add i64, (Arg.var gotMaskAddr, Arg.var p_56.fst, ())⟩ fun p_57 =>
  Expr.load i32 (Arg.var p_57.fst) fun ld_6 =>
  Expr.let_ ⟨OpCode.and i32, (Arg.var ld_6, Arg.var p_54.fst, ())⟩ fun p_58 =>
  Expr.let_ ⟨OpCode.cmp CmpOp.ne i32 Ty.bool, (Arg.var p_58.fst, Arg.imm 0, ())⟩
    fun p_59 =>
  Expr.jnz (Arg.var p_59.fst) (Expr.ret (Arg.imm false, ()))
    (Expr.let_ ⟨OpCode.zext 32 64, (Arg.var bidx32, ())⟩ fun p_60 =>
    Expr.let_ ⟨OpCode.mul i64, (Arg.var p_60.fst, Arg.imm 4, ())⟩ fun p_61 =>
    Expr.let_ ⟨OpCode.add i64, (Arg.var gotMaskAddr, Arg.var p_61.fst, ())⟩
      fun p_62 =>
    Expr.let_ ⟨OpCode.zext 32 64, (Arg.var bidx32, ())⟩ fun p_63 =>
    Expr.let_ ⟨OpCode.mul i64, (Arg.var p_63.fst, Arg.imm 4, ())⟩ fun p_64 =>
    Expr.let_ ⟨OpCode.add i64, (Arg.var gotMaskAddr, Arg.var p_64.fst, ())⟩
      fun p_65 =>
    Expr.load i32 (Arg.var p_65.fst) fun ld_7 =>
    Expr.let_ ⟨OpCode.or i32, (Arg.var ld_7, Arg.var p_54.fst, ())⟩ fun p_66 =>
    Expr.store (Arg.var p_66.fst) (Arg.var p_62.fst)
      (vgCevScanLitsExpr hp memBase recAddr nCev64 cref64 i64v h
        sz32 k32 mask32 targetCref32 outerJ))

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
  have hFail0 : Q (false, ()) ml := hFail wmem_c ml hwclen hEqLt hEqGe hm_c
  have hm_unfold := hm_c
  unfold CevMemInv CevCarvedMem at hm_unfold
  have hGmOffB :
      (gotMaskAddr + BitVec.setWidth 64 bidx32 * 4#64 - memBase).toNat =
      gmOff + 4 * bidx32.toNat := by
    rw [hGotAddr, BitVec.add_assoc, bv64_add_sub_left]
    have h4 : (4#64 : BitVec 64).toNat = 4 := rfl
    have hb32 : bidx32.toNat < 2 ^ 32 := BitVec.isLt _
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_mul, BitVec.toNat_setWidth, h4,
      Nat.mod_eq_of_lt (by omega : gmOff < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : bidx32.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : bidx32.toNat * 4 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega)]
    omega
  have hGmBndB :
      (gotMaskAddr + BitVec.setWidth 64 bidx32 * 4#64 - memBase).toNat + 4 ≤
      wmem_c.length := by
    rw [hGmOffB]; omega
  dsimp only [vgCevCheckMaskAndScanExpr]
  sym =>
    fsteps_nogrp
    · ftactic => exact hFail0
    · ftactic =>
        rename_i m' pk hpk_eq hpk_len hm'
        have hOldRd :
            BitVec.ofInt 32 (Int.ofBytes (List.take 4 (List.drop
              (gmOff + 4 * bidx32.toNat) wmem_c))) =
            rdU32At wmem_c (gmOff + 4 * bidx32.toNat) :=
          int_ofBytes_take4_drop_eq_rdU32At (by omega)
        have hShlMod : (1#32 <<< (mask32.toNat % 32)) = 1#32 <<< mask32 := by
          have h32 : mask32.toNat < 32 := by
            have hp : 2 ^ baseRecK wmem baseOff bidx32.toNat ≤ 32 :=
              Nat.pow_le_pow_right (by decide) hkLe5
            omega
          apply BitVec.eq_of_toNat_eq
          rw [show (1#32 <<< mask32).toNat = (1#32 <<< mask32.toNat).toNat from rfl,
            BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft, Nat.mod_eq_of_lt h32]
        let newVal := rdU32At wmem_c (gmOff + 4 * bidx32.toNat) ||| (1#32 <<< mask32)
        let wmem_c' := wrU32Bytes wmem_c (gmOff + 4 * bidx32.toNat) newVal
        have hPkEq : pk = wmem_c' := by
          rw [hpk_eq]
          change List.take (gmOff + 4 * bidx32.toNat) wmem_c ++
            Int.toBytes 4 (BitVec.ofInt 32 (Int.ofBytes (List.take 4 (List.drop
              (gmOff + 4 * bidx32.toNat) wmem_c))) ||| 1#32 <<< (mask32.toNat % 32)).toInt ++
            List.drop (gmOff + 4 * bidx32.toNat + 4) wmem_c = wmem_c'
          rw [hOldRd, hShlMod, take_toBytes4_drop_eq_wrU32Bytes]
        rw [hPkEq] at hm'
        have hm_c' : CevMemInv hp h ext vs memBase R wmem_c' m' := by
          dsimp only [CevMemInv, CevCarvedMem]
          framecalc
        have hoff4 : gmOff + 4 * bidx32.toNat + 4 ≤ wmem_c.length := by omega
        have hwlen' : wmem_c'.length = wmem.length := by
          dsimp only [wmem_c']; rw [wrU32Bytes_length hoff4, hwclen]
        have hw64' : wmem_c'.length < 2 ^ 64 := by omega
        have hEqLt' : ∀ k < gmOff, wmem_c'[k]? = wmem[k]? := by
          intro k hk
          dsimp only [wmem_c']
          rw [wrU32Bytes_getElem?_ne hoff4 (Or.inl (by omega)), hEqLt k hk]
        have hEqGe' : ∀ k, gmOff + 4 * nBase ≤ k → k < wmem.length →
            wmem_c'[k]? = wmem[k]? := by
          intro k hk1 hk2
          dsimp only [wmem_c']
          rw [wrU32Bytes_getElem?_ne hoff4 (Or.inr (by omega)), hEqGe k hk1 hk2]
        have hGmW : gmOff ≤ wmem.length := by omega
        have hEntToSound :
            (cnfOfClauses F_cur).EntailsClause
              (cnfClause (xorMaskClause (baseRecVars wmem baseOff bidx32.toNat)
                mask32.toNat)) →
            GotMaskSound wmem_c' baseOff gmOff nBase F_cur := by
          intro hEnt
          have hkLe5_c : ∀ b' < nBase,
              baseRecKind wmem_c baseOff b' = 2 ∨ baseRecKind wmem_c baseOff b' = 3 →
              baseRecK wmem_c baseOff b' ≤ 5 := by
            intro b' hb' hk'
            have hb'B : baseOff + 32 * b' + 32 ≤ gmOff := by
              have := Nat.mul_le_mul_left 32 (by omega : b' + 1 ≤ nBase)
              omega
            have hkndEq : baseRecKind wmem_c baseOff b' = baseRecKind wmem baseOff b' := by
              dsimp only [baseRecKind]
              exact congrArg UInt8.toNat (rdU8_eq_of_lt hEqLt (off := baseOff + 32 * b') (by omega))
            have hkkEq : baseRecK wmem_c baseOff b' = baseRecK wmem baseOff b' := by
              dsimp only [baseRecK]
              exact congrArg UInt8.toNat
                (rdU8_eq_of_lt hEqLt (off := baseOff + 32 * b' + 1) (by omega))
            rw [hkndEq] at hk'
            rw [hkkEq]
            have hwf' := hBaseWf b' hb'
            dsimp only [BaseRecWf] at hwf'
            rcases hk' with h2 | h3
            · rw [h2] at hwf'
              simp only [show (2 = 1) = False by decide, ↓reduceIte] at hwf'; omega
            · rw [h3] at hwf'
              simp only [show (3 = 1) = False by decide, ↓reduceIte] at hwf'; omega
          have hKnd3_c : baseRecKind wmem_c baseOff bidx32.toNat = 3 := by
            rw [hFrame.1]; exact hknd3_w
          have hMaskLt_c : mask32.toNat < 2 ^ baseRecK wmem_c baseOff bidx32.toNat := by
            rw [hFrame.2.1]; exact hMaskLt
          have hEnt_c : (cnfOfClauses F_cur).EntailsClause
              (cnfClause (xorMaskClause (baseRecVars wmem_c baseOff bidx32.toNat)
                mask32.toNat)) := by
            rw [hFrame.2.2.2]; exact hEnt
          have hbm : BitVec.ofNat 32 mask32.toNat = mask32 := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt mask32.isLt]
          have hs := got_mask_sound_set hbLt hGmBound (by rw [hwclen]; exact hGmCap)
            hkLe5_c hSound (Or.inr hKnd3_c) hMaskLt_c hPopOk hEnt_c
          dsimp only [wmem_c', newVal]
          rwa [hbm] at hs
        exact cev_scan_lits_wp hRd32 hNext hx hwlen' hEqLt' hGmBound hGmW hw64'
          hbLt hkLe5 hRecAddr hkEq hCrefInRefs hNotGarb hSzEq hCrefSzBound hm_c'
          (hFail wmem_c' m' hwlen' hEqLt' hEqGe' hm_c') hEntToSound
          (fun hs' nxt hnxt hnle hnlt =>
            hOuter wmem_c' m' hwlen' hEqLt' hEqGe' hs' hm_c' nxt hnxt hnle hnlt)

end LeanQbe.T.Examples.Vibesat.Proofs.XorGaussWasm
