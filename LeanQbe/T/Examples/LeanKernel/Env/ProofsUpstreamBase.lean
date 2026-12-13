/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
public import LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
public import LeanQbe.T.Examples.LeanKernel.Runtime.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.Name
public import LeanQbe.T.Examples.LeanKernel.Core.Spec
public import LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
public import LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
public import LeanQbe.T.Examples.LeanKernel.Env.Spec
public import LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import Kraken.Separation

/-!
# Read-Only Upstream `Kernel.Environment` Models & Primitive WP Proofs (`Env/ProofsUpstreamBase`)

Zero-`sorry`, `0`-`Accel/`-import, `Γ`-parametric, `XPost := False`, `<= std3` foundation for
`Env/ProofsUpstream.lean` and `Env/ProofsEnv.lean`:
- Sharing-safe read-only heap predicates (`UpCell64`, `UpCell32`, `UpHdrAt`, `UpArrayAt`,
  `UpNatAt`, `UpNameAt` over `Core.Spec.LkName`) with full determinism lemmas (`UpNameAt_det`).
- `lk_nat_beq_ro_wp`, `lk_name_eq_wp`, `lk_up_is_ptr_wp`, `lk_up_name_hash_wp`,
  `lk_up_name_last_part_eq_wp`, `lk_up_name_ancestor_wp`, `lk_up_trie_elem_key_wp`,
  `lk_up_env_is_quot_init_wp`, `lk_up_env_trust_level_wp`, `lk_up_node_has_children_wp`.
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase

open Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64 LeanQbe.T.Rep
open LeanQbe.T.Examples.LeanKernel.Runtime.LeanObj
open LeanQbe.T.Examples.LeanKernel.Runtime.MpzBridge
open LeanQbe.T.Examples.LeanKernel.Runtime.Spec
open LeanQbe.T.Examples.LeanKernel.Runtime.ProofsLeanObj
open LeanQbe.T.Examples.LeanKernel.Core.Name
open LeanQbe.T.Examples.LeanKernel.Core.Spec
open LeanQbe.T.Examples.LeanKernel.Core.ProofsNameLevelCtors
open LeanQbe.T.Examples.LeanKernel.Env.UpstreamEnv
open LeanQbe.T.Examples.LeanKernel.Env.Spec
open LeanQbe.T.Examples.LeanKernel.Env.ProofsDecl
open scoped LeanQbe.T.FC

private theorem bv_add_assoc_eq' (o a b c : BitVec 64) (h : a + b = c) :
    o + a + b = o + c := by rw [BitVec.add_assoc, h]

private theorem bv64_mul8_eq (i : BitVec 64) (hi : i.toNat * 8 < 2 ^ 64) :
    i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_mul, show (8#64 : BitVec 64).toNat = 8 from rfl, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hi]

private theorem bv8_sw32_ne_zero_iff (v : BitVec 8) :
    v.setWidth 32 ≠ 0#32 ↔ v ≠ 0#8 :=
  not_congr (bv8_sw32_eq_iff v 0#8)

private theorem isTaggedScalar_lkBox (x : BitVec 64) : isTaggedScalar (lkBox x) = true := by
  unfold isTaggedScalar lkBox; simp only [bne_iff_ne, ne_eq]
  intro h
  have h0 : ((x <<< 1 ||| 1#64) &&& 1#64).getLsbD 0 = true := by simp
  have h1 : (0#64 : BitVec 64).getLsbD 0 = false := by decide
  exact absurd (congrArg (fun v => v.getLsbD 0) h) (by rw [h0, h1]; decide)

private theorem lkBox_unbox_small_ro (n : BitVec 64) (hle : n.toNat ≤ lkMaxSmallNat) :
    lkUnbox (lkBox n) = n := by
  unfold lkUnbox lkBox; unfold lkMaxSmallNat at hle
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ushiftRight, BitVec.toNat_or, BitVec.toNat_shiftLeft,
    show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
  have hlt : n.toNat * 2 ^ 1 < 2 ^ 64 := by omega
  rw [Nat.mod_eq_of_lt hlt, show n.toNat * 2 ^ 1 = n.toNat <<< 1 by rw [Nat.shiftLeft_eq],
    ← Nat.shiftLeft_add_eq_or_of_lt (by decide : 1 < 2 ^ 1), Nat.shiftLeft_eq]
  omega

private theorem sep_bytes_at_eq {p : BitVec 64} {bs1 bs2 : List UInt8}
    {F1 F2 : Mem 64 → Prop} {m : Mem 64}
    (hlen : bs1.length = bs2.length) (hfit : bs1.length ≤ 2 ^ 64)
    (h1 : (bytes p bs1 ⋆ F1) m) (h2 : (bytes p bs2 ⋆ F2) m) : bs1 = bs2 := by
  have hl1 := loadBytes_sep_At hfit h1
  have hl2 := loadBytes_sep_At (hlen ▸ hfit) h2
  rw [← hlen, hl1] at hl2
  exact Option.some.inj hl2

public section

/-! ## 1. Sharing-Safe Read-Only Heap Predicates & Determinism -/

@[expose] def UpCell64 (m : Mem 64) (p v : BitVec 64) : Prop :=
  ∃ F : Mem 64 → Prop, (cell64 p v ⋆ F) m

@[expose] def UpCell32 (m : Mem 64) (p : BitVec 64) (v : BitVec 32) : Prop :=
  ∃ F : Mem 64 → Prop, (cell (t := i32) p v ⋆ F) m

@[expose] def UpHdrAt (m : Mem 64) (p : BitVec 64) (hdr : LeanObjHdr) : Prop :=
  ∃ F : Mem 64 → Prop, (LeanObjHdr.bytesRep.atPtr p hdr ⋆ F) m

theorem upCell64_det {m : Mem 64} {p v1 v2 : BitVec 64}
    (h1 : UpCell64 m p v1) (h2 : UpCell64 m p v2) : v1 = v2 := by
  rcases h1 with ⟨F1, hm1⟩; rcases h2 with ⟨F2, hm2⟩
  have hl1 := loadVal_cell (t := i64) (by decide) hm1
  have hl2 := loadVal_cell (t := i64) (by decide) hm2
  rw [hl1] at hl2; exact Option.some.inj hl2

theorem upCell32_det {m : Mem 64} {p : BitVec 64} {v1 v2 : BitVec 32}
    (h1 : UpCell32 m p v1) (h2 : UpCell32 m p v2) : v1 = v2 := by
  rcases h1 with ⟨F1, hm1⟩; rcases h2 with ⟨F2, hm2⟩
  have hl1 := loadVal_cell (t := i32) (by decide) hm1
  have hl2 := loadVal_cell (t := i32) (by decide) hm2
  rw [hl1] at hl2; exact Option.some.inj hl2

theorem upHdrAt_det {m : Mem 64} {p : BitVec 64} {h1 h2 : LeanObjHdr}
    (r1 : UpHdrAt m p h1) (r2 : UpHdrAt m p h2) : h1 = h2 := by
  have hw : h1.toWord = h2.toWord := upCell64_det (v1 := h1.toWord) (v2 := h2.toWord) r1 r2
  have := congrArg LeanObjHdr.fromWord hw
  rwa [LeanObjHdr.fromWord_toWord, LeanObjHdr.fromWord_toWord] at this

/-- Read-only `LkArray` (`tag = 246`) in `m` with elements `elems`. -/
@[expose] def UpArrayAt (m : Mem 64) (p : BitVec 64) (elems : List (BitVec 64)) : Prop :=
  p ≠ 0#64 ∧ isTaggedScalar p = false ∧ elems.length < 2 ^ 61 ∧
  (∃ hdr : LeanObjHdr, hdr.tag = 246#8 ∧ UpHdrAt m p hdr) ∧
  UpCell64 m (p + 8#64) (BitVec.ofNat 64 elems.length) ∧
  ∀ (i : Nat) (hi : i < elems.length),
    UpCell64 m (p + 24#64 + BitVec.ofNat 64 (i * 8)) elems[i]

/-- Sharing-safe read-only canonical `Nat` (`LkObj` scalar or `LkMpz`) in `m`. -/
@[expose] def UpNatAt (m : Mem 64) (p : BitVec 64) (n : Nat) : Prop :=
  if n ≤ lkMaxSmallNat then
    p = lkBox (BitVec.ofNat 64 n)
  else
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    ∃ (limbs : List (BitVec 64)) (mpD : BitVec 64),
      0 < limbs.length ∧ limbs.length < 2 ^ 31 ∧
      limbs[limbs.length - 1]! ≠ 0#64 ∧
      limbsVal limbs = n ∧
      UpCell32 m (p + 12#64) (BitVec.ofNat 32 limbs.length) ∧
      UpCell64 m (p + 16#64) mpD ∧
      ∀ (i : Nat) (hi : i < limbs.length),
        UpCell64 m (mpD + BitVec.ofNat 64 (i * 8)) limbs[i]

theorem upNatAt_det {m : Mem 64} {p : BitVec 64} {n1 n2 : Nat}
    (h1 : UpNatAt m p n1) (h2 : UpNatAt m p n2) : n1 = n2 := by
  unfold UpNatAt at h1 h2
  by_cases hs1 : n1 ≤ lkMaxSmallNat
  · rw [ite_eq_left hs1] at h1
    by_cases hs2 : n2 ≤ lkMaxSmallNat
    · rw [ite_eq_left hs2] at h2
      rw [h1] at h2
      have hu := congrArg lkUnbox h2
      rw [lkBox_unbox_small_ro _ (by rw [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hs1; omega)]; exact hs1),
        lkBox_unbox_small_ro _ (by rw [BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hs2; omega)]; exact hs2)] at hu
      have ht := congrArg BitVec.toNat hu
      simp only [BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hs1; omega : n1 < 2 ^ 64),
        Nat.mod_eq_of_lt (by unfold lkMaxSmallNat at hs2; omega : n2 < 2 ^ 64)] at ht
      exact ht
    · rw [ite_eq_right hs2] at h2
      have hsc : isTaggedScalar p = true := by rw [h1]; exact isTaggedScalar_lkBox _
      rw [hsc] at h2; exact absurd h2.2.1 (by decide)
  · rw [ite_eq_right hs1] at h1
    by_cases hs2 : n2 ≤ lkMaxSmallNat
    · rw [ite_eq_left hs2] at h2
      have hsc : isTaggedScalar p = true := by rw [h2]; exact isTaggedScalar_lkBox _
      rw [hsc] at h1; exact absurd h1.2.1 (by decide)
    · rw [ite_eq_right hs2] at h2
      rcases h1.2.2 with ⟨l1, d1, _, hb1, _, hv1, hs1c, hd1c, hl1⟩
      rcases h2.2.2 with ⟨l2, d2, _, hb2, _, hv2, hs2c, hd2c, hl2⟩
      have hsz := upCell32_det hs1c hs2c
      have hlen : l1.length = l2.length := by
        have ht := congrArg BitVec.toNat hsz
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : l1.length < 2 ^ 32),
          Nat.mod_eq_of_lt (by omega : l2.length < 2 ^ 32)] at ht
        exact ht
      have hd := upCell64_det hd1c hd2c; subst hd
      have hleq : l1 = l2 := List.ext_getElem hlen (fun i hi1 hi2 =>
        upCell64_det (hl1 i hi1) (hl2 i hi2))
      rw [← hv1, ← hv2, hleq]

theorem lkStringMemAt_det {m : Mem 64} {p : BitVec 64} {bs1 bs2 : List UInt8}
    (h1 : lkStringMemAt p bs1 m) (h2 : lkStringMemAt p bs2 m) : bs1 = bs2 := by
  rcases h1 with ⟨hl1, F1, hm1⟩; rcases h2 with ⟨hl2, F2, hm2⟩
  have hsz := upCell64_det ⟨bytes (p + 32#64) bs1 ⋆ F1, sep_cast hm1 (by ac_rfl)⟩
    ⟨bytes (p + 32#64) bs2 ⋆ F2, sep_cast hm2 (by ac_rfl)⟩
  have hlen : bs1.length = bs2.length := by
    have ht := congrArg BitVec.toNat hsz
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : bs1.length + 1 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : bs2.length + 1 < 2 ^ 64)] at ht
    omega
  exact sep_bytes_at_eq hlen (by omega)
    (sep_cast hm1 (by ac_rfl) : (bytes (p + 32#64) bs1 ⋆ (cell64 (p + 8#64) _ ⋆ F1)) m)
    (sep_cast hm2 (by ac_rfl) : (bytes (p + 32#64) bs2 ⋆ (cell64 (p + 8#64) _ ⋆ F2)) m)

@[expose] def lkNameDepth : LkName → Nat
  | .anonymous => 0
  | .str pre _ => lkNameDepth pre + 1
  | .num pre _ => lkNameDepth pre + 1

@[expose] def lkNameLastPartEq : LkName → LkName → Bool
  | .anonymous, .anonymous => true
  | .str _ sa, .str _ sb => sa == sb
  | .num _ na, .num _ nb => na == nb
  | _, _ => false

@[expose] def lkNameAncestor : LkName → Nat → LkName
  | nm, 0 => nm
  | .anonymous, _ + 1 => .anonymous
  | .str pre _, k + 1 => lkNameAncestor pre k
  | .num pre _, k + 1 => lkNameAncestor pre k

@[expose] def lkNameSuffixes : LkName → List LkName
  | .anonymous => []
  | .str pre s => .str pre s :: lkNameSuffixes pre
  | .num pre n => .num pre n :: lkNameSuffixes pre

theorem lkNameSuffixes_length (nm : LkName) : (lkNameSuffixes nm).length = lkNameDepth nm := by
  induction nm with
  | anonymous => rfl
  | str pre _ ih => simp [lkNameSuffixes, lkNameDepth, ih]
  | num pre _ ih => simp [lkNameSuffixes, lkNameDepth, ih]

theorem lkNameSuffixes_getElem (nm : LkName) :
    ∀ i (hi : i < (lkNameSuffixes nm).length),
      (lkNameSuffixes nm)[i] = lkNameAncestor nm i := by
  induction nm with
  | anonymous => intro i hi; simp [lkNameSuffixes] at hi
  | str pre s ih =>
    intro i hi
    cases i with
    | zero => rfl
    | succ j => exact ih j (by simpa [lkNameSuffixes] using hi)
  | num pre n ih =>
    intro i hi
    cases i with
    | zero => rfl
    | succ j => exact ih j (by simpa [lkNameSuffixes] using hi)

/-- Sharing-safe read-only `LkName` realization in `m`. -/
@[expose] def UpNameAt (m : Mem 64) : BitVec 64 → LkName → Prop
  | p, .anonymous => p = 1#64
  | p, .str pre bs =>
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    (∃ hdr : LeanObjHdr, hdr.tag = 1#8 ∧ UpHdrAt m p hdr) ∧
    ∃ pp sp : BitVec 64,
      UpCell64 m (p + 8#64) pp ∧ UpCell64 m (p + 16#64) sp ∧
      UpCell64 m (p + 24#64) (LkName.str pre bs).hash ∧
      UpNameAt m pp pre ∧ lkStringMemAt sp bs m
  | p, .num pre n =>
    p ≠ 0#64 ∧ isTaggedScalar p = false ∧
    (∃ hdr : LeanObjHdr, hdr.tag = 2#8 ∧ UpHdrAt m p hdr) ∧
    ∃ pp np : BitVec 64,
      UpCell64 m (p + 8#64) pp ∧ UpCell64 m (p + 16#64) np ∧
      UpCell64 m (p + 24#64) (LkName.num pre n).hash ∧
      UpNameAt m pp pre ∧ UpNatAt m np n

theorem UpNameAt.ne_zero {m : Mem 64} {p : BitVec 64} {nm : LkName}
    (h : UpNameAt m p nm) : p ≠ 0#64 := by
  cases nm with
  | anonymous => rw [h]; decide
  | str _ _ => exact h.1
  | num _ _ => exact h.1

theorem upNameAt_det {m : Mem 64} :
    ∀ {na nb : LkName} {p : BitVec 64}, UpNameAt m p na → UpNameAt m p nb → na = nb
  | .anonymous, .anonymous, _, _, _ => rfl
  | .anonymous, .str _ _, _, h1, h2 => by subst h1; exact absurd h2.2.1 (by decide)
  | .anonymous, .num _ _, _, h1, h2 => by subst h1; exact absurd h2.2.1 (by decide)
  | .str _ _, .anonymous, _, h1, h2 => by subst h2; exact absurd h1.2.1 (by decide)
  | .num _ _, .anonymous, _, h1, h2 => by subst h2; exact absurd h1.2.1 (by decide)
  | .str _ _, .num _ _, _, ⟨_, _, ⟨h1, ht1, hr1⟩, _⟩, ⟨_, _, ⟨h2, ht2, hr2⟩, _⟩ => by
    have := upHdrAt_det hr1 hr2; subst this; rw [ht1] at ht2; exact absurd ht2 (by decide)
  | .num _ _, .str _ _, _, ⟨_, _, ⟨h1, ht1, hr1⟩, _⟩, ⟨_, _, ⟨h2, ht2, hr2⟩, _⟩ => by
    have := upHdrAt_det hr1 hr2; subst this; rw [ht1] at ht2; exact absurd ht2 (by decide)
  | .str pa sa, .str pb sb, _, ⟨_, _, _, pp1, sp1, hpp1, hsp1, _, hpa, hsa⟩,
      ⟨_, _, _, pp2, sp2, hpp2, hsp2, _, hpb, hsb⟩ => by
    have hp := upCell64_det hpp1 hpp2; subst hp
    have hs := upCell64_det hsp1 hsp2; subst hs
    rw [upNameAt_det hpa hpb, lkStringMemAt_det hsa hsb]
  | .num pa na, .num pb nb, _, ⟨_, _, _, pp1, np1, hpp1, hnp1, _, hpa, hna⟩,
      ⟨_, _, _, pp2, np2, hpp2, hnp2, _, hpb, hnb⟩ => by
    have hp := upCell64_det hpp1 hpp2; subst hp
    have hn := upCell64_det hnp1 hnp2; subst hn
    rw [upNameAt_det hpa hpb, upNatAt_det hna hnb]

/-! ## 2. Sharing-Safe `lk_nat_beq` & `lk_name_eq` WP Proofs -/

@[expose] def lkNatBeqRoSpec : Spec [i64, i64, i64] [i64] :=
  fun (_pool, a, b, ()) m Q _ =>
    if a = b then Q (1#64, ()) m
    else
      ∃ na nb : Nat, UpNatAt m a na ∧ UpNatAt m b nb ∧
        Q (if na = nb then 1#64 else 0#64, ()) m

private theorem limbsVal_eq_of_eq_elems {xs ys : List (BitVec 64)}
    (hlen : xs.length = ys.length)
    (heq : ∀ i (hi : i < xs.length), xs[i] = ys[i]'(by omega)) :
    xs = ys :=
  List.ext_getElem hlen (fun i h1 _ => heq i h1)

private theorem limbsVal_ne_zero_of_top :
    ∀ (xs : List (BitVec 64)), 0 < xs.length → xs[xs.length - 1]! ≠ 0#64 → limbsVal xs ≠ 0
  | [], h, _ => by simp at h
  | [x], _, htop => by
    simp only [List.length_singleton, Nat.sub_self, List.getElem!_eq_getElem?_getD,
      List.getElem?_cons_zero, Option.getD_some] at htop
    simp only [limbsVal, Nat.mul_zero, Nat.add_zero]
    intro hz; exact htop (BitVec.eq_of_toNat_eq hz)
  | x :: y :: ys, _, htop => by
    have hsub : limbsVal (y :: ys) ≠ 0 :=
      limbsVal_ne_zero_of_top (y :: ys) (by simp) (by simpa using htop)
    intro hz
    have hdef : limbsVal (x :: y :: ys) = x.toNat + 2 ^ 64 * limbsVal (y :: ys) := rfl
    rw [hdef] at hz; omega

private theorem limbsVal_inj {xs ys : List (BitVec 64)}
    (hposX : 0 < xs.length) (hposY : 0 < ys.length)
    (htopX : xs[xs.length - 1]! ≠ 0#64) (htopY : ys[ys.length - 1]! ≠ 0#64)
    (hv : limbsVal xs = limbsVal ys) : xs = ys := by
  induction xs generalizing ys with
  | nil => simp at hposX
  | cons x xs' ih =>
    cases ys with
    | nil => simp at hposY
    | cons y ys' =>
      simp only [limbsVal] at hv
      have hxlt : x.toNat < 2 ^ 64 := x.isLt
      have hylt : y.toNat < 2 ^ 64 := y.isLt
      have hxy : x = y := BitVec.eq_of_toNat_eq (by omega)
      have hrest : limbsVal xs' = limbsVal ys' := by omega
      subst hxy
      congr 1
      cases xs' with
      | nil =>
        cases ys' with
        | nil => rfl
        | cons y1 ys'' =>
          have hnz := limbsVal_ne_zero_of_top (y1 :: ys'') (by simp) (by simpa using htopY)
          simp only [limbsVal] at hrest; exact absurd hrest.symm hnz
      | cons x1 xs'' =>
        cases ys' with
        | nil =>
          have hnz := limbsVal_ne_zero_of_top (x1 :: xs'') (by simp) (by simpa using htopX)
          simp only [limbsVal] at hrest; exact absurd hrest hnz
        | cons y1 ys'' =>
          exact ih (by simp) (by simp) (by simpa using htopX) (by simpa using htopY) hrest

theorem lk_nat_beq_ro_wp (Γ : Env) :
    ∀ xs m Q X, lkNatBeqRoSpec xs m Q X → Func.wp Γ lk_nat_beq.body xs m Q X := by
  dsimp [lk_nat_beq]; rintro ⟨pool, a, b, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_nat_beq_body; dsimp only [lkNatBeqRoSpec] at hspec
  by_cases hab : a = b
  · rw [ite_eq_left hab] at hspec; subst hab; sym => fsteps
  · rw [ite_eq_right hab] at hspec; rcases hspec with ⟨na, nb, hna, hnb, hQ⟩
    unfold UpNatAt at hna hnb
    by_cases hsa : na ≤ lkMaxSmallNat
    · rw [ite_eq_left hsa] at hna
      have ha_sc : isTaggedScalar a = true := by rw [hna]; exact isTaggedScalar_lkBox _
      have handA := (isTaggedScalar_iff_and1_ne' a).mp ha_sc
      by_cases hsb : nb ≤ lkMaxSmallNat
      · rw [ite_eq_left hsb] at hnb
        have hne : na ≠ nb := fun heq => by subst heq; exact hab (hna.trans hnb.symm)
        rw [ite_eq_right hne] at hQ
        have hb_sc : isTaggedScalar b = true := by rw [hnb]; exact isTaggedScalar_lkBox _
        have handB := (isTaggedScalar_iff_and1_ne' b).mp hb_sc
        sym => fsteps
      · rw [ite_eq_right hsb] at hnb
        have hne : na ≠ nb := by omega
        rw [ite_eq_right hne] at hQ
        have handB := (isTaggedScalar_false_iff_and1_eq' b).mp hnb.2.1
        sym => fsteps
    · rw [ite_eq_right hsa] at hna
      have handA := (isTaggedScalar_false_iff_and1_eq' a).mp hna.2.1
      by_cases hsb : nb ≤ lkMaxSmallNat
      · rw [ite_eq_left hsb] at hnb
        have hne : na ≠ nb := by omega
        rw [ite_eq_right hne] at hQ
        have hb_sc : isTaggedScalar b = true := by rw [hnb]; exact isTaggedScalar_lkBox _
        have handB := (isTaggedScalar_iff_and1_ne' b).mp hb_sc
        sym => fsteps
      · rw [ite_eq_right hsb] at hnb
        have handB := (isTaggedScalar_false_iff_and1_eq' b).mp hnb.2.1
        rcases hna.2.2 with ⟨la, da, hpa, hba, hta, hva, ⟨FaS, hcaS⟩, ⟨FaD, hcaD⟩, hcaL⟩
        rcases hnb.2.2 with ⟨lb, db, hpb, hbb, htb, hvb, ⟨FbS, hcbS⟩, ⟨FbD, hcbD⟩, hcbL⟩
        have hna_bv : (BitVec.ofNat 32 la.length).setWidth 64 = BitVec.ofNat 64 la.length := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        have hnb_bv : (BitVec.ofNat 32 lb.length).setWidth 64 = BitVec.ofNat 64 lb.length := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
        by_cases hlen : la.length = lb.length
        · have hbv_eq : (BitVec.ofNat 32 la.length).setWidth 64 =
              (BitVec.ofNat 32 lb.length).setWidth 64 := by rw [hlen]
          sym =>
            fsteps_nogrp
            ftactic =>
              refine wp_while_record (ts := [i64]) (α := BitVec 64)
                (fun i => (i, ())) (fun i => la.length - i.toNat)
                (fun i => ∃ (hle : i.toNat ≤ la.length),
                  ∀ j (hj : j < i.toNat), la[j]'(by omega) = lb[j]'(by omega))
                (fun _ => Eq m) emp
                (fun _L hL => hL 0#64 m ⟨Nat.zero_le _, fun _ hj => by simp at hj⟩
                  (by rw [sep_emp]))
                fun _L i m1 ⟨hile, hpre⟩ hm1 ih => ?_
              rw [sep_emp] at hm1; subst hm1
              dsimp only [Blocks.get] at hile hpre ⊢
              by_cases hilt : i.toNat < la.length
              · have hult' : i.ult ((BitVec.ofNat 32 la.length).setWidth 64) = true := by
                  rw [hna_bv]; simp only [BitVec.ult, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : la.length < 2 ^ 64), decide_eq_true_eq]
                  exact hilt
                obtain ⟨FaI, hcaI⟩ := hcaL i.toNat hilt
                obtain ⟨FbI, hcbI⟩ := hcbL i.toNat (by omega)
                have hm8 : i * 8#64 = BitVec.ofNat 64 (i.toNat * 8) := bv64_mul8_eq i (by omega)
                rw [← hm8] at hcaI hcbI
                have hldA : loadVal m i64 (da + i * 8#64) = some (la[i.toNat]'hilt) :=
                  loadVal_cell (t := i64) (by decide) hcaI
                have hldB : loadVal m i64 (db + i * 8#64) = some (lb[i.toNat]'(by omega)) :=
                  loadVal_cell (t := i64) (by decide) hcbI
                refine FC.Head.head_wp_cmp_ult rfl rfl
                  ⟨fun _ => FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_add rfl rfl
                    ⟨la[i.toNat]'hilt, hldA,
                      FC.Head.head_wp_mul rfl rfl (FC.Head.head_wp_add rfl rfl
                      ⟨lb[i.toNat]'(by omega), hldB, ?_⟩)⟩),
                   fun hf => absurd (hult'.symm.trans hf) (by decide)⟩
                by_cases hli : la[i.toNat]'hilt = lb[i.toNat]'(by omega)
                · have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                    rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                      Nat.mod_eq_of_lt (by omega)]
                  have hnext := ih (i + 1#64) m (by rw [hi1]; omega)
                    ⟨by rw [hi1]; omega, fun j hj => by
                      rw [hi1] at hj
                      by_cases hji : j = i.toNat
                      · subst hji; exact hli
                      · exact hpre j (by omega)⟩ (by rw [sep_emp])
                  clear ih hQ; sym => fsteps
                · have hne : na ≠ nb := by
                    intro heq; rw [← hva, ← hvb] at heq
                    have hl := limbsVal_inj hpa hpb hta htb heq
                    have := congrArg (fun l => l[i.toNat]?) hl
                    rw [List.getElem?_eq_getElem hilt, List.getElem?_eq_getElem (by omega),
                      Option.some.injEq] at this
                    exact hli this
                  rw [ite_eq_right hne] at hQ; sym => fsteps
              · have hult' : i.ult ((BitVec.ofNat 32 la.length).setWidth 64) = false := by
                  rw [hna_bv]; simp only [BitVec.ult, BitVec.toNat_ofNat,
                    Nat.mod_eq_of_lt (by omega : la.length < 2 ^ 64), decide_eq_false_iff_not]
                  omega
                have hl_eq : la = lb := limbsVal_eq_of_eq_elems hlen (fun j hj => hpre j (by omega))
                have hne : na = nb := by rw [← hva, ← hvb, hl_eq]
                rw [ite_eq_left hne] at hQ; sym => fsteps
        · have hbv_ne : (BitVec.ofNat 32 la.length).setWidth 64 ≠
              (BitVec.ofNat 32 lb.length).setWidth 64 := by
            rw [hna_bv, hnb_bv]
            intro heq; apply hlen
            have := congrArg BitVec.toNat heq
            simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : la.length < 2 ^ 64),
              Nat.mod_eq_of_lt (by omega : lb.length < 2 ^ 64)] at this
            exact this
          have hne : na ≠ nb := by
            intro heq; rw [← hva, ← hvb] at heq
            exact hlen (congrArg List.length (limbsVal_inj hpa hpb hta htb heq))
          rw [ite_eq_right hne] at hQ; sym => fsteps

private theorem lkNameHashSpec_of_upName {m : Mem 64} {p : BitVec 64} {nm : LkName}
    (h : UpNameAt m p nm) {Q : Post [i64]} {X : XPost} (hQ : Q (nm.hash, ()) m) :
    lkNameHashSpec (p, ()) m Q X := by
  dsimp only [lkNameHashSpec]
  cases nm with
  | anonymous => rw [h]; rw [ite_eq_left (by decide)]; exact hQ
  | str _ _ =>
    rcases h with ⟨_, hns, _, _, _, _, _, ⟨F, hch⟩, _, _⟩
    rw [ite_eq_right (by rw [hns]; decide)]; exact ⟨_, F, hch, hQ⟩
  | num _ _ =>
    rcases h with ⟨_, hns, _, _, _, _, _, ⟨F, hch⟩, _, _⟩
    rw [ite_eq_right (by rw [hns]; decide)]; exact ⟨_, F, hch, hQ⟩

private theorem lkObjTagSpec_of_upName {m : Mem 64} {p : BitVec 64} {nm : LkName}
    (h : UpNameAt m p nm) {Q : Post [i32]} {X : XPost}
    (hQ : Q (match nm with | .anonymous => 0#32 | .str _ _ => 1#32 | .num _ _ => 2#32, ()) m) :
    lkObjTagSpec (p, ()) m Q X := by
  dsimp only [lkObjTagSpec]
  cases nm with
  | anonymous => rw [h]; rw [ite_eq_left (by decide)]; exact hQ
  | str _ _ =>
    rcases h with ⟨_, hns, ⟨hdr, htag, ⟨F, hmh⟩⟩, _⟩
    rw [ite_eq_right (by rw [hns]; decide)]; refine ⟨hdr, F, hmh, ?_⟩; rw [htag]; exact hQ
  | num _ _ =>
    rcases h with ⟨_, hns, ⟨hdr, htag, ⟨F, hmh⟩⟩, _⟩
    rw [ite_eq_right (by rw [hns]; decide)]; refine ⟨hdr, F, hmh, ?_⟩; rw [htag]; exact hQ

@[expose] def lkNameEqSpec : Spec [i64, i64, i64] [i32] :=
  fun (_pool, a, b, ()) m Q _ =>
    ∃ na nb : LkName, UpNameAt m a na ∧ UpNameAt m b nb ∧
      Q (if na = nb then 1#32 else 0#32, ()) m

theorem lk_name_eq_wp (Γ : Env)
    (hHash : Γ.Has "lk_name_hash" lkNameHashSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hStrEq : Γ.Has "lk_string_eq" lkStringEqSpec)
    (hNatBeq : Γ.Has "lk_nat_beq" lkNatBeqRoSpec) :
    ∀ xs m Q X, lkNameEqSpec xs m Q X → Func.wp Γ lk_name_eq.body xs m Q X := by
  dsimp [lk_name_eq]; rintro ⟨pool, a0, b0, ⟨⟩⟩ m Q X ⟨na0, nb0, ha0, hb0, hQ⟩
  unfold Func.wp lk_name_eq_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × LkName × LkName)
        (fun s => (s.1, s.2.1, ())) (fun s => lkNameDepth s.2.2.1)
        (fun s => UpNameAt m s.1 s.2.2.1 ∧ UpNameAt m s.2.1 s.2.2.2 ∧
          ((s.2.2.1 = s.2.2.2) ↔ (na0 = nb0)))
        (fun _ => Eq m) emp
        (fun _L hL => hL (a0, b0, na0, nb0) m ⟨ha0, hb0, Iff.rfl⟩ (by rw [sep_emp]))
        fun _L ⟨a, b, na, nb⟩ m1 ⟨ha, hb, hiff⟩ hm1 ih => ?_
      rw [sep_emp] at hm1; subst hm1
      dsimp only [Blocks.get] at ha hb hiff ⊢
      by_cases hab : a = b
      · subst hab
        have heq : na0 = nb0 := hiff.mp (upNameAt_det ha hb)
        rw [ite_eq_left heq] at hQ; sym => fsteps
      · sym =>
          fsteps_nogrp
          ftactic =>
            apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val]
            refine lkNameHashSpec_of_upName ha ?_
            sym =>
              fsteps_nogrp
              ftactic =>
                apply wp_call_of_spec; apply hHash; dsimp only [vals, Arg.val]
                refine lkNameHashSpec_of_upName hb ?_
                by_cases hheq : na.hash = nb.hash
                · sym =>
                    fsteps_nogrp
                    ftactic =>
                      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                      refine lkObjTagSpec_of_upName ha ?_
                      sym =>
                        fsteps_nogrp
                        ftactic =>
                          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val]
                          refine lkObjTagSpec_of_upName hb ?_
                          cases na with
                          | anonymous =>
                            cases nb with
                            | anonymous =>
                              rw [ite_eq_left (hiff.mp rfl)] at hQ; sym => fsteps
                            | str _ _ | num _ _ =>
                              have hne : na0 ≠ nb0 := fun h => by
                                have := hiff.mpr h; cases this
                              rw [ite_eq_right hne] at hQ; sym => fsteps
                          | str pa sa =>
                            cases nb with
                            | anonymous | num _ _ =>
                              have hne : na0 ≠ nb0 := fun h => by
                                have := hiff.mpr h; cases this
                              rw [ite_eq_right hne] at hQ; sym => fsteps
                            | str pb sb =>
                              rcases ha with
                                ⟨_, _, _, ppa, spa, ⟨Fpa, hcpa⟩, ⟨Fsa, hcsa⟩, _, hppa, hssa⟩
                              rcases hb with
                                ⟨_, _, _, ppb, spb, ⟨Fpb, hcpb⟩, ⟨Fsb, hcsb⟩, _, hppb, hssb⟩
                              sym =>
                                fsteps
                                ftactic =>
                                  apply wp_call_of_spec; apply hGet
                                  dsimp only [vals, Arg.val, lkCtorGetSpec]
                                  refine ⟨spa, Fsa,
                                    by simpa [bv_add_assoc_eq' a 8#64 8#64 16#64 rfl] using hcsa,
                                    ?_⟩
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      apply wp_call_of_spec; apply hGet
                                      dsimp only [vals, Arg.val, lkCtorGetSpec]
                                      refine ⟨spb, Fsb,
                                        by simpa [bv_add_assoc_eq' b 8#64 8#64 16#64 rfl]
                                          using hcsb,
                                        ?_⟩
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          apply wp_call_of_spec; apply hStrEq
                                          dsimp only [vals, Arg.val, lkStringEqSpec]
                                          by_cases hsp : spa = spb
                                          · rw [ite_eq_left hsp]
                                            have hsab : sa = sb :=
                                              lkStringMemAt_det (hsp ▸ hssa) hssb
                                            subst hsab
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                apply wp_call_of_spec; apply hGet
                                                dsimp only [vals, Arg.val, lkCtorGetSpec]
                                                refine ⟨ppa, Fpa,
                                                  by simpa [bv_add_assoc_eq' a 8#64 0#64 8#64 rfl]
                                                    using hcpa,
                                                  ?_⟩
                                                sym =>
                                                  fsteps_nogrp
                                                  ftactic =>
                                                    apply wp_call_of_spec; apply hGet
                                                    dsimp only [vals, Arg.val, lkCtorGetSpec]
                                                    refine ⟨ppb, Fpb,
                                                      by simpa [bv_add_assoc_eq' b 8#64
                                                          0#64 8#64 rfl] using hcpb,
                                                      ?_⟩
                                                    exact ih (ppa, ppb, pa, pb) m
                                                      (by dsimp only [lkNameDepth]; omega)
                                                      ⟨hppa, hppb, by simpa using hiff⟩
                                                      (by rw [sep_emp])
                                          · rw [ite_eq_right hsp]
                                            refine ⟨sa, sb, hssa, hssb, ?_⟩
                                            by_cases hsab : sa = sb
                                            · subst hsab; simp only [beq_self_eq_true, ↓reduceIte]
                                              sym =>
                                                fsteps_nogrp
                                                ftactic =>
                                                  apply wp_call_of_spec; apply hGet
                                                  dsimp only [vals, Arg.val, lkCtorGetSpec]
                                                  refine ⟨ppa, Fpa,
                                                    by simpa [bv_add_assoc_eq' a 8#64 0#64 8#64 rfl]
                                                      using hcpa,
                                                    ?_⟩
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic =>
                                                      apply wp_call_of_spec; apply hGet
                                                      dsimp only [vals, Arg.val, lkCtorGetSpec]
                                                      refine ⟨ppb, Fpb,
                                                        by simpa [bv_add_assoc_eq' b 8#64
                                                            0#64 8#64 rfl] using hcpb,
                                                        ?_⟩
                                                      exact ih (ppa, ppb, pa, pb) m
                                                        (by dsimp only [lkNameDepth]; omega)
                                                        ⟨hppa, hppb, by simpa using hiff⟩
                                                        (by rw [sep_emp])
                                            · rw [beq_false_of_ne hsab]
                                              have hne : na0 ≠ nb0 := fun h => by
                                                have he := hiff.mpr h; injection he with _ h2
                                                exact hsab h2
                                              rw [ite_eq_right hne] at hQ; sym => fsteps
                          | num pa va =>
                            cases nb with
                            | anonymous | str _ _ =>
                              have hne : na0 ≠ nb0 := fun h => by
                                have := hiff.mpr h; cases this
                              rw [ite_eq_right hne] at hQ; sym => fsteps
                            | num pb vb =>
                              rcases ha with
                                ⟨_, _, _, ppa, npa, ⟨Fpa, hcpa⟩, ⟨Fna, hcna⟩, _, hppa, hvna⟩
                              rcases hb with
                                ⟨_, _, _, ppb, npb, ⟨Fpb, hcpb⟩, ⟨Fnb, hcnb⟩, _, hppb, hvnb⟩
                              sym =>
                                fsteps
                                ftactic =>
                                  apply wp_call_of_spec; apply hGet
                                  dsimp only [vals, Arg.val, lkCtorGetSpec]
                                  refine ⟨npa, Fna,
                                    by simpa [bv_add_assoc_eq' a 8#64 8#64 16#64 rfl] using hcna,
                                    ?_⟩
                                  sym =>
                                    fsteps_nogrp
                                    ftactic =>
                                      apply wp_call_of_spec; apply hGet
                                      dsimp only [vals, Arg.val, lkCtorGetSpec]
                                      refine ⟨npb, Fnb,
                                        by simpa [bv_add_assoc_eq' b 8#64 8#64 16#64 rfl]
                                          using hcnb,
                                        ?_⟩
                                      sym =>
                                        fsteps_nogrp
                                        ftactic =>
                                          apply wp_call_of_spec; apply hNatBeq
                                          dsimp only [vals, Arg.val, lkNatBeqRoSpec]
                                          by_cases hnp : npa = npb
                                          · rw [ite_eq_left hnp]
                                            have hvab : va = vb :=
                                              upNatAt_det (hnp ▸ hvna) hvnb
                                            subst hvab
                                            sym =>
                                              fsteps_nogrp
                                              ftactic =>
                                                apply wp_call_of_spec; apply hGet
                                                dsimp only [vals, Arg.val, lkCtorGetSpec]
                                                refine ⟨ppa, Fpa,
                                                  by simpa [bv_add_assoc_eq' a 8#64 0#64 8#64 rfl]
                                                    using hcpa,
                                                  ?_⟩
                                                sym =>
                                                  fsteps_nogrp
                                                  ftactic =>
                                                    apply wp_call_of_spec; apply hGet
                                                    dsimp only [vals, Arg.val, lkCtorGetSpec]
                                                    refine ⟨ppb, Fpb,
                                                      by simpa [bv_add_assoc_eq' b 8#64
                                                          0#64 8#64 rfl] using hcpb,
                                                      ?_⟩
                                                    exact ih (ppa, ppb, pa, pb) m
                                                      (by dsimp only [lkNameDepth]; omega)
                                                      ⟨hppa, hppb, by simpa using hiff⟩
                                                      (by rw [sep_emp])
                                          · rw [ite_eq_right hnp]
                                            refine ⟨va, vb, hvna, hvnb, ?_⟩
                                            by_cases hvab : va = vb
                                            · subst hvab; simp only [↓reduceIte]
                                              sym =>
                                                fsteps_nogrp
                                                ftactic =>
                                                  apply wp_call_of_spec; apply hGet
                                                  dsimp only [vals, Arg.val, lkCtorGetSpec]
                                                  refine ⟨ppa, Fpa,
                                                    by simpa [bv_add_assoc_eq' a 8#64 0#64 8#64 rfl]
                                                      using hcpa,
                                                    ?_⟩
                                                  sym =>
                                                    fsteps_nogrp
                                                    ftactic =>
                                                      apply wp_call_of_spec; apply hGet
                                                      dsimp only [vals, Arg.val, lkCtorGetSpec]
                                                      refine ⟨ppb, Fpb,
                                                        by simpa [bv_add_assoc_eq' b 8#64
                                                            0#64 8#64 rfl] using hcpb,
                                                        ?_⟩
                                                      exact ih (ppa, ppb, pa, pb) m
                                                        (by dsimp only [lkNameDepth]; omega)
                                                        ⟨hppa, hppb, by simpa using hiff⟩
                                                        (by rw [sep_emp])
                                            · rw [ite_eq_right hvab]
                                              have hne : na0 ≠ nb0 := fun h => by
                                                have he := hiff.mpr h; injection he with _ h2
                                                exact hvab h2
                                              rw [ite_eq_right hne] at hQ; sym => fsteps
                · have hne : na0 ≠ nb0 := fun h => hheq (congrArg LkName.hash (hiff.mpr h))
                  rw [ite_eq_right hne] at hQ; sym => fsteps

/-! ## 3. Primitive Upstream Read-Only Helper WP Proofs (`8` functions) -/

@[expose] def lkUpIsPtrSpec : Spec [i64] [i32] :=
  fun (o, ()) m Q _ => Q (if o ≠ 0#64 ∧ isTaggedScalar o = false then 1#32 else 0#32, ()) m

theorem lk_up_is_ptr_wp (Γ : Env) :
    ∀ xs m Q X, lkUpIsPtrSpec xs m Q X → Func.wp Γ lk_up_is_ptr.body xs m Q X := by
  dsimp [lk_up_is_ptr]; rintro ⟨o, ⟨⟩⟩ m Q X hQ; dsimp only [lkUpIsPtrSpec] at hQ
  unfold Func.wp lk_up_is_ptr_body
  by_cases h0 : o = 0#64
  · subst h0; simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte] at hQ; sym => fsteps
  · by_cases hsc : isTaggedScalar o = false
    · have hand := (isTaggedScalar_false_iff_and1_eq' o).mp hsc
      rw [ite_eq_left ⟨h0, hsc⟩] at hQ; sym => fsteps
    · have hst : isTaggedScalar o = true := by cases h : isTaggedScalar o <;> simp_all
      have hand := (isTaggedScalar_iff_and1_ne' o).mp hst
      have hnb : ¬ (o ≠ 0#64 ∧ isTaggedScalar o = false) := fun h => hsc h.2
      rw [ite_eq_right hnb] at hQ; sym => fsteps

@[expose] def lkUpNameHashSpec : Spec [i64] [i64] :=
  fun (n, ()) m Q _ =>
    if n = 1#64 then Q (1723#64, ()) m
    else if n = 0#64 ∨ isTaggedScalar n = true then Q (0#64, ()) m
    else ∃ h : BitVec 64, UpCell64 m (n + 24#64) h ∧ Q (h, ()) m

theorem lk_up_name_hash_wp (Γ : Env)
    (hPtr : Γ.Has "lk_up_is_ptr" lkUpIsPtrSpec)
    (hGetU64 : Γ.Has "lk_ctor_get_uint64" lkCtorGetU64Spec) :
    ∀ xs m Q X, lkUpNameHashSpec xs m Q X → Func.wp Γ lk_up_name_hash.body xs m Q X := by
  dsimp [lk_up_name_hash]; rintro ⟨n, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_up_name_hash_body; dsimp only [lkUpNameHashSpec] at hspec
  by_cases h1 : n = 1#64
  · rw [ite_eq_left h1] at hspec; subst h1; sym => fsteps
  · rw [ite_eq_right h1] at hspec
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
      by_cases hbad : n = 0#64 ∨ isTaggedScalar n = true
      · rw [ite_eq_left hbad] at hspec
        have hnp : ¬ (n ≠ 0#64 ∧ isTaggedScalar n = false) := by
          rintro ⟨hn0, hns⟩; rcases hbad with rfl | hst
          · exact hn0 rfl
          · rw [hst] at hns; exact absurd hns (by decide)
        rw [ite_eq_right hnp]; sym => fsteps
      · rw [ite_eq_right hbad] at hspec; rcases hspec with ⟨h, ⟨F, hch⟩, hQ⟩
        have ⟨hn0, hsc_ne⟩ := not_or.mp hbad
        have hns : isTaggedScalar n = false := Bool.eq_false_iff.mpr hsc_ne
        rw [ite_eq_left ⟨hn0, hns⟩]
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hGetU64; dsimp only [vals, Arg.val, lkCtorGetU64Spec]
          exact ⟨h, F, by simpa [bv_add_assoc_eq' n 8#64 16#64 24#64 (by decide)] using hch, hQ⟩

@[expose] def lkUpNameLastPartEqSpec : Spec [i64, i64] [i32] :=
  fun (a, b, ()) m Q _ =>
    ∃ na nb : LkName, UpNameAt m a na ∧ UpNameAt m b nb ∧
      Q (if lkNameLastPartEq na nb then 1#32 else 0#32, ()) m

theorem lk_up_name_last_part_eq_wp (Γ : Env)
    (hPtr : Γ.Has "lk_up_is_ptr" lkUpIsPtrSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hStrEq : Γ.Has "lk_string_eq" lkStringEqSpec)
    (hNatBeq : Γ.Has "lk_nat_beq" lkNatBeqRoSpec) :
    ∀ xs m Q X, lkUpNameLastPartEqSpec xs m Q X →
      Func.wp Γ lk_up_name_last_part_eq.body xs m Q X := by
  dsimp [lk_up_name_last_part_eq]; rintro ⟨a, b, ⟨⟩⟩ m Q X ⟨na, nb, ha, hb, hQ⟩
  unfold Func.wp lk_up_name_last_part_eq_body
  by_cases hab : a = b
  · subst hab
    have heq := upNameAt_det ha hb; subst heq
    have hrefl : lkNameLastPartEq na na = true := by cases na <;> simp [lkNameLastPartEq]
    rw [hrefl] at hQ; simp only [↓reduceIte] at hQ; sym => fsteps
  · cases na with
    | anonymous =>
      rw [ha] at hab ⊢
      cases nb with
      | anonymous => exact absurd hb.symm hab
      | str _ _ | num _ _ =>
        simp only [lkNameLastPartEq, Bool.false_eq_true, ↓reduceIte] at hQ; sym => fsteps
    | str pa sa =>
      cases nb with
      | anonymous =>
        rw [hb]; simp only [lkNameLastPartEq, Bool.false_eq_true, ↓reduceIte] at hQ
        have ha1 : a ≠ 1#64 := fun h => by subst h; exact absurd ha.2.1 (by decide)
        sym => fsteps
      | str pb sb =>
        have ha1 : a ≠ 1#64 := fun h => by subst h; exact absurd ha.2.1 (by decide)
        have hb1 : b ≠ 1#64 := fun h => by subst h; exact absurd hb.2.1 (by decide)
        rcases ha with ⟨ha0, hans, ⟨hdra, hta, ⟨Fha, hmha⟩⟩, _, spa, _, ⟨Fsa, hcsa⟩, _, _, hssa⟩
        rcases hb with ⟨hb0, hbns, ⟨hdrb, htb, ⟨Fhb, hmhb⟩⟩, _, spb, _, ⟨Fsb, hcsb⟩, _, _, hssb⟩
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
          rw [ite_eq_left ⟨ha0, hans⟩]
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
            rw [ite_eq_left ⟨hb0, hbns⟩]
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
              rw [ite_eq_right (by rw [hans]; decide)]; refine ⟨hdra, Fha, hmha, ?_⟩
              rw [hta]
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
                rw [ite_eq_right (by rw [hbns]; decide)]; refine ⟨hdrb, Fhb, hmhb, ?_⟩
                rw [htb]
                sym => fsteps_nogrp; ftactic =>
                  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                  refine ⟨spa, Fsa,
                    by simpa [bv_add_assoc_eq' a 8#64 8#64 16#64 (by decide)] using hcsa, ?_⟩
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                    refine ⟨spb, Fsb,
                      by simpa [bv_add_assoc_eq' b 8#64 8#64 16#64 (by decide)] using hcsb, ?_⟩
                    sym => fsteps_nogrp; ftactic =>
                      apply wp_call_of_spec; apply hStrEq
                      dsimp only [vals, Arg.val, lkStringEqSpec]
                      by_cases hsp : spa = spb
                      · rw [ite_eq_left hsp]
                        have := lkStringMemAt_det (hsp ▸ hssa) hssb; subst this
                        simp only [lkNameLastPartEq, beq_self_eq_true, ↓reduceIte] at hQ; exact hQ
                      · rw [ite_eq_right hsp]; exact ⟨sa, sb, hssa, hssb, hQ⟩
      | num pb vb =>
        have ha1 : a ≠ 1#64 := fun h => by subst h; exact absurd ha.2.1 (by decide)
        have hb1 : b ≠ 1#64 := fun h => by subst h; exact absurd hb.2.1 (by decide)
        rcases ha with ⟨ha0, hans, ⟨hdra, hta, ⟨Fha, hmha⟩⟩, _⟩
        rcases hb with ⟨hb0, hbns, ⟨hdrb, htb, ⟨Fhb, hmhb⟩⟩, _⟩
        simp only [lkNameLastPartEq, Bool.false_eq_true, ↓reduceIte] at hQ
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
          rw [ite_eq_left ⟨ha0, hans⟩]
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
            rw [ite_eq_left ⟨hb0, hbns⟩]
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
              rw [ite_eq_right (by rw [hans]; decide)]; refine ⟨hdra, Fha, hmha, ?_⟩
              rw [hta]
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
                rw [ite_eq_right (by rw [hbns]; decide)]; refine ⟨hdrb, Fhb, hmhb, ?_⟩
                rw [htb]; sym => fsteps
    | num pa va =>
      cases nb with
      | anonymous =>
        rw [hb]; simp only [lkNameLastPartEq, Bool.false_eq_true, ↓reduceIte] at hQ
        have ha1 : a ≠ 1#64 := fun h => by subst h; exact absurd ha.2.1 (by decide)
        sym => fsteps
      | str pb sb =>
        have ha1 : a ≠ 1#64 := fun h => by subst h; exact absurd ha.2.1 (by decide)
        have hb1 : b ≠ 1#64 := fun h => by subst h; exact absurd hb.2.1 (by decide)
        rcases ha with ⟨ha0, hans, ⟨hdra, hta, ⟨Fha, hmha⟩⟩, _⟩
        rcases hb with ⟨hb0, hbns, ⟨hdrb, htb, ⟨Fhb, hmhb⟩⟩, _⟩
        simp only [lkNameLastPartEq, Bool.false_eq_true, ↓reduceIte] at hQ
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
          rw [ite_eq_left ⟨ha0, hans⟩]
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
            rw [ite_eq_left ⟨hb0, hbns⟩]
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
              rw [ite_eq_right (by rw [hans]; decide)]; refine ⟨hdra, Fha, hmha, ?_⟩
              rw [hta]
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
                rw [ite_eq_right (by rw [hbns]; decide)]; refine ⟨hdrb, Fhb, hmhb, ?_⟩
                rw [htb]; sym => fsteps
      | num pb vb =>
        have ha1 : a ≠ 1#64 := fun h => by subst h; exact absurd ha.2.1 (by decide)
        have hb1 : b ≠ 1#64 := fun h => by subst h; exact absurd hb.2.1 (by decide)
        rcases ha with ⟨ha0, hans, ⟨hdra, hta, ⟨Fha, hmha⟩⟩, _, npa, _, ⟨Fna, hcna⟩, _, _, hvna⟩
        rcases hb with ⟨hb0, hbns, ⟨hdrb, htb, ⟨Fhb, hmhb⟩⟩, _, npb, _, ⟨Fnb, hcnb⟩, _, _, hvnb⟩
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
          rw [ite_eq_left ⟨ha0, hans⟩]
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
            rw [ite_eq_left ⟨hb0, hbns⟩]
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
              rw [ite_eq_right (by rw [hans]; decide)]; refine ⟨hdra, Fha, hmha, ?_⟩
              rw [hta]
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
                rw [ite_eq_right (by rw [hbns]; decide)]; refine ⟨hdrb, Fhb, hmhb, ?_⟩
                rw [htb]
                sym => fsteps; ftactic =>
                  apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                  refine ⟨npa, Fna,
                    by simpa [bv_add_assoc_eq' a 8#64 8#64 16#64 (by decide)] using hcna, ?_⟩
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                    refine ⟨npb, Fnb,
                      by simpa [bv_add_assoc_eq' b 8#64 8#64 16#64 (by decide)] using hcnb, ?_⟩
                    sym => fsteps; ftactic =>
                      apply wp_call_of_spec; apply hNatBeq
                      dsimp only [vals, Arg.val, lkNatBeqRoSpec]
                      by_cases hnp : npa = npb
                      · rw [ite_eq_left hnp]
                        have := upNatAt_det (hnp ▸ hvna) hvnb; subst this
                        simp only [lkNameLastPartEq, beq_self_eq_true, ↓reduceIte] at hQ
                        sym => fsteps
                      · rw [ite_eq_right hnp]; refine ⟨va, vb, hvna, hvnb, ?_⟩
                        by_cases hv : va = vb
                        · subst hv
                          simp only [lkNameLastPartEq, beq_self_eq_true, ↓reduceIte] at hQ ⊢
                          sym => fsteps
                        · rw [ite_eq_right hv]; simp only [lkNameLastPartEq, beq_false_of_ne hv,
                            Bool.false_eq_true, ↓reduceIte] at hQ
                          sym => fsteps

@[expose] def lkUpTrieElemKeySpec : Spec [i64, i32] [i64] :=
  fun (elem, isItree, ()) m Q _ =>
    if elem = 0#64 ∨ isTaggedScalar elem = true then Q (0#64, ()) m
    else if isItree ≠ 0#32 then
      ∃ (hdr : LeanObjHdr), UpHdrAt m elem hdr ∧
        if hdr.tag = 0#8 then
          ∃ (tr : BitVec 64), UpCell64 m (elem + 16#64) tr ∧
            if tr = 0#64 ∨ isTaggedScalar tr = true then Q (0#64, ()) m
            else ∃ k : BitVec 64, UpCell64 m (tr + 8#64) k ∧ Q (k, ()) m
        else
          ∃ k : BitVec 64, UpCell64 m (elem + 8#64) k ∧ Q (k, ()) m
    else
      ∃ k : BitVec 64, UpCell64 m (elem + 8#64) k ∧ Q (k, ()) m

theorem lk_up_trie_elem_key_wp (Γ : Env)
    (hPtr : Γ.Has "lk_up_is_ptr" lkUpIsPtrSpec)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkUpTrieElemKeySpec xs m Q X → Func.wp Γ lk_up_trie_elem_key.body xs m Q X := by
  dsimp [lk_up_trie_elem_key]; rintro ⟨elem, isI, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_up_trie_elem_key_body; dsimp only [lkUpTrieElemKeySpec] at hspec
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
    by_cases hbad : elem = 0#64 ∨ isTaggedScalar elem = true
    · rw [ite_eq_left hbad] at hspec
      have hnp : ¬ (elem ≠ 0#64 ∧ isTaggedScalar elem = false) := by
        rintro ⟨h0, hns⟩; rcases hbad with rfl | hst
        · exact h0 rfl
        · rw [hst] at hns; exact absurd hns (by decide)
      rw [ite_eq_right hnp]; sym => fsteps
    · rw [ite_eq_right hbad] at hspec
      have ⟨he0, hsc_ne⟩ := not_or.mp hbad
      have hns : isTaggedScalar elem = false := Bool.eq_false_iff.mpr hsc_ne
      rw [ite_eq_left ⟨he0, hns⟩]
      by_cases hi : isI = 0#32
      · subst hi; simp only [not_true_eq_false, ↓reduceIte] at hspec
        rcases hspec with ⟨k, ⟨Fk, hck⟩, hQ⟩
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
          exact ⟨k, Fk, by simpa [bv_add_assoc_eq' elem 8#64 0#64 8#64 (by decide)] using hck, hQ⟩
      · rw [ite_eq_left hi] at hspec; rcases hspec with ⟨hdr, ⟨Fh, hmh⟩, hbr⟩
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
          rw [ite_eq_right hsc_ne]; refine ⟨hdr, Fh, hmh, ?_⟩
          by_cases h0 : hdr.tag = 0#8
          · rw [ite_eq_left h0] at hbr; rcases hbr with ⟨tr, ⟨Ftr, hctr⟩, hbr2⟩
            have ht0 : hdr.tag.setWidth 32 = 0#32 := by rw [h0]; rfl
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
              refine ⟨tr, Ftr,
                by simpa [bv_add_assoc_eq' elem 8#64 8#64 16#64 (by decide)] using hctr, ?_⟩
              sym => fsteps_nogrp; ftactic =>
                apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
                by_cases htrb : tr = 0#64 ∨ isTaggedScalar tr = true
                · rw [ite_eq_left htrb] at hbr2
                  have hnp : ¬ (tr ≠ 0#64 ∧ isTaggedScalar tr = false) := by
                    rintro ⟨h0', hns'⟩; rcases htrb with rfl | hst
                    · exact h0' rfl
                    · rw [hst] at hns'; exact absurd hns' (by decide)
                  rw [ite_eq_right hnp]; sym => fsteps
                · rw [ite_eq_right htrb] at hbr2; rcases hbr2 with ⟨k, ⟨Fk, hck⟩, hQ⟩
                  have ⟨htr0, htrsc⟩ := not_or.mp htrb
                  rw [ite_eq_left ⟨htr0, Bool.eq_false_iff.mpr htrsc⟩]
                  sym => fsteps_nogrp; ftactic =>
                    apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
                    exact ⟨k, Fk,
                      by simpa [bv_add_assoc_eq' tr 8#64 0#64 8#64 (by decide)] using hck, hQ⟩
          · have hne0 : hdr.tag.setWidth 32 ≠ 0#32 := fun he => h0 ((bv8_sw32_eq_iff _ _).mp he)
            rw [ite_eq_right h0] at hbr; rcases hbr with ⟨k, ⟨Fk, hck⟩, hQ⟩
            sym => fsteps; ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
              exact ⟨k, Fk,
                by simpa [bv_add_assoc_eq' elem 8#64 0#64 8#64 (by decide)] using hck, hQ⟩

@[expose] def lkUpNameAncestorSpec : Spec [i64, i64] [i64] :=
  fun (name, steps, ()) m Q _ =>
    ∃ (nm : LkName), UpNameAt m name nm ∧ steps.toNat ≤ lkNameDepth nm ∧
      ∀ ancPtr : BitVec 64, UpNameAt m ancPtr (lkNameAncestor nm steps.toNat) → Q (ancPtr, ()) m

theorem lk_up_name_ancestor_wp (Γ : Env)
    (hPtr : Γ.Has "lk_up_is_ptr" lkUpIsPtrSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec) :
    ∀ xs m Q X, lkUpNameAncestorSpec xs m Q X → Func.wp Γ lk_up_name_ancestor.body xs m Q X := by
  dsimp [lk_up_name_ancestor]; rintro ⟨name, steps, ⟨⟩⟩ m Q X ⟨nm0, hnm0, hle, hQ⟩
  unfold Func.wp lk_up_name_ancestor_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_while_record (ts := [i64, i64]) (α := BitVec 64 × BitVec 64 × LkName)
        (fun s => (s.1, s.2.1, ())) (fun s => steps.toNat - s.2.1.toNat)
        (fun s => s.2.1.toNat ≤ steps.toNat ∧ UpNameAt m s.1 s.2.2 ∧
          lkNameAncestor s.2.2 (steps.toNat - s.2.1.toNat) = lkNameAncestor nm0 steps.toNat ∧
          steps.toNat - s.2.1.toNat ≤ lkNameDepth s.2.2)
        (fun _ => Eq m) emp
        (fun _L hL => hL (name, 0#64, nm0) m ⟨Nat.zero_le _, hnm0, by simp, by simp [hle]⟩
          (by rw [sep_emp]))
        fun _L ⟨cur, i, cnm⟩ m1 ⟨hile, hcur, hanc, hdle⟩ hm1 ih => ?_
      rw [sep_emp] at hm1; subst hm1
      dsimp only [Blocks.get] at hile hcur hanc hdle ⊢
      by_cases hilt : i.toNat < steps.toNat
      · have hult : i.ult steps = true := by simp [BitVec.ult, hilt]
        have hrem : steps.toNat - i.toNat = (steps.toNat - (i.toNat + 1)) + 1 := by omega
        have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by have := steps.isLt; omega)]
        cases cnm with
        | anonymous => simp [lkNameDepth] at hdle; omega
        | str pre bs =>
          rcases hcur with ⟨hc0, hcns, _, pp, _, ⟨Fp, hcp⟩, _, _, hpp, _⟩
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
            rw [ite_eq_left ⟨hc0, hcns⟩]
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
              refine ⟨pp, Fp,
                by simpa [bv_add_assoc_eq' cur 8#64 0#64 8#64 (by decide)] using hcp, ?_⟩
              sym => fsteps; tactic =>
                exact ih (pp, i + 1#64, pre) m (by dsimp only; rw [hi1]; omega)
                  ⟨by dsimp only; rw [hi1]; omega, hpp,
                   by dsimp only at hanc ⊢; rw [hi1]; rw [hrem] at hanc
                      simpa [lkNameAncestor] using hanc,
                   by dsimp only at hdle ⊢; rw [hi1]; simp only [lkNameDepth] at hdle; omega⟩
                  (by rw [sep_emp])
        | num pre n =>
          rcases hcur with ⟨hc0, hcns, _, pp, _, ⟨Fp, hcp⟩, _, _, hpp, _⟩
          sym => fsteps_nogrp; ftactic =>
            apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
            rw [ite_eq_left ⟨hc0, hcns⟩]
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
              refine ⟨pp, Fp,
                by simpa [bv_add_assoc_eq' cur 8#64 0#64 8#64 (by decide)] using hcp, ?_⟩
              sym => fsteps; tactic =>
                exact ih (pp, i + 1#64, pre) m (by dsimp only; rw [hi1]; omega)
                  ⟨by dsimp only; rw [hi1]; omega, hpp,
                   by dsimp only at hanc ⊢; rw [hi1]; rw [hrem] at hanc
                      simpa [lkNameAncestor] using hanc,
                   by dsimp only at hdle ⊢; rw [hi1]; simp only [lkNameDepth] at hdle; omega⟩
                  (by rw [sep_emp])
      · have hult : i.ult steps = false := by simp [BitVec.ult, hilt]
        have hz : steps.toNat - i.toNat = 0 := by omega
        rw [hz] at hanc; simp only [lkNameAncestor] at hanc; rw [← hanc] at hQ
        have hq := hQ cur hcur; clear hQ; sym => fsteps

theorem lk_up_env_is_quot_init_wp (Γ : Env)
    (hPtr : Γ.Has "lk_up_is_ptr" lkUpIsPtrSpec)
    (hGetU8 : Γ.Has "lk_ctor_get_uint8" lkCtorGetU8Spec) :
    ∀ xs m Q X, lkUpEnvIsQuotInitSpec xs m Q X →
      Func.wp Γ lk_up_env_is_quot_init.body xs m Q X := by
  dsimp [lk_up_env_is_quot_init]; rintro ⟨kenv, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_up_env_is_quot_init_body; dsimp only [lkUpEnvIsQuotInitSpec] at hspec
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
    by_cases hbad : kenv = 0#64 ∨ isTaggedScalar kenv = true
    · rw [ite_eq_left hbad] at hspec
      have hnp : ¬ (kenv ≠ 0#64 ∧ isTaggedScalar kenv = false) := by
        rintro ⟨h0, hns⟩; rcases hbad with rfl | hst
        · exact h0 rfl
        · rw [hst] at hns; exact absurd hns (by decide)
      rw [ite_eq_right hnp]; sym => fsteps
    · rw [ite_eq_right hbad] at hspec; rcases hspec with ⟨b, R, hm, hQ⟩
      have ⟨hk0, hsc_ne⟩ := not_or.mp hbad
      rw [ite_eq_left ⟨hk0, Bool.eq_false_iff.mpr hsc_ne⟩]
      sym => fsteps; ftactic =>
        apply wp_call_of_spec; apply hGetU8; dsimp only [vals, Arg.val, lkCtorGetU8Spec]
        refine ⟨b, R, by simpa [bv_add_assoc_eq' kenv 8#64 64#64 72#64 (by decide)] using hm, ?_⟩
        by_cases hb : b = 0#8
        · subst hb; simp only [not_true_eq_false, ↓reduceIte] at hQ; sym => fsteps
        · have hne : b.setWidth 32 ≠ 0#32 := (bv8_sw32_ne_zero_iff b).mpr hb
          rw [ite_eq_left hb] at hQ; sym => fsteps

theorem lk_up_env_trust_level_wp (Γ : Env)
    (hPtr : Γ.Has "lk_up_is_ptr" lkUpIsPtrSpec)
    (hGet : Γ.Has "lk_ctor_get" lkCtorGetSpec)
    (hGetU32 : Γ.Has "lk_ctor_get_uint32" lkCtorGetU32Spec) :
    ∀ xs m Q X, lkUpEnvTrustLevelSpec xs m Q X →
      Func.wp Γ lk_up_env_trust_level.body xs m Q X := by
  dsimp [lk_up_env_trust_level]; rintro ⟨kenv, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_up_env_trust_level_body; dsimp only [lkUpEnvTrustLevelSpec] at hspec
  sym => fsteps_nogrp; ftactic =>
    apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
    by_cases hbad : kenv = 0#64 ∨ isTaggedScalar kenv = true
    · rw [ite_eq_left hbad] at hspec
      have hnp : ¬ (kenv ≠ 0#64 ∧ isTaggedScalar kenv = false) := by
        rintro ⟨h0, hns⟩; rcases hbad with rfl | hst
        · exact h0 rfl
        · rw [hst] at hns; exact absurd hns (by decide)
      rw [ite_eq_right hnp]; sym => fsteps
    · rw [ite_eq_right hbad] at hspec; rcases hspec with ⟨hdr, R1, hm1, hbr⟩
      have ⟨hk0, hsc_ne⟩ := not_or.mp hbad
      rw [ite_eq_left ⟨hk0, Bool.eq_false_iff.mpr hsc_ne⟩]
      sym => fsteps_nogrp; ftactic =>
        apply wp_call_of_spec; apply hGet; dsimp only [vals, Arg.val, lkCtorGetSpec]
        refine ⟨hdr, R1,
          by simpa [bv_add_assoc_eq' kenv 8#64 56#64 64#64 (by decide)] using hm1, ?_⟩
        sym => fsteps_nogrp; ftactic =>
          apply wp_call_of_spec; apply hPtr; dsimp only [vals, Arg.val, lkUpIsPtrSpec]
          by_cases hhb : hdr = 0#64 ∨ isTaggedScalar hdr = true
          · rw [ite_eq_left hhb] at hbr
            have hnp : ¬ (hdr ≠ 0#64 ∧ isTaggedScalar hdr = false) := by
              rintro ⟨h0, hns⟩; rcases hhb with rfl | hst
              · exact h0 rfl
              · rw [hst] at hns; exact absurd hns (by decide)
            rw [ite_eq_right hnp]; sym => fsteps
          · rw [ite_eq_right hhb] at hbr; rcases hbr with ⟨tl, R2, hm2, hQ⟩
            have ⟨hh0, hhsc⟩ := not_or.mp hhb
            rw [ite_eq_left ⟨hh0, Bool.eq_false_iff.mpr hhsc⟩]
            sym => fsteps_nogrp; ftactic =>
              apply wp_call_of_spec; apply hGetU32; dsimp only [vals, Arg.val, lkCtorGetU32Spec]
              exact ⟨tl, R2,
                by simpa [bv_add_assoc_eq' hdr 8#64 64#64 72#64 (by decide)] using hm2, hQ⟩

@[expose] def lkCtorNumObjsSpec : Spec [i64] [i32] :=
  fun (o, ()) m Q _ =>
    ∃ (hdr : LeanObjHdr) (R : Mem 64 → Prop),
      (LeanObjHdr.bytesRep.atPtr o hdr ⋆ R) m ∧ Q (hdr.other.setWidth 32, ()) m

@[expose] def lkArraySizeSpec : Spec [i64] [i64] :=
  fun (o, ()) m Q _ =>
    ∃ (sz : BitVec 64) (R : Mem 64 → Prop),
      (cell64 (o + 8#64) sz ⋆ R) m ∧ Q (sz, ()) m

theorem lk_ctor_num_objs_wp (Γ : Env) :
    ∀ xs m Q X, lkCtorNumObjsSpec xs m Q X → Func.wp Γ lk_ctor_num_objs.body xs m Q X := by
  dsimp [lk_ctor_num_objs]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨hdr, R, hm, hQ⟩
  unfold Func.wp lk_ctor_num_objs_body
  have hoth : ((hdr.toWord >>> 48#64) &&& 255#64).setWidth 32 = hdr.other.setWidth 32 := by
    have h1 : (hdr.toWord >>> 48#64) &&& 255#64 = hdr.other.setWidth 64 := by
      simpa [BitVec.ushiftRight_eq'] using leanObjHdr_toWord_other hdr
    rw [h1]
    apply BitVec.eq_of_toNat_eq
    have := hdr.other.isLt
    simp only [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (by omega : hdr.other.toNat < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : hdr.other.toNat < 2 ^ 32)]
  change (cell64 o hdr.toWord ⋆ R) m at hm
  sym => fsteps; tactic => exact hoth ▸ hQ

theorem lk_array_size_wp (Γ : Env) :
    ∀ xs m Q X, lkArraySizeSpec xs m Q X → Func.wp Γ lk_array_size.body xs m Q X := by
  dsimp [lk_array_size]; rintro ⟨o, ⟨⟩⟩ m Q X ⟨sz, R, hm, hQ⟩
  unfold Func.wp lk_array_size_body; sym => fsteps

@[expose] def lkUpNodeHasChildrenSpec : Spec [i64] [i32] :=
  fun (o, ()) m Q _ =>
    if o = 0#64 ∨ isTaggedScalar o = true then Q (0#32, ()) m
    else
      ∃ (hdr : LeanObjHdr), UpHdrAt m o hdr ∧
        if hdr.tag.toNat ≤ 243 then
          Q (if hdr.other ≠ 0#8 then 1#32 else 0#32, ()) m
        else if hdr.tag = 246#8 then
          ∃ (sz : BitVec 64), UpCell64 m (o + 8#64) sz ∧ Q (if sz ≠ 0#64 then 1#32 else 0#32, ()) m
        else Q (0#32, ()) m

theorem lk_up_node_has_children_wp (Γ : Env)
    (hTag : Γ.Has "lk_obj_tag" lkObjTagSpec)
    (hNum : Γ.Has "lk_ctor_num_objs" lkCtorNumObjsSpec)
    (hArrSz : Γ.Has "lk_array_size" lkArraySizeSpec) :
    ∀ xs m Q X, lkUpNodeHasChildrenSpec xs m Q X →
      Func.wp Γ lk_up_node_has_children.body xs m Q X := by
  dsimp [lk_up_node_has_children]; rintro ⟨o, ⟨⟩⟩ m Q X hspec
  unfold Func.wp lk_up_node_has_children_body; dsimp only [lkUpNodeHasChildrenSpec] at hspec
  by_cases hbad : o = 0#64 ∨ isTaggedScalar o = true
  · rw [ite_eq_left hbad] at hspec
    rcases hbad with rfl | hsc
    · sym => fsteps
    · have hand := (isTaggedScalar_iff_and1_ne' o).mp hsc
      by_cases h0 : o = 0#64
      · subst h0; exact absurd rfl hand
      · sym => fsteps
  · rw [ite_eq_right hbad] at hspec
    have ⟨ho0, hsc_ne⟩ := not_or.mp hbad
    have hns : isTaggedScalar o = false := Bool.eq_false_iff.mpr hsc_ne
    have hand0 := (isTaggedScalar_false_iff_and1_eq' o).mp hns
    rcases hspec with ⟨hdr, ⟨Fh, hmh⟩, hbr⟩
    sym => fsteps_nogrp; ftactic =>
      apply wp_call_of_spec; apply hTag; dsimp only [vals, Arg.val, lkObjTagSpec]
      rw [ite_eq_right hsc_ne]; refine ⟨hdr, Fh, hmh, ?_⟩
      by_cases hct : hdr.tag.toNat ≤ 243
      · rw [ite_eq_left hct] at hbr
        have hule : (hdr.tag.setWidth 32).ule 243#32 = true := by
          have := hdr.tag.isLt
          simp only [BitVec.ule, BitVec.toNat_setWidth,
            Nat.mod_eq_of_lt (by omega : hdr.tag.toNat < 2 ^ 32),
            show (243#32 : BitVec 32).toNat = 243 from rfl, decide_eq_true_eq]
          exact hct
        sym => fsteps; ftactic =>
          apply wp_call_of_spec; apply hNum; dsimp only [vals, Arg.val, lkCtorNumObjsSpec]
          refine ⟨hdr, Fh, hmh, ?_⟩
          by_cases hoth : hdr.other = 0#8
          · rw [hoth] at hbr ⊢; simp only [not_true_eq_false, ↓reduceIte] at hbr; sym => fsteps
          · have hgt : (0#32 : BitVec 32).ult (hdr.other.setWidth 32) = true := by
              have hp : 0 < hdr.other.toNat := by
                cases h : hdr.other.toNat with
                | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hoth
                | succ _ => exact Nat.succ_pos _
              have hlt := hdr.other.isLt
              simp only [BitVec.ult, BitVec.toNat_setWidth,
                show (0#32 : BitVec 32).toNat = 0 from rfl,
                Nat.mod_eq_of_lt (by omega : hdr.other.toNat < 2 ^ 32), decide_eq_true_eq]
              exact hp
            rw [ite_eq_left hoth] at hbr; sym => fsteps
      · rw [ite_eq_right hct] at hbr
        have hule : (hdr.tag.setWidth 32).ule 243#32 = false := by
          have := hdr.tag.isLt
          simp only [BitVec.ule, BitVec.toNat_setWidth,
            Nat.mod_eq_of_lt (by omega : hdr.tag.toNat < 2 ^ 32),
            show (243#32 : BitVec 32).toNat = 243 from rfl, decide_eq_false_iff_not]
          exact hct
        by_cases ha : hdr.tag = 246#8
        · rw [ite_eq_left ha] at hbr; rcases hbr with ⟨sz, ⟨Fs, hcs⟩, hQ⟩
          have ht246 : hdr.tag.setWidth 32 = 246#32 := by rw [ha]; rfl
          sym => fsteps; ftactic =>
            apply wp_call_of_spec; apply hArrSz; dsimp only [vals, Arg.val, lkArraySizeSpec]
            refine ⟨sz, Fs, hcs, ?_⟩
            by_cases hsz : sz = 0#64
            · subst hsz; simp only [not_true_eq_false, ↓reduceIte] at hQ; sym => fsteps
            · have hgt : (0#64 : BitVec 64).ult sz = true := by
                have hp : 0 < sz.toNat := by
                  cases h : sz.toNat with
                  | zero => exact absurd (BitVec.eq_of_toNat_eq (by simpa using h)) hsz
                  | succ _ => exact Nat.succ_pos _
                simp [BitVec.ult, hp]
              rw [ite_eq_left hsz] at hQ; sym => fsteps
        · have htne : hdr.tag.setWidth 32 ≠ 246#32 := fun he => ha ((bv8_sw32_eq_iff _ _).mp he)
          rw [ite_eq_right ha] at hbr; sym => fsteps

end

end LeanQbe.T.Examples.LeanKernel.Env.ProofsUpstreamBase
