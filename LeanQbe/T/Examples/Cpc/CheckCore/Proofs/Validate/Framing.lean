/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.HeaderLemmas
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Core
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Inv
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SpecMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Base
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
import LeanQbe.T.Logic.FrameCalcExt.StateLens
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalcExt.StateLens
import Init.Omega

/-!
# Header & Step-Stream Framing WP Proofs (`Cpc.Proofs.Validate.Framing`)

Proves `<= std3` (`set_option framecalc.check true`, `0` `maxHeartbeats` bumps) WP soundness for:
- `cpc_prob_hdr_ok`
- `cpc_check_step_framing`
- `cpc_cert_hdr_ok`
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate

open Std.ExtHashMap
open LeanQbe.T
open LeanQbe.T.FC
open LeanQbe.T.FC.RegionBytes
open LeanQbe.T.FC.Index64
open LeanQbe.T.FC.BytesU32
open LeanQbe.T.FC.Ext
open LeanQbe.T.Examples.Cpc.Wire
open LeanQbe.T.Examples.Cpc.CheckCore.Src
open LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open scoped LeanQbe.T.FC

/-! ## 1. `BitVec` Offset, Odd-Padding Alignment, & `O(1)` Header-Slice Load Helpers -/

private theorem wp_load_u32_zero {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {a : Arg Val i64} {v : BitVec 32} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base bs ⋆ R) m) (ha : a.val = base)
    (hlen : 4 ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hslice : bs.take 4 = Int.toBytes 4 v.toInt)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i32 a k) m := by
  have hm1 := hm
  rw [bytes_prefix_rw base bs (Int.toBytes 4 v.toInt) 4 hlen hfit hslice, sep_assoc] at hm1
  refine FC.C0Stepper.wp_load_of Γ Q X i32 a k m v ?_ hk
  rw [ha]
  exact FC.C0Stepper.loadVal_toBytes_bv_of_sep (n := 32) hm1 (by decide)

private theorem wp_load_u32_off {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {a : Arg Val i64} {off : Nat} {v : BitVec 32} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base bs ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 off)
    (hlen : off + 4 ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hslice : (bs.drop off).take 4 = Int.toBytes 4 v.toInt)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i32 a k) m := by
  have hm1 : (bytes (base + BitVec.ofNat 64 off) (Int.toBytes 4 v.toInt) ⋆
      (bytes base (bs.take off) ⋆
       bytes (base + BitVec.ofNat 64 (off + 4)) (bs.drop (off + 4)) ⋆ R)) m := by
    rw [bytes_slice_rw base bs (Int.toBytes 4 v.toInt) off 4 hlen hfit hslice] at hm
    framecalc using hm
  refine FC.C0Stepper.wp_load_of Γ Q X i32 a k m v ?_ hk
  rw [ha]
  exact FC.C0Stepper.loadVal_toBytes_bv_of_sep (n := 32) hm1 (by decide)

private theorem wp_load_probHdr_0 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {ph : CpcProbHdr} {R : Mem 64 → Prop} {m : Mem 64}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base ph.toBytes ⋆ R) m) (ha : a.val = base)
    (hk : wp Γ Q X (k ph.magic) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_u32_zero hm ha (by rw [ph.toBytes_length]; decide)
    (by rw [ph.toBytes_length]; decide) ph.slice_magic hk

private theorem wp_load_probHdr_off {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {ph : CpcProbHdr} {R : Mem 64 → Prop} {m : Mem 64}
    {a : Arg Val i64} (off : Nat) {v : BitVec 32} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base ph.toBytes ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 off)
    (hb : off + 4 ≤ 64) (hslice : (ph.toBytes.drop off).take 4 = Int.toBytes 4 v.toInt)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_u32_off hm ha (by rw [ph.toBytes_length]; exact hb)
    (by rw [ph.toBytes_length]; decide) hslice hk

private theorem wp_load_certHdr_0 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {ch : CpcCertHdr} {R : Mem 64 → Prop} {m : Mem 64}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base ch.toBytes ⋆ R) m) (ha : a.val = base)
    (hk : wp Γ Q X (k ch.magic) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_u32_zero hm ha (by rw [ch.toBytes_length]; decide)
    (by rw [ch.toBytes_length]; decide) ch.slice_magic hk

private theorem wp_load_certHdr_off {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {ch : CpcCertHdr} {R : Mem 64 → Prop} {m : Mem 64}
    {a : Arg Val i64} (off : Nat) {v : BitVec 32} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes base ch.toBytes ⋆ R) m) (ha : a.val = base + BitVec.ofNat 64 off)
    (hb : off + 4 ≤ 64) (hslice : (ch.toBytes.drop off).take 4 = Int.toBytes 4 v.toInt)
    (hk : wp Γ Q X (k v) m) : wp Γ Q X (.load i32 a k) m :=
  wp_load_u32_off hm ha (by rw [ch.toBytes_length]; exact hb)
    (by rw [ch.toBytes_length]; decide) hslice hk

local macro "step_prob_load" ph:ident hm:ident : tactic =>
  `(tactic| first
    | refine wp_load_probHdr_0 $hm rfl ?_
    | refine wp_load_probHdr_off 4 $hm (congrArg (_ + ·) rfl)
        (by decide) (CpcProbHdr.slice_version $ph) ?_
    | refine wp_load_probHdr_off 8 $hm (congrArg (_ + ·) rfl)
        (by decide) (CpcProbHdr.slice_n_sorts $ph) ?_
    | refine wp_load_probHdr_off 12 $hm (congrArg (_ + ·) rfl)
        (by decide) (CpcProbHdr.slice_n_syms $ph) ?_
    | refine wp_load_probHdr_off 16 $hm (congrArg (_ + ·) rfl)
        (by decide) (CpcProbHdr.slice_n_nodes $ph) ?_
    | refine wp_load_probHdr_off 20 $hm (congrArg (_ + ·) rfl)
        (by decide) (CpcProbHdr.slice_n_pool $ph) ?_
    | refine wp_load_probHdr_off 24 $hm (congrArg (_ + ·) rfl)
        (by decide) (CpcProbHdr.slice_n_lit $ph) ?_
    | refine wp_load_probHdr_off 28 $hm (congrArg (_ + ·) rfl)
        (by decide) (CpcProbHdr.slice_n_asserts $ph) ?_
    | refine wp_load_probHdr_off 32 $hm (congrArg (_ + ·) rfl)
        (by decide) (CpcProbHdr.slice_n_lemmas $ph) ?_
    | refine wp_load_probHdr_off 36 $hm (congrArg (_ + ·) rfl)
        (by decide) (CpcProbHdr.slice_n_dt $ph) ?_
    | refine wp_load_probHdr_off 40 $hm (congrArg (_ + ·) rfl)
        (by decide) (CpcProbHdr.slice_prob_bytes $ph) ?_
    | refine wp_load_probHdr_off 44 $hm (congrArg (_ + ·) rfl)
        (by decide) (CpcProbHdr.slice_rom_bytes $ph) ?_
    | refine wp_load_probHdr_off 48 $hm (congrArg (_ + ·) rfl)
        (by decide) (CpcProbHdr.slice_reserved0 $ph) ?_
    | refine wp_load_probHdr_off 52 $hm (congrArg (_ + ·) rfl)
        (by decide) (CpcProbHdr.slice_reserved1 $ph) ?_
    | refine wp_load_probHdr_off 56 $hm (congrArg (_ + ·) rfl)
        (by decide) (CpcProbHdr.slice_reserved2 $ph) ?_
    | refine wp_load_probHdr_off 60 $hm (congrArg (_ + ·) rfl)
        (by decide) (CpcProbHdr.slice_reserved3 $ph) ?_)

local macro "step_cert_load" ch:ident hm:ident : tactic =>
  `(tactic| first
    | refine wp_load_certHdr_0 $hm rfl ?_
    | refine wp_load_certHdr_off 4 $hm (congrArg (_ + ·) rfl)
        (by decide) (CpcCertHdr.slice_version $ch) ?_
    | refine wp_load_certHdr_off 8 $hm (congrArg (_ + ·) rfl)
        (by decide) (CpcCertHdr.slice_n_sorts_x $ch) ?_
    | refine wp_load_certHdr_off 12 $hm (congrArg (_ + ·) rfl)
        (by decide) (CpcCertHdr.slice_n_syms_x $ch) ?_
    | refine wp_load_certHdr_off 16 $hm (congrArg (_ + ·) rfl)
        (by decide) (CpcCertHdr.slice_n_nodes_x $ch) ?_
    | refine wp_load_certHdr_off 20 $hm (congrArg (_ + ·) rfl)
        (by decide) (CpcCertHdr.slice_n_pool_x $ch) ?_
    | refine wp_load_certHdr_off 24 $hm (congrArg (_ + ·) rfl)
        (by decide) (CpcCertHdr.slice_n_lit_x $ch) ?_
    | refine wp_load_certHdr_off 28 $hm (congrArg (_ + ·) rfl)
        (by decide) (CpcCertHdr.slice_n_steps $ch) ?_
    | refine wp_load_certHdr_off 32 $hm (congrArg (_ + ·) rfl)
        (by decide) (CpcCertHdr.slice_step_words $ch) ?_
    | refine wp_load_certHdr_off 36 $hm (congrArg (_ + ·) rfl)
        (by decide) (CpcCertHdr.slice_max_depth $ch) ?_
    | refine wp_load_certHdr_off 40 $hm (congrArg (_ + ·) rfl)
        (by decide) (CpcCertHdr.slice_scratch_bytes $ch) ?_
    | refine wp_load_certHdr_off 44 $hm (congrArg (_ + ·) rfl)
        (by decide) (CpcCertHdr.slice_aux_bytes $ch) ?_
    | refine wp_load_certHdr_off 48 $hm (congrArg (_ + ·) rfl)
        (by decide) (CpcCertHdr.slice_reserved0 $ch) ?_
    | refine wp_load_certHdr_off 52 $hm (congrArg (_ + ·) rfl)
        (by decide) (CpcCertHdr.slice_reserved1 $ch) ?_
    | refine wp_load_certHdr_off 56 $hm (congrArg (_ + ·) rfl)
        (by decide) (CpcCertHdr.slice_reserved2 $ch) ?_
    | refine wp_load_certHdr_off 60 $hm (congrArg (_ + ·) rfl)
        (by decide) (CpcCertHdr.slice_reserved3 $ch) ?_)

private theorem align8_odd_u32_pad {off n : Nat} (hmod8 : off % 8 = 0) (hodd : n % 2 = 1) :
    off + 4 * n + 4 = Wire.align8 (off + 4 * n) := by
  unfold Wire.align8
  omega

private theorem bv32_and1_ne0_of_odd {x : BitVec 32} (hodd : x.toNat % 2 = 1) :
    x &&& 1#32 ≠ 0#32 := by
  intro heq
  have h1 := congrArg BitVec.toNat heq
  rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl,
    show (0#32 : BitVec 32).toNat = 0 from rfl] at h1
  have hmod : x.toNat &&& 1 = x.toNat % 2 :=
    Nat.and_two_pow_sub_one_eq_mod x.toNat 1
  omega

private theorem bv32_odd_of_and1_ne0 {x : BitVec 32} (hne : ¬ (x &&& (1 : Val i32) = 0)) :
    x.toNat % 2 = 1 := by
  have hmod : (x &&& 1#32).toNat = x.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 1 from rfl]
    exact Nat.and_two_pow_sub_one_eq_mod x.toNat 1
  by_cases h0 : x.toNat % 2 = 0
  · exfalso
    apply hne
    change x &&& 1#32 = 0#32
    apply BitVec.eq_of_toNat_eq
    rw [hmod, h0]; rfl
  · omega

private theorem bv64_align8_add_shl2 {off : Nat} {n : BitVec 32} (hoff : off < 2 ^ 40) :
    ((BitVec.ofNat 64 off + (BitVec.setWidth 64 n <<< (2 : Val i64))) + (7 : Val i64)) &&&
      (0xFFFFFFFFFFFFFFF8 : Val i64) =
    BitVec.ofNat 64 (Wire.align8 (off + 4 * n.toNat)) := by
  change ((BitVec.ofNat 64 off + (BitVec.setWidth 64 n <<< 2#64)) + 7#64) &&&
    0xFFFFFFFFFFFFFFF8#64 = _
  have hn := n.isLt
  have hsum :
      (BitVec.ofNat 64 off + (BitVec.setWidth 64 n <<< 2#64)).toNat = off + 4 * n.toNat := by
    rw [bv32_sw64_shl2_eq, bv64_add_toNat (by
      rw [bv64_ofNat_toNat_of_lt (by omega), bv64_ofNat_toNat_of_lt (by omega)]; omega),
      bv64_ofNat_toNat_of_lt (by omega), bv64_ofNat_toNat_of_lt (by omega)]
  have h7 : (BitVec.ofNat 64 off + (BitVec.setWidth 64 n <<< 2#64)).toNat + 7 < 2 ^ 64 := by
    rw [hsum]; omega
  rw [bv64_align8_eq h7, hsum]

private theorem bv64_align8_add_u32 {off : Nat} {n : BitVec 32} (hoff : off < 2 ^ 40) :
    ((BitVec.ofNat 64 off + BitVec.setWidth 64 n) + (7 : Val i64)) &&&
      (0xFFFFFFFFFFFFFFF8 : Val i64) =
    BitVec.ofNat 64 (Wire.align8 (off + n.toNat)) := by
  change ((BitVec.ofNat 64 off + BitVec.setWidth 64 n) + 7#64) &&&
    0xFFFFFFFFFFFFFFF8#64 = _
  have hn := n.isLt
  have hsum : (BitVec.ofNat 64 off + BitVec.setWidth 64 n).toNat = off + n.toNat := by
    rw [bv64_add_toNat (by
      rw [bv64_ofNat_toNat_of_lt (by omega), bv32_setWidth64_toNat]; omega),
      bv64_ofNat_toNat_of_lt (by omega), bv32_setWidth64_toNat]
  have h7 : (BitVec.ofNat 64 off + BitVec.setWidth 64 n).toNat + 7 < 2 ^ 64 := by
    rw [hsum]; omega
  rw [bv64_align8_eq h7, hsum]

private theorem probHdr_section_exprs (ph : CpcProbHdr) (hdt0 : ph.toWire.nDt = 0) :
    let w := ph.toWire
    let lay := w.layout
    let sortE : BitVec 64 := 64#64
    let symE : BitVec 64 := sortE + (BitVec.setWidth 64 ph.n_sorts <<< 4#64)
    let nodeE : BitVec 64 := symE + (BitVec.setWidth 64 ph.n_syms <<< 4#64)
    let poolE : BitVec 64 := nodeE + (BitVec.setWidth 64 ph.n_nodes <<< 4#64)
    let litE : BitVec 64 :=
      ((poolE + (BitVec.setWidth 64 ph.n_pool <<< 2#64)) + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64
    let assertE : BitVec 64 := litE + (BitVec.setWidth 64 ph.n_lit <<< 3#64)
    let lemmaE : BitVec 64 :=
      ((assertE + (BitVec.setWidth 64 ph.n_asserts <<< 2#64)) + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64
    let totE : BitVec 64 :=
      ((lemmaE + (BitVec.setWidth 64 ph.n_lemmas <<< 2#64)) + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64
    sortE = BitVec.ofNat 64 lay.sortOff ∧
    symE = BitVec.ofNat 64 lay.symOff ∧
    nodeE = BitVec.ofNat 64 lay.nodeOff ∧
    poolE = BitVec.ofNat 64 lay.poolOff ∧
    litE = BitVec.ofNat 64 lay.litOff ∧
    assertE = BitVec.ofNat 64 lay.assertOff ∧
    lemmaE = BitVec.ofNat 64 lay.lemmaOff ∧
    totE = BitVec.ofNat 64 lay.totalBytes ∧
    lay.totalBytes < 2 ^ 40 := by
  dsimp only
  have hns : ph.toWire.nSorts.toNat = ph.n_sorts.toNat := rfl
  have hny : ph.toWire.nSyms.toNat = ph.n_syms.toNat := rfl
  have hnn : ph.toWire.nNodes.toNat = ph.n_nodes.toNat := rfl
  have hnp : ph.toWire.nPool.toNat = ph.n_pool.toNat := rfl
  have hnl : ph.toWire.nLit.toNat = ph.n_lit.toNat := rfl
  have hna : ph.toWire.nAsserts.toNat = ph.n_asserts.toNat := rfl
  have hnle : ph.toWire.nLemmas.toNat = ph.n_lemmas.toNat := rfl
  have hdt : ph.toWire.nDt.toNat = 0 := by rw [hdt0]; rfl
  have b1 := ph.n_sorts.isLt; have b2 := ph.n_syms.isLt; have b3 := ph.n_nodes.isLt
  have b4 := ph.n_pool.isLt; have b5 := ph.n_lit.isLt; have b6 := ph.n_asserts.isLt
  have b7 := ph.n_lemmas.isLt
  dsimp only [ProbHeader.layout, probHeaderBytes, recordBytes]
  rw [hns, hny, hnn, hnp, hnl, hna, hnle, hdt, Nat.zero_mul, Nat.add_zero, Wire.align8_idemp]
  have hs : Wire.align8 (64 + ph.n_sorts.toNat * 16) = 64 + 16 * ph.n_sorts.toNat := by
    simp only [Wire.align8]; omega
  have hy : Wire.align8 (64 + 16 * ph.n_sorts.toNat + ph.n_syms.toNat * 16) =
      64 + 16 * (ph.n_sorts.toNat + ph.n_syms.toNat) := by
    simp only [Wire.align8]; omega
  have hn : Wire.align8 (64 + 16 * (ph.n_sorts.toNat + ph.n_syms.toNat) + ph.n_nodes.toNat * 16) =
      64 + 16 * (ph.n_sorts.toNat + ph.n_syms.toNat + ph.n_nodes.toNat) := by
    simp only [Wire.align8]; omega
  rw [hs, hy, hn]
  have hsymE : (64#64 : BitVec 64) + (BitVec.setWidth 64 ph.n_sorts <<< 4#64) =
      BitVec.ofNat 64 (64 + 16 * ph.n_sorts.toNat) := by
    rw [bv32_sw64_shl4_eq]; exact BitVec.eq_of_toNat_eq (by
      have h64 : (64#64 : BitVec 64).toNat = 64 := rfl
      rw [bv64_add_toNat (by rw [h64, bv64_ofNat_toNat_of_lt (by omega)]; omega),
        h64, bv64_ofNat_toNat_of_lt (by omega), bv64_ofNat_toNat_of_lt (by omega)])
  have hnodeE : BitVec.ofNat 64 (64 + 16 * ph.n_sorts.toNat) +
      (BitVec.setWidth 64 ph.n_syms <<< 4#64) =
      BitVec.ofNat 64 (64 + 16 * (ph.n_sorts.toNat + ph.n_syms.toNat)) := by
    rw [bv32_sw64_shl4_eq]; exact BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, bv64_ofNat_toNat_of_lt (by omega),
        bv64_ofNat_toNat_of_lt (by omega), bv64_ofNat_toNat_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega)
  have hpoolE : BitVec.ofNat 64 (64 + 16 * (ph.n_sorts.toNat + ph.n_syms.toNat)) +
      (BitVec.setWidth 64 ph.n_nodes <<< 4#64) =
      BitVec.ofNat 64 (64 + 16 * (ph.n_sorts.toNat + ph.n_syms.toNat + ph.n_nodes.toNat)) := by
    rw [bv32_sw64_shl4_eq]; exact BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, bv64_ofNat_toNat_of_lt (by omega),
        bv64_ofNat_toNat_of_lt (by omega), bv64_ofNat_toNat_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega)
  rw [hsymE, hnodeE, hpoolE]
  let pOff := 64 + 16 * (ph.n_sorts.toNat + ph.n_syms.toNat + ph.n_nodes.toNat)
  have hpLt : pOff < 2 ^ 38 := by dsimp only [pOff]; omega
  have hlitE := bv64_align8_add_shl2 (n := ph.n_pool) (Nat.lt_trans hpLt (by decide))
  change ((BitVec.ofNat 64 pOff + (BitVec.setWidth 64 ph.n_pool <<< 2#64)) + 7#64) &&&
    0xFFFFFFFFFFFFFFF8#64 = BitVec.ofNat 64 (Wire.align8 (pOff + 4 * ph.n_pool.toNat)) at hlitE
  rw [Nat.mul_comm 4 ph.n_pool.toNat] at hlitE
  rw [hlitE]
  let lOff := Wire.align8 (pOff + ph.n_pool.toNat * 4)
  have hlLt : lOff < 2 ^ 38 + 2 ^ 35 := by
    have := Wire.align8_lt (pOff + ph.n_pool.toNat * 4); omega
  have hl8 : Wire.align8 (lOff + ph.n_lit.toNat * 8) = lOff + 8 * ph.n_lit.toNat := by
    have hm := Wire.align8_mod (pOff + ph.n_pool.toNat * 4)
    change ((lOff + ph.n_lit.toNat * 8 + 7) / 8) * 8 = lOff + 8 * ph.n_lit.toNat
    omega
  rw [hl8]
  have hassertE : BitVec.ofNat 64 lOff + (BitVec.setWidth 64 ph.n_lit <<< 3#64) =
      BitVec.ofNat 64 (lOff + 8 * ph.n_lit.toNat) := by
    rw [bv32_sw64_shl3_eq]; exact BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, bv64_ofNat_toNat_of_lt (by omega),
        bv64_ofNat_toNat_of_lt (by omega), bv64_ofNat_toNat_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)])
  rw [hassertE]
  let aOff := lOff + 8 * ph.n_lit.toNat
  have haLt : aOff < 2 ^ 39 := by dsimp only [aOff]; omega
  have hlemmaE := bv64_align8_add_shl2 (n := ph.n_asserts) (Nat.lt_trans haLt (by decide))
  change ((BitVec.ofNat 64 aOff + (BitVec.setWidth 64 ph.n_asserts <<< 2#64)) + 7#64) &&&
    0xFFFFFFFFFFFFFFF8#64 = BitVec.ofNat 64 (Wire.align8 (aOff + 4 * ph.n_asserts.toNat)) at hlemmaE
  rw [Nat.mul_comm 4 ph.n_asserts.toNat] at hlemmaE
  rw [hlemmaE]
  let mOff := Wire.align8 (aOff + ph.n_asserts.toNat * 4)
  have hmLt : mOff < 2 ^ 39 + 2 ^ 35 := by
    have := Wire.align8_lt (aOff + ph.n_asserts.toNat * 4); omega
  have htotE := bv64_align8_add_shl2 (n := ph.n_lemmas) (by omega : mOff < 2 ^ 40)
  change ((BitVec.ofNat 64 mOff + (BitVec.setWidth 64 ph.n_lemmas <<< 2#64)) + 7#64) &&&
    0xFFFFFFFFFFFFFFF8#64 = BitVec.ofNat 64 (Wire.align8 (mOff + 4 * ph.n_lemmas.toNat)) at htotE
  rw [Nat.mul_comm 4 ph.n_lemmas.toNat] at htotE
  rw [htotE]
  have htotLt : Wire.align8 (mOff + ph.n_lemmas.toNat * 4) < 2 ^ 40 := by
    have := Wire.align8_lt (mOff + ph.n_lemmas.toNat * 4); omega
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, htotLt⟩

private theorem certHdr_section_exprs (ch : CpcCertHdr) :
    let w := ch.toWire
    let lay := w.layout
    let sortE : BitVec 64 := 64#64
    let symE : BitVec 64 := sortE + (BitVec.setWidth 64 ch.n_sorts_x <<< 4#64)
    let nodeE : BitVec 64 := symE + (BitVec.setWidth 64 ch.n_syms_x <<< 4#64)
    let poolE : BitVec 64 := nodeE + (BitVec.setWidth 64 ch.n_nodes_x <<< 4#64)
    let litE : BitVec 64 :=
      ((poolE + (BitVec.setWidth 64 ch.n_pool_x <<< 2#64)) + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64
    let stepE : BitVec 64 := litE + (BitVec.setWidth 64 ch.n_lit_x <<< 3#64)
    let auxE : BitVec 64 :=
      ((stepE + (BitVec.setWidth 64 ch.step_words <<< 2#64)) + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64
    let totE : BitVec 64 :=
      ((auxE + BitVec.setWidth 64 ch.aux_bytes) + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64
    sortE = BitVec.ofNat 64 lay.sortXOff ∧
    symE = BitVec.ofNat 64 lay.symXOff ∧
    nodeE = BitVec.ofNat 64 lay.nodeXOff ∧
    poolE = BitVec.ofNat 64 lay.poolXOff ∧
    litE = BitVec.ofNat 64 lay.litXOff ∧
    stepE = BitVec.ofNat 64 lay.stepOff ∧
    auxE = BitVec.ofNat 64 lay.auxOff ∧
    totE = BitVec.ofNat 64 lay.totalBytes ∧
    lay.totalBytes < 2 ^ 40 := by
  dsimp only
  have hns : ch.toWire.nSortsX.toNat = ch.n_sorts_x.toNat := rfl
  have hny : ch.toWire.nSymsX.toNat = ch.n_syms_x.toNat := rfl
  have hnn : ch.toWire.nNodesX.toNat = ch.n_nodes_x.toNat := rfl
  have hnp : ch.toWire.nPoolX.toNat = ch.n_pool_x.toNat := rfl
  have hnl : ch.toWire.nLitX.toNat = ch.n_lit_x.toNat := rfl
  have hsw : ch.toWire.stepWords.toNat = ch.step_words.toNat := rfl
  have hab : ch.toWire.auxBytes.toNat = ch.aux_bytes.toNat := rfl
  have b1 := ch.n_sorts_x.isLt; have b2 := ch.n_syms_x.isLt; have b3 := ch.n_nodes_x.isLt
  have b4 := ch.n_pool_x.isLt; have b5 := ch.n_lit_x.isLt; have b6 := ch.step_words.isLt
  have b7 := ch.aux_bytes.isLt
  dsimp only [CertHeader.layout, certHeaderBytes, recordBytes]
  rw [hns, hny, hnn, hnp, hnl, hsw, hab]
  have hs : Wire.align8 (64 + ch.n_sorts_x.toNat * 16) = 64 + 16 * ch.n_sorts_x.toNat := by
    simp only [Wire.align8]; omega
  have hy : Wire.align8 (64 + 16 * ch.n_sorts_x.toNat + ch.n_syms_x.toNat * 16) =
      64 + 16 * (ch.n_sorts_x.toNat + ch.n_syms_x.toNat) := by
    simp only [Wire.align8]; omega
  have hn : Wire.align8
      (64 + 16 * (ch.n_sorts_x.toNat + ch.n_syms_x.toNat) + ch.n_nodes_x.toNat * 16) =
      64 + 16 * (ch.n_sorts_x.toNat + ch.n_syms_x.toNat + ch.n_nodes_x.toNat) := by
    simp only [Wire.align8]; omega
  rw [hs, hy, hn]
  have hsymE : (64#64 : BitVec 64) + (BitVec.setWidth 64 ch.n_sorts_x <<< 4#64) =
      BitVec.ofNat 64 (64 + 16 * ch.n_sorts_x.toNat) := by
    rw [bv32_sw64_shl4_eq]; exact BitVec.eq_of_toNat_eq (by
      have h64 : (64#64 : BitVec 64).toNat = 64 := rfl
      rw [bv64_add_toNat (by rw [h64, bv64_ofNat_toNat_of_lt (by omega)]; omega),
        h64, bv64_ofNat_toNat_of_lt (by omega), bv64_ofNat_toNat_of_lt (by omega)])
  have hnodeE : BitVec.ofNat 64 (64 + 16 * ch.n_sorts_x.toNat) +
      (BitVec.setWidth 64 ch.n_syms_x <<< 4#64) =
      BitVec.ofNat 64 (64 + 16 * (ch.n_sorts_x.toNat + ch.n_syms_x.toNat)) := by
    rw [bv32_sw64_shl4_eq]; exact BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, bv64_ofNat_toNat_of_lt (by omega),
        bv64_ofNat_toNat_of_lt (by omega), bv64_ofNat_toNat_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega)
  have hpoolE : BitVec.ofNat 64 (64 + 16 * (ch.n_sorts_x.toNat + ch.n_syms_x.toNat)) +
      (BitVec.setWidth 64 ch.n_nodes_x <<< 4#64) =
      BitVec.ofNat 64
        (64 + 16 * (ch.n_sorts_x.toNat + ch.n_syms_x.toNat + ch.n_nodes_x.toNat)) := by
    rw [bv32_sw64_shl4_eq]; exact BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, bv64_ofNat_toNat_of_lt (by omega),
        bv64_ofNat_toNat_of_lt (by omega), bv64_ofNat_toNat_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega)
  rw [hsymE, hnodeE, hpoolE]
  let pOff := 64 + 16 * (ch.n_sorts_x.toNat + ch.n_syms_x.toNat + ch.n_nodes_x.toNat)
  have hpLt : pOff < 2 ^ 38 := by dsimp only [pOff]; omega
  have hlitE := bv64_align8_add_shl2 (n := ch.n_pool_x) (Nat.lt_trans hpLt (by decide))
  change ((BitVec.ofNat 64 pOff + (BitVec.setWidth 64 ch.n_pool_x <<< 2#64)) + 7#64) &&&
    0xFFFFFFFFFFFFFFF8#64 = BitVec.ofNat 64 (Wire.align8 (pOff + 4 * ch.n_pool_x.toNat)) at hlitE
  rw [Nat.mul_comm 4 ch.n_pool_x.toNat] at hlitE
  rw [hlitE]
  let lOff := Wire.align8 (pOff + ch.n_pool_x.toNat * 4)
  have hlLt : lOff < 2 ^ 38 + 2 ^ 35 := by
    have := Wire.align8_lt (pOff + ch.n_pool_x.toNat * 4); omega
  have hl8 : Wire.align8 (lOff + ch.n_lit_x.toNat * 8) = lOff + 8 * ch.n_lit_x.toNat := by
    have hm := Wire.align8_mod (pOff + ch.n_pool_x.toNat * 4)
    change ((lOff + ch.n_lit_x.toNat * 8 + 7) / 8) * 8 = lOff + 8 * ch.n_lit_x.toNat
    omega
  rw [hl8]
  have hstepE : BitVec.ofNat 64 lOff + (BitVec.setWidth 64 ch.n_lit_x <<< 3#64) =
      BitVec.ofNat 64 (lOff + 8 * ch.n_lit_x.toNat) := by
    rw [bv32_sw64_shl3_eq]; exact BitVec.eq_of_toNat_eq (by
      rw [BitVec.toNat_add, bv64_ofNat_toNat_of_lt (by omega),
        bv64_ofNat_toNat_of_lt (by omega), bv64_ofNat_toNat_of_lt (by omega),
        Nat.mod_eq_of_lt (by omega)])
  rw [hstepE]
  let sOff := lOff + 8 * ch.n_lit_x.toNat
  have hsLt : sOff < 2 ^ 39 := by dsimp only [sOff]; omega
  have hauxE := bv64_align8_add_shl2 (n := ch.step_words) (Nat.lt_trans hsLt (by decide))
  change ((BitVec.ofNat 64 sOff + (BitVec.setWidth 64 ch.step_words <<< 2#64)) + 7#64) &&&
    0xFFFFFFFFFFFFFFF8#64 = BitVec.ofNat 64 (Wire.align8 (sOff + 4 * ch.step_words.toNat)) at hauxE
  rw [Nat.mul_comm 4 ch.step_words.toNat] at hauxE
  rw [hauxE]
  let xOff := Wire.align8 (sOff + ch.step_words.toNat * 4)
  have hxLt : xOff < 2 ^ 39 + 2 ^ 35 := by
    have := Wire.align8_lt (sOff + ch.step_words.toNat * 4); omega
  have htotE := bv64_align8_add_u32 (n := ch.aux_bytes) (by omega : xOff < 2 ^ 40)
  change ((BitVec.ofNat 64 xOff + BitVec.setWidth 64 ch.aux_bytes) + 7#64) &&&
    0xFFFFFFFFFFFFFFF8#64 = BitVec.ofNat 64 (Wire.align8 (xOff + ch.aux_bytes.toNat)) at htotE
  rw [htotE]
  have htotLt : Wire.align8 (xOff + ch.aux_bytes.toNat) < 2 ^ 40 := by
    have := Wire.align8_lt (xOff + ch.aux_bytes.toNat); omega
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, htotLt⟩

private theorem prob_layout_mod8 (w : ProbHeader) (hdt0 : w.nDt = 0) :
    w.layout.poolOff % 8 = 0 ∧
    w.layout.litOff = Wire.align8 (w.layout.poolOff + 4 * w.nPool.toNat) ∧
    w.layout.assertOff % 8 = 0 ∧
    w.layout.lemmaOff = Wire.align8 (w.layout.assertOff + 4 * w.nAsserts.toNat) ∧
    w.layout.lemmaOff % 8 = 0 ∧
    w.layout.totalBytes = Wire.align8 (w.layout.lemmaOff + 4 * w.nLemmas.toNat) ∧
    w.layout.litOff ≤ w.layout.lemmaOff ∧
    w.layout.lemmaOff ≤ w.layout.totalBytes := by
  dsimp only [ProbHeader.layout, probHeaderBytes, recordBytes]
  have hdt : w.nDt.toNat = 0 := by rw [hdt0]; rfl
  rw [hdt, Nat.zero_mul, Nat.add_zero, Wire.align8_idemp]
  have hmP := Wire.align8_mod
    (Wire.align8 (Wire.align8 (64 + w.nSorts.toNat * 16) + w.nSyms.toNat * 16) +
      w.nNodes.toNat * 16)
  generalize
    Wire.align8 (Wire.align8 (64 + w.nSorts.toNat * 16) + w.nSyms.toNat * 16) +
      w.nNodes.toNat * 16 = pPre at hmP ⊢
  have hmL := Wire.align8_mod (Wire.align8 pPre + w.nPool.toNat * 4)
  have h8 :
      Wire.align8 (Wire.align8 (Wire.align8 pPre + w.nPool.toNat * 4) + w.nLit.toNat * 8) =
        Wire.align8 (Wire.align8 pPre + w.nPool.toNat * 4) + 8 * w.nLit.toNat := by
    unfold Wire.align8 at hmL ⊢; omega
  rw [h8, Nat.mul_comm 4 w.nPool.toNat]
  generalize Wire.align8 (Wire.align8 pPre + w.nPool.toNat * 4) = lOff at hmL ⊢
  have hmA : (lOff + 8 * w.nLit.toNat) % 8 = 0 := by omega
  have hmM := Wire.align8_mod (lOff + 8 * w.nLit.toNat + w.nAsserts.toNat * 4)
  have hge1 := Wire.align8_ge (lOff + 8 * w.nLit.toNat + w.nAsserts.toNat * 4)
  have hge2 := Wire.align8_ge
    (Wire.align8 (lOff + 8 * w.nLit.toNat + w.nAsserts.toNat * 4) + w.nLemmas.toNat * 4)
  refine ⟨hmP, rfl, hmA,
    by rw [Nat.mul_comm w.nAsserts.toNat 4],
    hmM, by rw [Nat.mul_comm w.nLemmas.toNat 4], by omega, by omega⟩

private theorem cert_layout_mod8 (w : CertHeader) :
    w.layout.poolXOff % 8 = 0 ∧
    w.layout.litXOff = Wire.align8 (w.layout.poolXOff + 4 * w.nPoolX.toNat) ∧
    w.layout.stepOff % 8 = 0 ∧
    w.layout.auxOff = Wire.align8 (w.layout.stepOff + 4 * w.stepWords.toNat) ∧
    w.layout.litXOff ≤ w.layout.auxOff ∧
    w.layout.stepOff + 4 * w.stepWords.toNat ≤ w.layout.auxOff ∧
    w.layout.auxOff + w.auxBytes.toNat ≤ w.layout.totalBytes := by
  dsimp only [CertHeader.layout, certHeaderBytes, recordBytes]
  have hmP := Wire.align8_mod
    (Wire.align8 (Wire.align8 (64 + w.nSortsX.toNat * 16) + w.nSymsX.toNat * 16) +
      w.nNodesX.toNat * 16)
  generalize
    Wire.align8 (Wire.align8 (64 + w.nSortsX.toNat * 16) + w.nSymsX.toNat * 16) +
      w.nNodesX.toNat * 16 = pPre at hmP ⊢
  have hmL := Wire.align8_mod (Wire.align8 pPre + w.nPoolX.toNat * 4)
  have h8 :
      Wire.align8 (Wire.align8 (Wire.align8 pPre + w.nPoolX.toNat * 4) + w.nLitX.toNat * 8) =
        Wire.align8 (Wire.align8 pPre + w.nPoolX.toNat * 4) + 8 * w.nLitX.toNat := by
    unfold Wire.align8 at hmL ⊢; omega
  rw [h8, Nat.mul_comm 4 w.nPoolX.toNat]
  generalize Wire.align8 (Wire.align8 pPre + w.nPoolX.toNat * 4) = lOff at hmL ⊢
  have hmS : (lOff + 8 * w.nLitX.toNat) % 8 = 0 := by omega
  have hge1 := Wire.align8_ge (lOff + 8 * w.nLitX.toNat + w.stepWords.toNat * 4)
  have hge2 := Wire.align8_ge
    (Wire.align8 (lOff + 8 * w.nLitX.toNat + w.stepWords.toNat * 4) + w.auxBytes.toNat)
  refine ⟨hmP, rfl, hmS,
    by rw [Nat.mul_comm w.stepWords.toNat 4],
    by omega, by rw [Nat.mul_comm 4]; exact hge1, hge2⟩

private theorem wp_jnz_split {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {c : Arg Val .bool} {e1 e2 : Expr Val Cont rs}
    (ht : c.val = true → wp Γ Q X e1 m)
    (hf : c.val = false → wp Γ Q X e2 m) :
    wp Γ Q X (.jnz c e1 e2) m := by
  rw [wp_jnz]
  exact ⟨ht, hf⟩

private theorem ge64_and_fit_of_hdr_guard {ptr len : BitVec 64} {n : Nat}
    (hlen : len.toNat = n)
    (h1 : len.ult 64#64 = false)
    (h2 : (0xFFFFFFFFFFFFFFFF#64 - ptr).ult len = false) :
    64 ≤ n ∧ ptr.toNat + n < 2 ^ 64 ∧ n ≤ 2 ^ 64 := by
  have hge : 64 ≤ n := by
    rw [← hlen]
    simpa [BitVec.ult] using h1
  have hfit : ptr.toNat + n < 2 ^ 64 := by
    rw [← hlen]
    exact ult_sub_max_false_toNat h2
  exact ⟨hge, hfit, Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left _ _) hfit)⟩

private theorem exists_probHdr_focus {base : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : 64 ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) :
    ∃ ph : CpcProbHdr, probHdrAt bs = ph ∧
      (bytes base ph.toBytes ⋆ (bytes (base + 64#64) (bs.drop 64) ⋆ R)) m :=
  ⟨probHdrAt bs, rfl, bytes_focus_probHdr hlen hfit hm⟩

private theorem exists_certHdr_focus {base : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64}
    (hlen : 64 ≤ bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (bytes base bs ⋆ R) m) :
    ∃ ch : CpcCertHdr, certHdrAt bs = ch ∧
      (bytes base ch.toBytes ⋆ (bytes (base + 64#64) (bs.drop 64) ⋆ R)) m :=
  ⟨certHdrAt bs, rfl, bytes_focus_certHdr hlen hfit hm⟩

private theorem exists_probLayout (ph : CpcProbHdr) (hdt0 : ph.toWire.nDt = 0) :
    ∃ lay : ProbSectionLayout,
      ph.toWire.layout = lay ∧
      let sortE : BitVec 64 := 64#64
      let symE : BitVec 64 := sortE + (BitVec.setWidth 64 ph.n_sorts <<< 4#64)
      let nodeE : BitVec 64 := symE + (BitVec.setWidth 64 ph.n_syms <<< 4#64)
      let poolE : BitVec 64 := nodeE + (BitVec.setWidth 64 ph.n_nodes <<< 4#64)
      let litE : BitVec 64 :=
        ((poolE + (BitVec.setWidth 64 ph.n_pool <<< 2#64)) + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64
      let assertE : BitVec 64 := litE + (BitVec.setWidth 64 ph.n_lit <<< 3#64)
      let lemmaE : BitVec 64 :=
        ((assertE + (BitVec.setWidth 64 ph.n_asserts <<< 2#64)) + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64
      let totE : BitVec 64 :=
        ((lemmaE + (BitVec.setWidth 64 ph.n_lemmas <<< 2#64)) + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64
      (sortE = BitVec.ofNat 64 lay.sortOff ∧ symE = BitVec.ofNat 64 lay.symOff ∧
       nodeE = BitVec.ofNat 64 lay.nodeOff ∧ poolE = BitVec.ofNat 64 lay.poolOff ∧
       litE = BitVec.ofNat 64 lay.litOff ∧ assertE = BitVec.ofNat 64 lay.assertOff ∧
       lemmaE = BitVec.ofNat 64 lay.lemmaOff ∧ totE = BitVec.ofNat 64 lay.totalBytes ∧
       lay.totalBytes < 2 ^ 40) ∧
      (lay.poolOff % 8 = 0 ∧ lay.litOff = Wire.align8 (lay.poolOff + 4 * ph.n_pool.toNat) ∧
       lay.assertOff % 8 = 0 ∧ lay.lemmaOff = Wire.align8 (lay.assertOff + 4 * ph.n_asserts.toNat) ∧
       lay.lemmaOff % 8 = 0 ∧ lay.totalBytes = Wire.align8 (lay.lemmaOff + 4 * ph.n_lemmas.toNat) ∧
       lay.litOff ≤ lay.lemmaOff ∧ lay.lemmaOff ≤ lay.totalBytes) :=
  ⟨ph.toWire.layout, rfl, probHdr_section_exprs ph hdt0, prob_layout_mod8 ph.toWire hdt0⟩

private theorem exists_certLayout (ch : CpcCertHdr) :
    ∃ lay : CertSectionLayout,
      ch.toWire.layout = lay ∧
      let sortE : BitVec 64 := 64#64
      let symE : BitVec 64 := sortE + (BitVec.setWidth 64 ch.n_sorts_x <<< 4#64)
      let nodeE : BitVec 64 := symE + (BitVec.setWidth 64 ch.n_syms_x <<< 4#64)
      let poolE : BitVec 64 := nodeE + (BitVec.setWidth 64 ch.n_nodes_x <<< 4#64)
      let litE : BitVec 64 :=
        ((poolE + (BitVec.setWidth 64 ch.n_pool_x <<< 2#64)) + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64
      let stepE : BitVec 64 := litE + (BitVec.setWidth 64 ch.n_lit_x <<< 3#64)
      let auxE : BitVec 64 :=
        ((stepE + (BitVec.setWidth 64 ch.step_words <<< 2#64)) + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64
      let totE : BitVec 64 :=
        ((auxE + BitVec.setWidth 64 ch.aux_bytes) + 7#64) &&& 0xFFFFFFFFFFFFFFF8#64
      (sortE = BitVec.ofNat 64 lay.sortXOff ∧ symE = BitVec.ofNat 64 lay.symXOff ∧
       nodeE = BitVec.ofNat 64 lay.nodeXOff ∧ poolE = BitVec.ofNat 64 lay.poolXOff ∧
       litE = BitVec.ofNat 64 lay.litXOff ∧ stepE = BitVec.ofNat 64 lay.stepOff ∧
       auxE = BitVec.ofNat 64 lay.auxOff ∧ totE = BitVec.ofNat 64 lay.totalBytes ∧
       lay.totalBytes < 2 ^ 40) ∧
      (lay.poolXOff % 8 = 0 ∧ lay.litXOff = Wire.align8 (lay.poolXOff + 4 * ch.n_pool_x.toNat) ∧
       lay.stepOff % 8 = 0 ∧ lay.auxOff = Wire.align8 (lay.stepOff + 4 * ch.step_words.toNat) ∧
       lay.litXOff ≤ lay.auxOff ∧ lay.stepOff + 4 * ch.step_words.toNat ≤ lay.auxOff ∧
       lay.auxOff + ch.aux_bytes.toNat ≤ lay.totalBytes) :=
  ⟨ch.toWire.layout, rfl, certHdr_section_exprs ch, cert_layout_mod8 ch.toWire⟩

private theorem rawProbFramed_of_hdr {in0 : List UInt8} {ph : CpcProbHdr}
    {lay : ProbSectionLayout} (hph : probHdrAt in0 = ph) (hlay : ph.toWire.layout = lay)
    (hge : 64 ≤ in0.length) (hhv : ph.toWire.headerValid = true)
    (hdt0 : ph.toWire.nDt = 0)
    (hns : ph.n_sorts.toNat < 4294967295)
    (hny : ph.n_syms.toNat < 4294967295)
    (hnn : ph.n_nodes.toNat < 4294967295)
    (hpb : ph.prob_bytes.toNat = lay.totalBytes)
    (htot : lay.totalBytes + ph.rom_bytes.toNat = in0.length)
    (hp1 : ph.n_pool.toNat % 2 = 1 → u32AtBytes in0 (lay.poolOff / 4 + ph.n_pool.toNat) = 0)
    (hp2 : ph.n_asserts.toNat % 2 = 1 →
      u32AtBytes in0 (lay.assertOff / 4 + ph.n_asserts.toNat) = 0)
    (hp3 : ph.n_lemmas.toNat % 2 = 1 →
      u32AtBytes in0 (lay.lemmaOff / 4 + ph.n_lemmas.toNat) = 0) :
    RawProbFramed in0 ∧ (probHdrAt in0).toWire.nDt = 0 := by
  unfold RawProbFramed
  dsimp only
  rw [hph, hlay]
  exact ⟨⟨hge, hhv, fun hodd => by rw [hdt0] at hodd; simp at hodd,
    hns, hny, hnn, hpb, htot, hp1, hp2, hp3⟩, hdt0⟩

private theorem rawCertFramed_of_hdr {cert : List UInt8} {ch : CpcCertHdr}
    {lay : CertSectionLayout} (hch : certHdrAt cert = ch) (hlay : ch.toWire.layout = lay)
    (hge : 64 ≤ cert.length) (hhv : ch.toWire.headerValid = true)
    (hscr : ch.scratch_bytes.toNat % 8 = 0)
    (hns : ch.n_steps.toNat < 4294967295)
    (htot : lay.totalBytes = cert.length)
    (hp1 : ch.n_pool_x.toNat % 2 = 1 →
      u32AtBytes cert (lay.poolXOff / 4 + ch.n_pool_x.toNat) = 0)
    (hp2 : ch.step_words.toNat % 2 = 1 →
      u32AtBytes cert (lay.stepOff / 4 + ch.step_words.toNat) = 0)
    (haux : ∀ k, lay.auxOff + ch.aux_bytes.toNat ≤ k → k < lay.totalBytes → cert.getD k 0 = 0)
    (hwalk : RawStepsWalk cert lay.stepOff 0 ch.n_steps.toNat ch.step_words.toNat) :
    RawCertFramed cert := by
  unfold RawCertFramed
  dsimp only
  rw [hch, hlay]
  exact ⟨hge, hhv, hscr, hns, htot, hp1, hp2, haux, hwalk⟩

/-! ## 2. Header & Step-Stream Framing WP Proofs -/

public theorem cpc_prob_hdr_ok_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) :
    ∀ xs m Q X, cpcProbHdrOkSpec xs m Q X → Func.wp Γ cpc_prob_hdr_ok_body xs m Q X := by
  rintro ⟨in0Ptr, in0Len, ⟨⟩⟩ m Q X ⟨in0, R, hlenEq, hm, hQ⟩
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  unfold Func.wp cpc_prob_hdr_ok_body
  c0_hstraight
  refine wp_jnz_split (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hc1 => ?_)
  c0_hstraight
  refine wp_jnz_split (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hc2 => ?_)
  rcases ge64_and_fit_of_hdr_guard hlenEq hc1 hc2 with ⟨hge64N, hfit, hfitLe⟩
  clear hc1 hc2
  rcases exists_probHdr_focus hge64N hfitLe hm with ⟨ph, hphEq, hmHdr⟩
  have hhm : CtxBox ((bytes in0Ptr in0 ⋆ R) m) := hm
  have hhQ : CtxBox (∀ r, (r = 0#64 ∨ r = 1#64) →
    (r = 1#64 → in0Ptr.toNat + in0.length < 2 ^ 64 ∧ RawProbFramed in0 ∧
      (probHdrAt in0).toWire.nDt = 0) → Q (r, ()) m) := hQ
  clear hm hQ
  iterate 10
    (step_prob_load ph hmHdr; (try c0_hfast_nogrp_nobound); all_goals try exact herr0)
  iterate 8 ((try c0_hstraight); step_prob_load ph hmHdr)
  try c0_hstraight
  have hdt0 : ph.toWire.nDt = 0 :=
    congrArg UInt32.ofBitVec (show ph.n_dt = 0#32 by assumption)
  rcases exists_probLayout ph hdt0 with
    ⟨lay, hlayEq,
     ⟨hsortE, hsymE, hnodeE, hpoolE, hlitE, hassertE, hlemmaE, htotE, htotLt⟩,
     ⟨hpm8, hlitAl, ham8, hlemAl, hmm8, htotAl, hlitLeLem, hlemLeTot⟩⟩
  simp only [BitVec.shiftLeft_eq',
    show (2#64 : BitVec 64).toNat = 2 from rfl,
    show (3#64 : BitVec 64).toNat = 3 from rfl,
    show (4#64 : BitVec 64).toNat = 4 from rfl]
    at hpoolE hlitE hassertE hlemmaE htotE
  simp only [
    show (OfNat.ofNat 7 : Val (Ty.bits 64)) = 7#64 from rfl,
    show (OfNat.ofNat 64 : Val (Ty.bits 64)) = 64#64 from rfl,
    show (~~~(7#64 : BitVec 64)) = 0xFFFFFFFFFFFFFFF8#64 from rfl]
  simp only [htotE]
  simp only [hlemmaE]
  simp only [hassertE]
  simp only [hpoolE]
  clear hsortE hsymE hnodeE hpoolE hlitE hassertE hlemmaE htotE
  c0_hfast_nogrp_nobound; all_goals try exact herr0
  step_prob_load ph hmHdr
  c0_hfast_nogrp_nobound; all_goals try exact herr0
  have hpbEq : BitVec.ofNat 64 lay.totalBytes = BitVec.setWidth 64 ph.prob_bytes := by
    assumption
  have htotEq :
      BitVec.ofNat 64 lay.totalBytes + BitVec.setWidth 64 ph.rom_bytes = in0Len := by
    assumption
  have hpbNat : ph.prob_bytes.toNat = lay.totalBytes := by
    have h1 := congrArg BitVec.toNat hpbEq
    rw [bv64_ofNat_toNat_of_lt (by omega), bv32_setWidth64_toNat] at h1
    exact h1.symm
  have htotIn0 : lay.totalBytes + ph.rom_bytes.toNat = in0.length := by
    have h1 := congrArg BitVec.toNat htotEq
    have hrLt := ph.rom_bytes.isLt
    rw [hlenEq, bv64_add_toNat (by
      rw [bv64_ofNat_toNat_of_lt (by omega), bv32_setWidth64_toNat]; omega),
      bv64_ofNat_toNat_of_lt (by omega), bv32_setWidth64_toNat] at h1
    exact h1
  have hhv : ph.toWire.headerValid = true := by
    unfold ProbHeader.headerValid CpcProbHdr.toWire probMagic formatVersion
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨⟨⟨⟨congrArg UInt32.ofBitVec (show ph.magic = 0x31435043#32 by assumption),
      congrArg UInt32.ofBitVec (show ph.version = 1#32 by assumption)⟩,
      congrArg UInt32.ofBitVec (show ph.reserved0 = 0#32 by assumption)⟩,
      congrArg UInt32.ofBitVec (show ph.reserved1 = 0#32 by assumption)⟩,
      congrArg UInt32.ofBitVec (show ph.reserved2 = 0#32 by assumption)⟩,
      congrArg UInt32.ofBitVec (show ph.reserved3 = 0#32 by assumption)⟩
  have h429 : (OfNat.ofNat 4294967295 : Val (Ty.bits 32)).toNat = 4294967295 := rfl
  have hnsLt : ph.n_sorts.toNat < 4294967295 := by simp only [h429] at *; omega
  have hnyLt : ph.n_syms.toNat < 4294967295 := by simp only [h429] at *; omega
  have hnnLt : ph.n_nodes.toNat < 4294967295 := by simp only [h429] at *; omega
  refine wp_join0_same
    (ph.n_pool.toNat % 2 = 1 → u32AtBytes in0 (lay.poolOff / 4 + ph.n_pool.toNat) = 0)
    (fun _j1 hpad1 => ?_) (fun _j1 _hJ1 => ?_)
  · refine wp_join0_same
      (ph.n_asserts.toNat % 2 = 1 →
        u32AtBytes in0 (lay.assertOff / 4 + ph.n_asserts.toNat) = 0)
      (fun _j2 hpad2 => ?_) (fun _j2 _hJ2 => ?_)
    · refine wp_join0_same
        (ph.n_lemmas.toNat % 2 = 1 →
          u32AtBytes in0 (lay.lemmaOff / 4 + ph.n_lemmas.toNat) = 0)
        (fun _j3 hpad3 => ?_) (fun _j3 _hJ3 => ?_)
      · c0_hfast_nogrp_nobound
        exact hhQ.elim 1#64 (Or.inr rfl) (fun _ =>
          ⟨hfit, rawProbFramed_of_hdr hphEq hlayEq hge64N hhv hdt0
            hnsLt hnyLt hnnLt hpbNat htotIn0 hpad1 hpad2 hpad3⟩)
      · c0_hfast_nogrp_nobound
        step_prob_load ph hmHdr
        c0_hfast_nogrp_nobound
        · try c0_hstraight
          step_prob_load ph hmHdr
          try c0_hstraight
          have hodd : ph.n_lemmas.toNat % 2 = 1 := bv32_odd_of_and1_ne0 (by assumption)
          apply wp_call_of_spec
          dsimp only [vals, Arg.val]
          apply hRd32
          have hptr :
              in0Ptr + BitVec.ofNat 64 lay.lemmaOff =
                in0Ptr + BitVec.ofNat 64 (4 * (lay.lemmaOff / 4)) := by
            congr 1; congr 1; omega
          refine ⟨in0Ptr, in0, lay.lemmaOff / 4, R, hptr, hfit, ?_, hhm.elim, ?_⟩
          · rw [bv32_setWidth64_toNat]
            have hpadEq := align8_odd_u32_pad hmm8 hodd
            omega
          · rw [bv32_setWidth64_toNat]
            c0_hfast_nogrp_nobound
            · exact herr0
            · apply _hJ3
              have hw0 :
                  BitVec.ofNat 32 (u32AtBytes in0 (lay.lemmaOff / 4 + ph.n_lemmas.toNat)) =
                  0#32 := by assumption
              have h1 := congrArg BitVec.toNat hw0
              have hlt32 := u32AtBytes_lt in0 (lay.lemmaOff / 4 + ph.n_lemmas.toNat)
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32] at h1
              intro _; exact h1
        · apply _hJ3
          intro hodd
          exact absurd (show ph.n_lemmas &&& 1#32 = 0#32 by assumption)
            (bv32_and1_ne0_of_odd hodd)
    · c0_hfast_nogrp_nobound
      step_prob_load ph hmHdr
      c0_hfast_nogrp_nobound
      · try c0_hstraight
        step_prob_load ph hmHdr
        try c0_hstraight
        have hodd : ph.n_asserts.toNat % 2 = 1 := bv32_odd_of_and1_ne0 (by assumption)
        apply wp_call_of_spec
        dsimp only [vals, Arg.val]
        apply hRd32
        have hptr :
            in0Ptr + BitVec.ofNat 64 lay.assertOff =
              in0Ptr + BitVec.ofNat 64 (4 * (lay.assertOff / 4)) := by
          congr 1; congr 1; omega
        refine ⟨in0Ptr, in0, lay.assertOff / 4, R, hptr, hfit, ?_, hhm.elim, ?_⟩
        · rw [bv32_setWidth64_toNat]
          have hpadEq := align8_odd_u32_pad ham8 hodd
          omega
        · rw [bv32_setWidth64_toNat]
          c0_hfast_nogrp_nobound
          · exact herr0
          · apply _hJ2
            have hw0 :
                BitVec.ofNat 32 (u32AtBytes in0 (lay.assertOff / 4 + ph.n_asserts.toNat)) =
                0#32 := by assumption
            have h1 := congrArg BitVec.toNat hw0
            have hlt32 := u32AtBytes_lt in0 (lay.assertOff / 4 + ph.n_asserts.toNat)
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32] at h1
            intro _; exact h1
      · apply _hJ2
        intro hodd
        exact absurd (show ph.n_asserts &&& 1#32 = 0#32 by assumption)
          (bv32_and1_ne0_of_odd hodd)
  · c0_hfast_nogrp_nobound
    step_prob_load ph hmHdr
    c0_hfast_nogrp_nobound
    · try c0_hstraight
      step_prob_load ph hmHdr
      try c0_hstraight
      have hodd : ph.n_pool.toNat % 2 = 1 := bv32_odd_of_and1_ne0 (by assumption)
      apply wp_call_of_spec
      dsimp only [vals, Arg.val]
      apply hRd32
      have hptr :
          in0Ptr + BitVec.ofNat 64 lay.poolOff =
            in0Ptr + BitVec.ofNat 64 (4 * (lay.poolOff / 4)) := by
        congr 1; congr 1; omega
      refine ⟨in0Ptr, in0, lay.poolOff / 4, R, hptr, hfit, ?_, hhm.elim, ?_⟩
      · rw [bv32_setWidth64_toNat]
        have hpadEq := align8_odd_u32_pad hpm8 hodd
        omega
      · rw [bv32_setWidth64_toNat]
        c0_hfast_nogrp_nobound
        · exact herr0
        · apply _hJ1
          have hw0 :
              BitVec.ofNat 32 (u32AtBytes in0 (lay.poolOff / 4 + ph.n_pool.toNat)) =
              0#32 := by assumption
          have h1 := congrArg BitVec.toNat hw0
          have hlt32 := u32AtBytes_lt in0 (lay.poolOff / 4 + ph.n_pool.toNat)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32] at h1
          intro _; exact h1
    · apply _hJ1
      intro hodd
      exact absurd (show ph.n_pool &&& 1#32 = 0#32 by assumption)
        (bv32_and1_ne0_of_odd hodd)

public theorem cpc_check_step_framing_wp (Γ : Env) :
    ∀ xs m Q X, cpcCheckStepFramingSpec xs m Q X →
      Func.wp Γ cpc_check_step_framing_body xs m Q X := by
  rintro ⟨stepBase, nSteps, stepWords, ⟨⟩⟩ m Q X
    ⟨base, bs, stepOff, R, hsb, hfit, hnsLt, hswFit, hm, hQ⟩
  subst hsb
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hnsMax : nSteps.toNat < 4294967295 := by simpa [noneId] using hnsLt
  have hswMax : stepWords.toNat < 2 ^ 32 := stepWords.isLt
  have hhm : CtxBox ((bytes base bs ⋆ R) m) := hm
  clear hm
  unfold Func.wp cpc_check_step_framing_body
  sym =>
    fsteps_nogrp
    ftactic =>
      refine wp_loop_inv_same (ts := [i64, i32])
        (fun (pos, s, ()) =>
          s.toNat ≤ nSteps.toNat ∧
          pos.toNat ≤ stepWords.toNat ∧
          (RawStepsWalk bs stepOff pos.toNat (nSteps.toNat - s.toNat) stepWords.toNat →
            RawStepsWalk bs stepOff 0 nSteps.toNat stepWords.toNat))
        (fun (_, s, ()) => nSteps.toNat - s.toNat)
        (fun _j0 _hJ => ?_) (fun _jL (pos, s, ()) hinv _ih => ?_)
      · sym =>
          fsteps
          tactic =>
            change 0 ≤ nSteps.toNat ∧ 0 ≤ stepWords.toNat ∧
              (RawStepsWalk bs stepOff 0 (nSteps.toNat - 0) stepWords.toNat → _)
            rw [Nat.sub_zero]
            exact ⟨Nat.zero_le _, Nat.zero_le _, id⟩
      · rcases hinv with ⟨hs_le, hpos_le, hwalkK⟩
        sym =>
          fsteps_nogrp
          · tactic => exact herr0
          · ftactic =>
              have hs_ltN : s.toNat < nSteps.toNat := by bv_omega
              have hpos4_le : pos.toNat + 4 ≤ stepWords.toNat := by bv_omega
              have hshEq : stepOff + 4 * pos.toNat + 16 ≤ bs.length := by omega
              have hmSh := bytes_focus_stepHdr (off := stepOff + 4 * pos.toNat)
                hshEq (by omega) hhm.elim
              have hptrSh :
                  base + BitVec.ofNat 64 stepOff + (pos <<< (2 : Val i64)) =
                    base + BitVec.ofNat 64 (stepOff + 4 * pos.toNat) := by
                change base + BitVec.ofNat 64 stepOff + (pos <<< 2#64) = _
                rw [bv64_shl2_eq (by omega), ptr_add_ofNat_assoc]
              rw [← hptrSh] at hmSh
              sym =>
                fsteps
                all_goals ftactic => try exact herr0
                · tactic =>
                    have hs1 : (s + (1 : Val i32)).toNat = s.toNat + 1 := by
                      change (s + 1#32).toNat = s.toNat + 1
                      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                    rw [hs1]; omega
                · tactic =>
                    dsimp only [i64, i32, Val] at *
                    have ho2 : (OfNat.ofNat 2 : BitVec 64) = 2#64 := rfl
                    simp +zetaDelta only [ho2, BitVec.shiftLeft_eq',
                      show (2#64 : BitVec 64).toNat = 2 from rfl,
                      Nat.add_sub_cancel_left,
                      CpcStepHdr.slice_n_prem, CpcStepHdr.slice_n_arg] at *
                    have h4 : BitVec.ofInt 32 (Int.ofBytes
                        (Int.toBytes 4
                          (stepHdrAt bs (stepOff + 4 * pos.toNat)).n_prem.toInt)) =
                        (stepHdrAt bs (stepOff + 4 * pos.toNat)).n_prem :=
                      BitVec.ofInt_ofBytes_toBytes 32 4 rfl _
                    have h5 : BitVec.ofInt 32 (Int.ofBytes
                        (Int.toBytes 4
                          (stepHdrAt bs (stepOff + 4 * pos.toNat)).n_arg.toInt)) =
                        (stepHdrAt bs (stepOff + 4 * pos.toNat)).n_arg :=
                      BitVec.ofInt_ofBytes_toBytes 32 4 rfl _
                    simp only [h4, h5] at *
                    let sh := stepHdrAt bs (stepOff + 4 * pos.toNat)
                    have hs1 : (s + (1 : BitVec 32)).toNat = s.toNat + 1 := by
                      change (s + 1#32).toNat = s.toNat + 1
                      rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
                    have hnpLt := sh.n_prem.isLt; have hnaLt := sh.n_arg.isLt
                    have hnpEq : (stepHdrAt bs (stepOff + 4 * pos.toNat)).n_prem = sh.n_prem := rfl
                    have hnaEq : (stepHdrAt bs (stepOff + 4 * pos.toNat)).n_arg = sh.n_arg := rfl
                    have hnpW : sh.toWire.nPrem.toNat = sh.n_prem.toNat := rfl
                    have hnaW : sh.toWire.nArg.toNat = sh.n_arg.toNat := rfl
                    have hnextToNat :
                        (pos + (4 : BitVec 64) + BitVec.setWidth 64 sh.n_prem +
                          BitVec.setWidth 64 sh.n_arg).toNat =
                        pos.toNat + 4 + sh.toWire.nPrem.toNat + sh.toWire.nArg.toNat := by
                      change (pos + 4#64 + BitVec.setWidth 64 sh.n_prem +
                        BitVec.setWidth 64 sh.n_arg).toNat = _
                      have ha1 : (pos + 4#64).toNat = pos.toNat + 4 :=
                        bv64_add_toNat (by
                          rw [show (4#64 : BitVec 64).toNat = 4 from rfl]; omega)
                      have ha2 : (pos + 4#64 + BitVec.setWidth 64 sh.n_prem).toNat =
                          pos.toNat + 4 + sh.n_prem.toNat := by
                        rw [bv64_add_toNat (by rw [ha1, bv32_setWidth64_toNat]; omega),
                          ha1, bv32_setWidth64_toNat]
                      rw [bv64_add_toNat (by rw [ha2, bv32_setWidth64_toNat]; omega),
                        ha2, bv32_setWidth64_toNat]
                      rfl
                    have hnext_le :
                        pos.toNat + 4 + sh.toWire.nPrem.toNat + sh.toWire.nArg.toNat ≤
                          stepWords.toNat := by
                      have h1 : ¬ stepWords.toNat % 2 ^ 64 <
                          (pos.toNat + (4 : BitVec 64).toNat +
                            (stepHdrAt bs (stepOff + 4 * pos.toNat)).n_prem.toNat +
                            (stepHdrAt bs (stepOff + 4 * pos.toNat)).n_arg.toNat) % 2 ^ 64 := by
                        assumption
                      rw [hnpEq, hnaEq, show (4 : BitVec 64).toNat = 4 from rfl] at h1
                      have hmod1 : stepWords.toNat % 2 ^ 64 = stepWords.toNat :=
                        Nat.mod_eq_of_lt (by omega)
                      have hmod2 :
                          (pos.toNat + 4 + sh.n_prem.toNat + sh.n_arg.toNat) % 2 ^ 64 =
                          pos.toNat + 4 + sh.toWire.nPrem.toNat + sh.toWire.nArg.toNat := by
                        rw [hnpW, hnaW]
                        exact Nat.mod_eq_of_lt (by omega)
                      rw [hmod1, hmod2] at h1
                      exact Nat.not_lt.mp h1
                    have hopcNe : ¬ (sh.opc_flags &&& 0xFFFF#32 = 0#32) := by
                      change ¬ (sh.opc_flags &&& (65535 : BitVec 32) = 0)
                      assumption
                    have hopcW : sh.toWire.opc ≠ 0 := by
                      intro h0
                      apply hopcNe
                      have h16 : sh.opc_flags.toNat % 65536 = 0 :=
                        congrArg UInt16.toNat h0
                      have hand : (sh.opc_flags &&& 0xFFFF#32).toNat =
                          sh.opc_flags.toNat % 65536 := by
                        rw [BitVec.toNat_and, show (0xFFFF#32 : BitVec 32).toNat = 65535 from rfl]
                        exact Nat.and_two_pow_sub_one_eq_mod sh.opc_flags.toNat 16
                      apply BitVec.eq_of_toNat_eq
                      rw [hand, h16]; rfl
                    change (s + (1 : BitVec 32)).toNat ≤ nSteps.toNat ∧
                      (pos + (4 : BitVec 64) + BitVec.setWidth 64 sh.n_prem +
                        BitVec.setWidth 64 sh.n_arg).toNat ≤ stepWords.toNat ∧ _
                    rw [hs1, hnextToNat]
                    refine ⟨by omega, hnext_le, fun hrem => hwalkK ?_⟩
                    have hsubEq : nSteps.toNat - s.toNat = (nSteps.toNat - (s.toNat + 1)) + 1 := by
                      omega
                    rw [hsubEq]
                    exact ⟨hpos4_le, hopcW, hnext_le, hrem⟩
          · ftactic =>
              have hs_eq : s.toNat = nSteps.toNat := by bv_omega
              refine wp_join_same (ts := [i64])
                (fun (r, ()) =>
                  (r = 0#64 ∨ r = 1#64) ∧
                  (r = 1#64 → RawStepsWalk bs stepOff 0 nSteps.toNat stepWords.toNat))
                (fun _jr (r, ()) ⟨hr01, hr1⟩ => ?_) (fun _jr _hJr => ?_)
              · sym =>
                  fsteps
                  tactic => exact hQ r hr01 hr1
              · sym =>
                  fsteps
                  · tactic =>
                      have hposEq : pos = BitVec.setWidth 64 stepWords := by assumption
                      have hpN : pos.toNat = stepWords.toNat := by
                        have h1 := congrArg BitVec.toNat hposEq
                        rwa [bv32_setWidth64_toNat] at h1
                      refine ⟨Or.inr rfl, fun _ => hwalkK ?_⟩
                      rw [hs_eq, Nat.sub_self]
                      exact hpN
                  · tactic =>
                      exact ⟨Or.inl rfl, fun h => absurd h (by decide)⟩

public theorem cpc_cert_hdr_ok_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hZero : Γ.Has "cpc_check_zero_bytes" cpcCheckZeroBytesSpec)
    (hStepF : Γ.Has "cpc_check_step_framing" cpcCheckStepFramingSpec) :
    ∀ xs m Q X, cpcCertHdrOkSpec xs m Q X → Func.wp Γ cpc_cert_hdr_ok_body xs m Q X := by
  rintro ⟨certPtr, certLen, ⟨⟩⟩ m Q X ⟨cert, R, hlenEq, hm, hQ⟩
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  unfold Func.wp cpc_cert_hdr_ok_body
  c0_hstraight
  refine wp_jnz_split (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hc1 => ?_)
  c0_hstraight
  refine wp_jnz_split (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hc2 => ?_)
  rcases ge64_and_fit_of_hdr_guard hlenEq hc1 hc2 with ⟨hge64N, hfit, hfitLe⟩
  clear hc1 hc2
  rcases exists_certHdr_focus hge64N hfitLe hm with ⟨ch, hchEq, hmHdr⟩
  have hhm : CtxBox ((bytes certPtr cert ⋆ R) m) := hm
  have hhQ : CtxBox (∀ r, (r = 0#64 ∨ r = 1#64) →
    (r = 1#64 → certPtr.toNat + cert.length < 2 ^ 64 ∧ RawCertFramed cert) →
      Q (r, ()) m) := hQ
  clear hm hQ
  iterate 8
    (step_cert_load ch hmHdr; (try c0_hfast_nogrp_nobound); all_goals try exact herr0)
  iterate 7 ((try c0_hstraight); step_cert_load ch hmHdr)
  try c0_hstraight
  rcases exists_certLayout ch with
    ⟨lay, hlayEq,
     ⟨hsortE, hsymE, hnodeE, hpoolE, hlitE, hstepE, hauxE, htotE, htotLt⟩,
     ⟨hpm8, hlitAl, hsm8, hauxAl, hlitLeAux, hstepBound, hauxBound⟩⟩
  simp only [BitVec.shiftLeft_eq',
    show (2#64 : BitVec 64).toNat = 2 from rfl,
    show (3#64 : BitVec 64).toNat = 3 from rfl,
    show (4#64 : BitVec 64).toNat = 4 from rfl]
    at hpoolE hlitE hstepE hauxE htotE
  simp only [
    show (OfNat.ofNat 7 : Val (Ty.bits 64)) = 7#64 from rfl,
    show (OfNat.ofNat 64 : Val (Ty.bits 64)) = 64#64 from rfl,
    show (~~~(7#64 : BitVec 64)) = 0xFFFFFFFFFFFFFFF8#64 from rfl]
  simp only [htotE]
  simp only [hauxE]
  simp only [hstepE]
  simp only [hpoolE]
  clear hsortE hsymE hnodeE hpoolE hlitE hstepE hauxE htotE
  c0_hfast_nogrp_nobound; all_goals try exact herr0
  have htotEq : BitVec.ofNat 64 lay.totalBytes = certLen := by assumption
  have htotLen : lay.totalBytes = cert.length := by
    have h2 := congrArg BitVec.toNat htotEq
    rw [bv64_ofNat_toNat_of_lt (by omega), hlenEq] at h2
    exact h2
  have hhv : ch.toWire.headerValid = true := by
    unfold CertHeader.headerValid CpcCertHdr.toWire certMagic formatVersion
    simp only [Bool.and_eq_true, beq_iff_eq]
    exact ⟨⟨⟨⟨⟨congrArg UInt32.ofBitVec (show ch.magic = 0x50435043#32 by assumption),
      congrArg UInt32.ofBitVec (show ch.version = 1#32 by assumption)⟩,
      congrArg UInt32.ofBitVec (show ch.reserved0 = 0#32 by assumption)⟩,
      congrArg UInt32.ofBitVec (show ch.reserved1 = 0#32 by assumption)⟩,
      congrArg UInt32.ofBitVec (show ch.reserved2 = 0#32 by assumption)⟩,
      congrArg UInt32.ofBitVec (show ch.reserved3 = 0#32 by assumption)⟩
  have hscr8 : ch.scratch_bytes.toNat % 8 = 0 := by
    have h1 := congrArg BitVec.toNat (show ch.scratch_bytes &&& 7#32 = 0#32 by assumption)
    rw [BitVec.toNat_and, show (7#32 : BitVec 32).toNat = 7 from rfl,
      show (0#32 : BitVec 32).toNat = 0 from rfl] at h1
    have hmod : ch.scratch_bytes.toNat &&& 7 = ch.scratch_bytes.toNat % 8 :=
      Nat.and_two_pow_sub_one_eq_mod ch.scratch_bytes.toNat 3
    omega
  have h429 : (OfNat.ofNat 4294967295 : Val (Ty.bits 32)).toNat = 4294967295 := rfl
  have hnsLt : ch.n_steps.toNat < 4294967295 := by simp only [h429] at *; omega
  have hnsLtNone : ch.n_steps.toNat < noneId.toNat := hnsLt
  refine wp_join0_same
    (ch.n_pool_x.toNat % 2 = 1 →
      u32AtBytes cert (lay.poolXOff / 4 + ch.n_pool_x.toNat) = 0)
    (fun _j1 hpad1 => ?_) (fun _j1 _hJ1 => ?_)
  · refine wp_join0_same
      (ch.step_words.toNat % 2 = 1 →
        u32AtBytes cert (lay.stepOff / 4 + ch.step_words.toNat) = 0)
      (fun _j2 hpad2 => ?_) (fun _j2 _hJ2 => ?_)
    · try c0_hstraight
      step_cert_load ch hmHdr
      try c0_hstraight
      apply wp_call_of_spec
      dsimp only [vals, Arg.val]
      apply hZero
      have hloEq :
          (BitVec.ofNat 64 lay.auxOff + BitVec.setWidth 64 ch.aux_bytes).toNat =
            lay.auxOff + ch.aux_bytes.toNat := by
        have habLt := ch.aux_bytes.isLt
        rw [bv64_add_toNat (by
          rw [bv64_ofNat_toNat_of_lt (by omega), bv32_setWidth64_toNat]; omega),
          bv64_ofNat_toNat_of_lt (by omega), bv32_setWidth64_toNat]
      have hhiEq : (BitVec.ofNat 64 lay.totalBytes).toNat = lay.totalBytes :=
        bv64_ofNat_toNat_of_lt (by omega)
      refine ⟨cert, R, hfit, by rw [hloEq, hhiEq]; exact hauxBound,
        by rw [hhiEq]; omega, hhm.elim, fun rz hrz01 hrz1 => ?_⟩
      c0_hfast_nogrp_nobound
      · exact herr0
      · try c0_hstraight
        step_cert_load ch hmHdr
        try c0_hstraight
        step_cert_load ch hmHdr
        try c0_hstraight
        have hrzEq1 : rz = 1#64 := by bv_omega
        have hauxZeros : ∀ k,
            lay.auxOff + ch.aux_bytes.toNat ≤ k → k < lay.totalBytes → cert.getD k 0 = 0 := by
          have hz := hrz1 hrzEq1
          rwa [hloEq, hhiEq] at hz
        apply wp_call_of_spec
        dsimp only [vals, Arg.val]
        apply hStepF
        have hswBound : lay.stepOff + 4 * ch.step_words.toNat ≤ cert.length := by omega
        refine ⟨certPtr, cert, lay.stepOff, R,
          rfl, hfit, hnsLtNone, hswBound, hhm.elim, fun rs hrs01 hrs1 => ?_⟩
        c0_hfast_nogrp_nobound
        exact hhQ.elim rs hrs01 fun h1 =>
          ⟨hfit, rawCertFramed_of_hdr hchEq hlayEq hge64N hhv hscr8 hnsLt htotLen
            hpad1 hpad2 hauxZeros (hrs1 h1)⟩
    · c0_hfast_nogrp_nobound
      step_cert_load ch hmHdr
      c0_hfast_nogrp_nobound
      · try c0_hstraight
        step_cert_load ch hmHdr
        try c0_hstraight
        have hodd : ch.step_words.toNat % 2 = 1 := bv32_odd_of_and1_ne0 (by assumption)
        apply wp_call_of_spec
        dsimp only [vals, Arg.val]
        apply hRd32
        have hptr :
            certPtr + BitVec.ofNat 64 lay.stepOff =
              certPtr + BitVec.ofNat 64 (4 * (lay.stepOff / 4)) := by
          congr 1; congr 1; omega
        refine ⟨certPtr, cert, lay.stepOff / 4, R, hptr, hfit, ?_, hhm.elim, ?_⟩
        · rw [bv32_setWidth64_toNat]
          have hpadEq := align8_odd_u32_pad hsm8 hodd
          omega
        · rw [bv32_setWidth64_toNat]
          c0_hfast_nogrp_nobound
          · exact herr0
          · apply _hJ2
            have hw0 :
                BitVec.ofNat 32 (u32AtBytes cert (lay.stepOff / 4 + ch.step_words.toNat)) =
                0#32 := by assumption
            have h1 := congrArg BitVec.toNat hw0
            have hlt32 := u32AtBytes_lt cert (lay.stepOff / 4 + ch.step_words.toNat)
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32] at h1
            intro _; exact h1
      · apply _hJ2
        intro hodd
        exact absurd (show ch.step_words &&& 1#32 = 0#32 by assumption)
          (bv32_and1_ne0_of_odd hodd)
  · c0_hfast_nogrp_nobound
    step_cert_load ch hmHdr
    c0_hfast_nogrp_nobound
    · try c0_hstraight
      step_cert_load ch hmHdr
      try c0_hstraight
      have hodd : ch.n_pool_x.toNat % 2 = 1 := bv32_odd_of_and1_ne0 (by assumption)
      apply wp_call_of_spec
      dsimp only [vals, Arg.val]
      apply hRd32
      have hptr :
          certPtr + BitVec.ofNat 64 lay.poolXOff =
            certPtr + BitVec.ofNat 64 (4 * (lay.poolXOff / 4)) := by
        congr 1; congr 1; omega
      refine ⟨certPtr, cert, lay.poolXOff / 4, R, hptr, hfit, ?_, hhm.elim, ?_⟩
      · rw [bv32_setWidth64_toNat]
        have hpadEq := align8_odd_u32_pad hpm8 hodd
        omega
      · rw [bv32_setWidth64_toNat]
        c0_hfast_nogrp_nobound
        · exact herr0
        · apply _hJ1
          have hw0 :
              BitVec.ofNat 32 (u32AtBytes cert (lay.poolXOff / 4 + ch.n_pool_x.toNat)) =
              0#32 := by assumption
          have h1 := congrArg BitVec.toNat hw0
          have hlt32 := u32AtBytes_lt cert (lay.poolXOff / 4 + ch.n_pool_x.toNat)
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt32] at h1
          intro _; exact h1
    · apply _hJ1
      intro hodd
      exact absurd (show ch.n_pool_x &&& 1#32 = 0#32 by assumption)
        (bv32_and1_ne0_of_odd hodd)

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
