/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Header
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.HeaderLemmas
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Src.ValidateExt
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Core
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Inv
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
public import LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.SpecMeta
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Base
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.Framing
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.SortSym
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.NodeLit
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.WorkCarve
public import LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate.ExtMeta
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
# Mode-Parameterized Base Framing, Sort, & Symbol Table WP Proofs (`Validate.ExtBase`)

Proves `<= std3` (`set_option framecalc.check true`, `0` sorry, `0` `maxHeartbeats` bumps)
FrameCalc WP soundness for the first 7 functions of `Cpc.CheckCore.Src.ValidateExt`:
- `cpc_gcd64`
- `cpc_prob_dt_off`
- `cpc_prob_hdr_ok_mode`
- `cpc_check_one_sort_mode`
- `cpc_check_sort_table_mode`
- `cpc_check_sym_kind_mode`
- `cpc_check_sym_table_mode`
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
open LeanQbe.T.Examples.Cpc.CheckCore.Src.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Spec
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.Validate
open LeanQbe.T.Examples.Cpc.CheckCore.Spec.ValidateExt
open LeanQbe.T.Examples.Cpc.CheckCore.Proofs
open scoped LeanQbe.T.FC

/-! ## 1. Shared BitVec / Join Helpers & `cpc_gcd64` / `cpc_prob_dt_off` -/

private theorem wp_join0_prop {Γ : Env} {rs : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [[]] → Blocks Val Cont rs [[]]}
    {entry : Tup Cont [[]] → Expr Val Cont rs}
    (P : Prop)
    (hbody : ∀ (J : Cont []), P → wp Γ Q X (Blocks.get (bodies (J, ())) .here ()) m)
    (hentry : ∀ (J : Cont []), (P → J () m) → wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[]]) bodies entry) m :=
  wp_join_state (fun _ : Unit => ()) (fun _ m' => m' = m ∧ P)
    (fun J _ _ ⟨hmEq, hp⟩ => hmEq ▸ hbody J hp)
    (fun J hJ => hentry J fun hp => hJ () m ⟨rfl, hp⟩)

private theorem bv32_odd_of_and1 {v : BitVec 32} (h : (v &&& 1#32) ≠ 0#32) : v.toNat % 2 = 1 := by
  have h1 : (v &&& 1#32).toNat = v.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hne : (v &&& 1#32).toNat ≠ 0 := fun hz => h (BitVec.eq_of_toNat_eq hz)
  omega

private theorem bv32_even_of_and1 {v : BitVec 32} (h : (v &&& 1#32) = 0#32) : v.toNat % 2 = 0 := by
  have h1 : (v &&& 1#32).toNat = v.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hz := congrArg BitVec.toNat h
  rw [h1] at hz; exact hz

private theorem bv32_idx_shl4_eq (idx : BitVec 32) :
    BitVec.setWidth 64 idx <<< (4 : Nat) = BitVec.ofNat 64 (16 * idx.toNat) := by
  rw [← show BitVec.setWidth 64 idx <<< 4#64 = BitVec.setWidth 64 idx <<< (4 : Nat) from
    BitVec.shiftLeft_eq']
  exact bv32_sw64_shl4_eq idx

public theorem cpc_gcd64_wp (Γ : Env) :
    ∀ xs m Q X, cpcGcd64Spec xs m Q X → Func.wp Γ cpc_gcd64_body xs m Q X := by
  rintro ⟨a0, b0, ⟨⟩⟩ m Q X hQ
  unfold cpcGcd64Spec at hQ
  unfold Func.wp cpc_gcd64_body
  refine wp_loop_inv (ts := [i64, i64])
    (fun (a, b, ()) mL => mL = m ∧ Nat.gcd a.toNat b.toNat = Nat.gcd a0.toNat b0.toNat)
    (fun (_, b, ()) _ => b.toNat)
    (fun J hJ => by c0_hfast_nogrp_nobound; exact hJ (a0, b0, ()) m ⟨rfl, rfl⟩)
    (fun J (a, b, ()) mL ⟨hmEq, hgcd⟩ ih => ?_)
  subst hmEq
  c0_hstraight
  refine wp_jnz_split' (fun hneB => ?_) (fun heqB => ?_)
  · have hne : b ≠ 0#64 := of_decide_eq_true (by dsimp [Arg.val] at hneB; exact hneB)
    have hbPos : 0 < b.toNat := Nat.pos_of_ne_zero fun hz => hne (BitVec.eq_of_toNat_eq hz)
    have hremLt : (a % b).toNat < b.toNat := by rw [BitVec.toNat_umod]; exact Nat.mod_lt _ hbPos
    have hgcdNext : Nat.gcd b.toNat (a % b).toNat = Nat.gcd a0.toNat b0.toNat := by
      rw [BitVec.toNat_umod, Nat.gcd_comm b.toNat, ← Nat.gcd_rec, Nat.gcd_comm, hgcd]
    c0_hfast_nogrp_nobound
    exact ih (b, a % b, ()) mL hremLt ⟨rfl, hgcdNext⟩
  · have heq : b = 0#64 := bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at heqB; exact heqB)
    have hres : a = BitVec.ofNat 64 (Nat.gcd a0.toNat b0.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
        have hlt := a.isLt; rw [← hgcd, heq, show (0#64 : BitVec 64).toNat = 0 from rfl,
          Nat.gcd_zero_right]; exact hlt)]
      rw [← hgcd, heq, show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.gcd_zero_right]
    c0_hfast_nogrp_nobound
    simpa [hres] using hQ

private theorem wp_load_hdr64_u32_0 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost}
    {base : BitVec 64} {bs : List UInt8} {R : Mem 64 → Prop} {m : Mem 64}
    {a : Arg Val i64} {k : Val i32 → Expr Val Cont rs} {v : BitVec 32}
    (hm : (bytes base bs ⋆ R) m) (ha : a.val = base) (hlen : bs.length = 64)
    (hslice : bs.take 4 = Int.toBytes 4 v.toInt)
    (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i32 a k) m := by
  refine wp_load_bytes_zero rfl (by decide) hm ha (by rw [hlen]; decide) (by rw [hlen]; decide)
    (by change bs.take 4 = Int.toBytes 4 v.toInt; exact hslice) hk

private theorem ld_ph_0 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} (ph : CpcProbHdr) {R : Mem 64 → Prop} {a : Arg Val i64}
    {k : Val i32 → Expr Val Cont rs} (hm : (bytes base ph.toBytes ⋆ R) m)
    (hk : wp Γ Q X (k ph.magic) m) (ha : a.val = base := by rfl) : wp Γ Q X (.load i32 a k) m :=
  wp_load_hdr64_u32_0 hm ha ph.toBytes_length ph.slice_magic hk

private theorem ld_ph_off {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {ph : CpcProbHdr} {R : Mem 64 → Prop} {a : Arg Val i64} (off : Nat)
    {v : BitVec 32} {k : Val i32 → Expr Val Cont rs} (hm : (bytes base ph.toBytes ⋆ R) m)
    (hs : (ph.toBytes.drop off).take 4 = Int.toBytes 4 v.toInt) (hk : wp Γ Q X (k v) m)
    (ha : a.val = base + BitVec.ofNat 64 off := by rfl) (hb : off + 4 ≤ 64 := by decide) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_hdr64_u32 off hm ha ph.toBytes_length hb hs hk

private theorem ld_ch_off {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {ch : CpcCertHdr} {R : Mem 64 → Prop} {a : Arg Val i64} (off : Nat)
    {v : BitVec 32} {k : Val i32 → Expr Val Cont rs} (hm : (bytes base ch.toBytes ⋆ R) m)
    (hs : (ch.toBytes.drop off).take 4 = Int.toBytes 4 v.toInt) (hk : wp Γ Q X (k v) m)
    (ha : a.val = base + BitVec.ofNat 64 off := by rfl) (hb : off + 4 ≤ 64 := by decide) :
    wp Γ Q X (.load i32 a k) m :=
  wp_load_hdr64_u32 off hm ha ch.toBytes_length hb hs hk

private theorem probHdr_all_offs_mode (ph : CpcProbHdr) :
    let w := ph.toWire
    let lay := w.layout
    let poolE : BitVec 64 :=
      64#64 + ((BitVec.setWidth 64 ph.n_sorts + BitVec.setWidth 64 ph.n_syms +
        BitVec.setWidth 64 ph.n_nodes) <<< (4 : Nat))
    let litE : BitVec 64 :=
      ((poolE + (BitVec.setWidth 64 ph.n_pool <<< (2 : Nat))) + 7#64) &&& ~~~7#64
    let assertE : BitVec 64 := litE + (BitVec.setWidth 64 ph.n_lit <<< (3 : Nat))
    let lemmaE : BitVec 64 :=
      ((assertE + (BitVec.setWidth 64 ph.n_asserts <<< (2 : Nat))) + 7#64) &&& ~~~7#64
    let dtE : BitVec 64 :=
      ((lemmaE + (BitVec.setWidth 64 ph.n_lemmas <<< (2 : Nat))) + 7#64) &&& ~~~7#64
    let totalE : BitVec 64 :=
      ((dtE + (BitVec.setWidth 64 ph.n_dt <<< (2 : Nat))) + 7#64) &&& ~~~7#64
    poolE = BitVec.ofNat 64 lay.poolOff ∧
    litE = BitVec.ofNat 64 lay.litOff ∧
    assertE = BitVec.ofNat 64 lay.assertOff ∧
    lemmaE = BitVec.ofNat 64 lay.lemmaOff ∧
    dtE = BitVec.ofNat 64 lay.dtOff ∧
    totalE = BitVec.ofNat 64 lay.totalBytes ∧
    lay.totalBytes < 2 ^ 40 := by
  dsimp only [ProbHeader.layout, probHeaderBytes, recordBytes]
  have hs : Wire.align8 (64 + ph.n_sorts.toNat * 16) = 64 + 16 * ph.n_sorts.toNat := by
    simp only [Wire.align8]; omega
  have hy : Wire.align8 (64 + 16 * ph.n_sorts.toNat + ph.n_syms.toNat * 16) =
      64 + 16 * (ph.n_sorts.toNat + ph.n_syms.toNat) := by
    simp only [Wire.align8]; omega
  have hn : Wire.align8 (64 + 16 * (ph.n_sorts.toNat + ph.n_syms.toNat) + ph.n_nodes.toNat * 16) =
      64 + 16 * (ph.n_sorts.toNat + ph.n_syms.toNat + ph.n_nodes.toNat) := by
    simp only [Wire.align8]; omega
  have hl : Wire.align8 (Wire.align8
      (64 + 16 * (ph.n_sorts.toNat + ph.n_syms.toNat + ph.n_nodes.toNat) +
      ph.n_pool.toNat * 4) + ph.n_lit.toNat * 8) =
      Wire.align8 (64 + 16 * (ph.n_sorts.toNat + ph.n_syms.toNat + ph.n_nodes.toNat) +
        ph.n_pool.toNat * 4) + 8 * ph.n_lit.toNat := by
    simp only [Wire.align8]; omega
  have h1 : ph.toWire.nSorts.toNat = ph.n_sorts.toNat := rfl
  have h2 : ph.toWire.nSyms.toNat = ph.n_syms.toNat := rfl
  have h3 : ph.toWire.nNodes.toNat = ph.n_nodes.toNat := rfl
  have h4 : ph.toWire.nPool.toNat = ph.n_pool.toNat := rfl
  have h5 : ph.toWire.nLit.toNat = ph.n_lit.toNat := rfl
  have h6 : ph.toWire.nAsserts.toNat = ph.n_asserts.toNat := rfl
  have h7 : ph.toWire.nLemmas.toNat = ph.n_lemmas.toNat := rfl
  have h8 : ph.toWire.nDt.toNat = ph.n_dt.toNat := rfl
  rw [h1, h2, h3, h4, h5, h6, h7, h8, hs, hy, hn, hl]
  have hnsLt := ph.n_sorts.isLt; have hnyLt := ph.n_syms.isLt; have hnnLt := ph.n_nodes.isLt
  have hnpLt := ph.n_pool.isLt; have hnlLt := ph.n_lit.isLt; have hnaLt := ph.n_asserts.isLt
  have hnleLt := ph.n_lemmas.isLt; have hndtLt := ph.n_dt.isLt
  let pOff := 64 + 16 * (ph.n_sorts.toNat + ph.n_syms.toNat + ph.n_nodes.toNat)
  have hpE : (64#64 + ((BitVec.setWidth 64 ph.n_sorts + BitVec.setWidth 64 ph.n_syms +
      BitVec.setWidth 64 ph.n_nodes) <<< (4 : Nat))) = BitVec.ofNat 64 pOff := by
    change (64 : Val i64) + ((BitVec.setWidth 64 ph.n_sorts + BitVec.setWidth 64 ph.n_syms +
      BitVec.setWidth 64 ph.n_nodes) <<< (4 : Val i64)) = _
    exact bv64_hdr_off3_eq ph.n_sorts ph.n_syms ph.n_nodes
  have hpBnd : pOff < 2 ^ 38 := by dsimp [pOff]; omega
  let lOff := Wire.align8 (pOff + ph.n_pool.toNat * 4)
  have hlE : ((BitVec.ofNat 64 pOff + (BitVec.setWidth 64 ph.n_pool <<< (2 : Nat))) + 7#64) &&&
      ~~~7#64 = BitVec.ofNat 64 lOff := by
    have h := bv64_align8_add_shl2 (off := pOff) (n := ph.n_pool) (by omega)
    simpa [lOff, Nat.mul_comm _ 4, BitVec.shiftLeft_eq'] using h
  have hlBnd : lOff < 2 ^ 38 + 2 ^ 35 := by dsimp [lOff, Wire.align8]; omega
  let aOff := lOff + 8 * ph.n_lit.toNat
  have haE : BitVec.ofNat 64 lOff + (BitVec.setWidth 64 ph.n_lit <<< (3 : Nat)) =
      BitVec.ofNat 64 aOff := by
    rw [show BitVec.setWidth 64 ph.n_lit <<< (3 : Nat) = BitVec.setWidth 64 ph.n_lit <<< 3#64 from
      (BitVec.shiftLeft_eq' (x := BitVec.setWidth 64 ph.n_lit) (y := 3#64)).symm, bv32_sw64_shl3_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv64_ofNat_toNat_of_lt (by omega), bv64_ofNat_toNat_of_lt (by omega),
      bv64_ofNat_toNat_of_lt (by dsimp [aOff]; omega), Nat.mod_eq_of_lt (by dsimp [aOff]; omega)]
  have haBnd : aOff < 2 ^ 39 := by dsimp [aOff]; omega
  let lmOff := Wire.align8 (aOff + ph.n_asserts.toNat * 4)
  have hlmE : ((BitVec.ofNat 64 aOff + (BitVec.setWidth 64 ph.n_asserts <<< (2 : Nat))) + 7#64) &&&
      ~~~7#64 = BitVec.ofNat 64 lmOff := by
    have h := bv64_align8_add_shl2 (off := aOff) (n := ph.n_asserts) (by omega)
    simpa [lmOff, Nat.mul_comm _ 4, BitVec.shiftLeft_eq'] using h
  have hlmBnd : lmOff < 2 ^ 39 + 2 ^ 35 := by dsimp [lmOff, Wire.align8]; omega
  let dOff := Wire.align8 (lmOff + ph.n_lemmas.toNat * 4)
  have hdE : ((BitVec.ofNat 64 lmOff + (BitVec.setWidth 64 ph.n_lemmas <<< (2 : Nat))) + 7#64) &&&
      ~~~7#64 = BitVec.ofNat 64 dOff := by
    have h := bv64_align8_add_shl2 (off := lmOff) (n := ph.n_lemmas) (by omega)
    simpa [dOff, Nat.mul_comm _ 4, BitVec.shiftLeft_eq'] using h
  have hdBnd : dOff < 2 ^ 39 + 2 ^ 36 := by dsimp [dOff, Wire.align8]; omega
  let tOff := Wire.align8 (dOff + ph.n_dt.toNat * 4)
  have htE : ((BitVec.ofNat 64 dOff + (BitVec.setWidth 64 ph.n_dt <<< (2 : Nat))) + 7#64) &&&
      ~~~7#64 = BitVec.ofNat 64 tOff := by
    have h := bv64_align8_add_shl2 (off := dOff) (n := ph.n_dt) (by omega)
    simpa [tOff, Nat.mul_comm _ 4, BitVec.shiftLeft_eq'] using h
  have htBnd : tOff < 2 ^ 40 := by dsimp [tOff, Wire.align8]; omega
  refine ⟨hpE, ?_, ?_, ?_, ?_, ?_, htBnd⟩
  · rw [hpE]; exact hlE
  · rw [hpE, hlE]; exact haE
  · rw [hpE, hlE, haE]; exact hlmE
  · rw [hpE, hlE, haE, hlmE]; exact hdE
  · rw [hpE, hlE, haE, hlmE, hdE]; exact htE

public theorem cpc_prob_dt_off_wp (Γ : Env) :
    ∀ xs m Q X, cpcProbDtOffSpec xs m Q X → Func.wp Γ cpc_prob_dt_off_body xs m Q X := by
  rintro ⟨in0Ptr, ⟨⟩⟩ m Q X ⟨mode, in0, R, hpfm, hfit, hm, hQ⟩
  have hmPh := bytes_focus_probHdr hpfm.1.1 (by omega) hm
  let ph := probHdrAt in0
  have hoffs := probHdr_all_offs_mode ph
  unfold Func.wp cpc_prob_dt_off_body
  iterate 7 (
    (try c0_hstraight)
    (first
      | refine ld_ph_0 ph hmPh ?_ | refine ld_ph_off 4 hmPh ph.slice_version ?_
      | refine ld_ph_off 8 hmPh ph.slice_n_sorts ?_ | refine ld_ph_off 12 hmPh ph.slice_n_syms ?_
      | refine ld_ph_off 16 hmPh ph.slice_n_nodes ?_ | refine ld_ph_off 20 hmPh ph.slice_n_pool ?_
      | refine ld_ph_off 24 hmPh ph.slice_n_lit ?_
      | refine ld_ph_off 28 hmPh ph.slice_n_asserts ?_
      | refine ld_ph_off 32 hmPh ph.slice_n_lemmas ?_ | refine ld_ph_off 36 hmPh ph.slice_n_dt ?_
      | refine ld_ph_off 40 hmPh ph.slice_prob_bytes ?_
      | refine ld_ph_off 44 hmPh ph.slice_rom_bytes ?_
      | refine ld_ph_off 48 hmPh ph.slice_reserved0 ?_
      | refine ld_ph_off 52 hmPh ph.slice_reserved1 ?_
      | refine ld_ph_off 56 hmPh ph.slice_reserved2 ?_
      | refine ld_ph_off 60 hmPh ph.slice_reserved3 ?_))
  c0_hfast_nogrp_nobound
  dsimp only [Val, i64, i32]
  simp only [show (OfNat.ofNat 7 : BitVec 64) = 7#64 from rfl,
    show (OfNat.ofNat 64 : BitVec 64) = 64#64 from rfl]
  rw [hoffs.2.2.2.2.1]
  exact hQ

/-! ## 2. `cpc_prob_hdr_ok_mode` -/

private theorem probHdr_section_bounds_mode (ph : CpcProbHdr) :
    let lay := ph.toWire.layout
    lay.poolOff % 8 = 0 ∧
    Wire.align8 (lay.poolOff + 4 * ph.n_pool.toNat) ≤ lay.totalBytes ∧
    lay.assertOff % 8 = 0 ∧
    Wire.align8 (lay.assertOff + 4 * ph.n_asserts.toNat) ≤ lay.totalBytes ∧
    lay.lemmaOff % 8 = 0 ∧
    Wire.align8 (lay.lemmaOff + 4 * ph.n_lemmas.toNat) ≤ lay.totalBytes ∧
    lay.dtOff % 8 = 0 ∧
    Wire.align8 (lay.dtOff + 4 * ph.n_dt.toNat) = lay.totalBytes := by
  dsimp only [ProbHeader.layout, probHeaderBytes, recordBytes]
  have h1 : ph.toWire.nPool.toNat = ph.n_pool.toNat := rfl
  have h2 : ph.toWire.nAsserts.toNat = ph.n_asserts.toNat := rfl
  have h3 : ph.toWire.nLemmas.toNat = ph.n_lemmas.toNat := rfl
  have h4 : ph.toWire.nDt.toNat = ph.n_dt.toNat := rfl
  rw [h1, h2, h3, h4]
  simp only [Nat.mul_comm _ 4]
  have hp8 : Wire.align8 (Wire.align8 (Wire.align8 (64 + ph.toWire.nSorts.toNat * 16) +
      ph.toWire.nSyms.toNat * 16) + ph.toWire.nNodes.toNat * 16) % 8 = 0 := Wire.align8_mod _
  have ha8 : Wire.align8 (Wire.align8 (Wire.align8 (Wire.align8 (Wire.align8
      (64 + ph.toWire.nSorts.toNat * 16) + ph.toWire.nSyms.toNat * 16) +
      ph.toWire.nNodes.toNat * 16) + 4 * ph.n_pool.toNat) + ph.toWire.nLit.toNat * 8) % 8 = 0 :=
    Wire.align8_mod _
  have hlm8 : Wire.align8 (Wire.align8 (Wire.align8 (Wire.align8 (Wire.align8 (Wire.align8
      (64 + ph.toWire.nSorts.toNat * 16) + ph.toWire.nSyms.toNat * 16) +
      ph.toWire.nNodes.toNat * 16) + 4 * ph.n_pool.toNat) + ph.toWire.nLit.toNat * 8) +
      4 * ph.n_asserts.toNat) % 8 = 0 := Wire.align8_mod _
  have hdt8 : Wire.align8 (Wire.align8 (Wire.align8 (Wire.align8 (Wire.align8 (Wire.align8
      (Wire.align8 (64 + ph.toWire.nSorts.toNat * 16) + ph.toWire.nSyms.toNat * 16) +
      ph.toWire.nNodes.toNat * 16) + 4 * ph.n_pool.toNat) + ph.toWire.nLit.toNat * 8) +
      4 * ph.n_asserts.toNat) + 4 * ph.n_lemmas.toNat) % 8 = 0 := Wire.align8_mod _
  have hstep (a b : Nat) : a ≤ Wire.align8 (a + b) :=
    Nat.le_trans (Nat.le_add_right a b) (Wire.align8_ge _)
  refine ⟨hp8, ?_, ha8, ?_, hlm8, ?_, hdt8, trivial⟩
  · exact Nat.le_trans (hstep _ _) (Nat.le_trans (hstep _ _) (Nat.le_trans (hstep _ _) (hstep _ _)))
  · exact Nat.le_trans (hstep _ _) (hstep _ _)
  · exact hstep _ _

private theorem pad_u32_in_bounds {secOff cnt total len : Nat}
    (hm8 : secOff % 8 = 0) (hle : Wire.align8 (secOff + 4 * cnt) ≤ total)
    (htot : total ≤ len) (hodd : cnt % 2 = 1) :
    4 * (secOff / 4 + cnt) + 4 ≤ len := by
  unfold Wire.align8 at hle; omega

private theorem secOff_div4_mul4 {secOff : Nat} (hm8 : secOff % 8 = 0) :
    4 * (secOff / 4) = secOff := by
  omega

public theorem cpc_prob_hdr_ok_mode_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) :
    ∀ xs m Q X, cpcProbHdrOkModeSpec xs m Q X →
      Func.wp Γ cpc_prob_hdr_ok_mode_body xs m Q X := by
  rintro ⟨in0Ptr, in0Len, mode, ⟨⟩⟩ m Q X ⟨in0, R, hin0Len, hm, hQ⟩
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  unfold Func.wp cpc_prob_hdr_ok_mode_body
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hge64B => ?_)
  c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hfitB => ?_)
  have hge64 : 64 ≤ in0.length := by
    have hlt : ¬ (in0Len.toNat < 64) := by
      dsimp [Arg.val] at hge64B; simpa [BitVec.ult] using hge64B
    omega
  have hfit : in0Ptr.toNat + in0.length < 2 ^ 64 := by
    rw [← hin0Len]
    exact ult_sub_max_false_toNat (by dsimp [Arg.val] at hfitB; exact hfitB)
  clear hge64B hfitB
  have hmPh0 := bytes_focus_probHdr hge64 (by omega) hm
  generalize hphEq : probHdrAt in0 = ph at hmPh0
  have hmPh := hmPh0; clear hmPh0
  have hhm : CtxBox ((bytes in0Ptr in0 ⋆ R) m) := hm
  have hhQ : CtxBox (∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
    (r = 1#64 → in0Ptr.toNat + in0.length < 2 ^ 64 ∧ RawProbFramedMode mode in0) →
    Q (r, ()) m) := hQ
  clear hm hQ
  (try c0_hstraight); refine ld_ph_0 ph hmPh ?_; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hmagicB => ?_)
  have hmagic : ph.magic = 0x31435043#32 :=
    bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hmagicB; exact hmagicB)
  (try c0_hstraight); refine ld_ph_off 4 hmPh ph.slice_version ?_; c0_hstraight
  refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hverB => ?_)
  have hver : ph.version = 1#32 :=
    bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hverB; exact hverB)
  clear hmagicB hverB
  -- Join 1: `if ((mode_flags & 8) != 0 && ph->rom_bytes != 0) return 0;`
  c0_hstraight
  refine wp_join0_same (modeRequireNoRom mode = true → ph.toWire.romBytes = 0)
    (fun _ hnoRom => ?_) (fun _ hJ1 => ?_)
  · -- Join 2: `if ((mode_flags & 2) == 0 && ph->n_dt != 0) return 0;`
    c0_hstraight
    refine wp_join0_same (modeAllowDtQuant mode = false → ph.toWire.nDt = 0)
      (fun _ hnoDt => ?_) (fun _ hJ2 => ?_)
    · -- reserved0..3 & n_sorts/n_syms/n_nodes < CPC_NONE_ID
      (try c0_hstraight); refine ld_ph_off 48 hmPh ph.slice_reserved0 ?_; c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hr0B => ?_)
      have hr0 : ph.reserved0 = 0#32 :=
        bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hr0B; exact hr0B)
      (try c0_hstraight); refine ld_ph_off 52 hmPh ph.slice_reserved1 ?_; c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hr1B => ?_)
      have hr1 : ph.reserved1 = 0#32 :=
        bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hr1B; exact hr1B)
      (try c0_hstraight); refine ld_ph_off 56 hmPh ph.slice_reserved2 ?_; c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hr2B => ?_)
      have hr2 : ph.reserved2 = 0#32 :=
        bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hr2B; exact hr2B)
      (try c0_hstraight); refine ld_ph_off 60 hmPh ph.slice_reserved3 ?_; c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hr3B => ?_)
      have hr3 : ph.reserved3 = 0#32 :=
        bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hr3B; exact hr3B)
      (try c0_hstraight); refine ld_ph_off 8 hmPh ph.slice_n_sorts ?_; c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hnsB => ?_)
      have hnsLt : ph.n_sorts.toNat < noneId.toNat := by
        dsimp [Arg.val] at hnsB; simpa [BitVec.ule, noneId] using hnsB
      (try c0_hstraight); refine ld_ph_off 12 hmPh ph.slice_n_syms ?_; c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hnyB => ?_)
      have hnyLt : ph.n_syms.toNat < noneId.toNat := by
        dsimp [Arg.val] at hnyB; simpa [BitVec.ule, noneId] using hnyB
      (try c0_hstraight); refine ld_ph_off 16 hmPh ph.slice_n_nodes ?_; c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hnnB => ?_)
      have hnnLt : ph.n_nodes.toNat < noneId.toNat := by
        dsimp [Arg.val] at hnnB; simpa [BitVec.ule, noneId] using hnnB
      clear hr0B hr1B hr2B hr3B hnsB hnyB hnnB
      -- Load 8 count fields + prob_bytes
      iterate 9 (
        (try c0_hstraight)
        (first
          | refine ld_ph_0 ph hmPh ?_ | refine ld_ph_off 4 hmPh ph.slice_version ?_
          | refine ld_ph_off 8 hmPh ph.slice_n_sorts ?_
          | refine ld_ph_off 12 hmPh ph.slice_n_syms ?_
          | refine ld_ph_off 16 hmPh ph.slice_n_nodes ?_
          | refine ld_ph_off 20 hmPh ph.slice_n_pool ?_
          | refine ld_ph_off 24 hmPh ph.slice_n_lit ?_
          | refine ld_ph_off 28 hmPh ph.slice_n_asserts ?_
          | refine ld_ph_off 32 hmPh ph.slice_n_lemmas ?_
          | refine ld_ph_off 36 hmPh ph.slice_n_dt ?_
          | refine ld_ph_off 40 hmPh ph.slice_prob_bytes ?_
          | refine ld_ph_off 44 hmPh ph.slice_rom_bytes ?_
          | refine ld_ph_off 48 hmPh ph.slice_reserved0 ?_
          | refine ld_ph_off 52 hmPh ph.slice_reserved1 ?_
          | refine ld_ph_off 56 hmPh ph.slice_reserved2 ?_
          | refine ld_ph_off 60 hmPh ph.slice_reserved3 ?_))
      c0_hstraight
      have hoffs := probHdr_all_offs_mode ph
      have hsecB := probHdr_section_bounds_mode ph
      dsimp only at hoffs hsecB
      generalize hlayEq : ph.toWire.layout = lay at hoffs hsecB
      rcases hoffs with ⟨hpoolE, hlitE, hassertE, hlemmaE, hdtE, htotE, htotLt⟩
      rcases hsecB with ⟨hpm8, hpLe, ham8, haLe, hlm8, hlmLe, hdm8, hdEq⟩
      dsimp only [Val, i64, i32]
      simp only [show (OfNat.ofNat 7 : BitVec 64) = 7#64 from rfl,
        show (OfNat.ofNat 64 : BitVec 64) = 64#64 from rfl]
      simp only [htotE]
      simp only [hdtE]
      simp only [hlemmaE]
      simp only [hassertE]
      simp only [hpoolE]
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hpbB => ?_)
      have hpbEq : BitVec.ofNat 64 lay.totalBytes = BitVec.setWidth 64 ph.prob_bytes :=
        bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hpbB; exact hpbB)
      (try c0_hstraight); refine ld_ph_off 44 hmPh ph.slice_rom_bytes ?_; c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun htotB => ?_)
      have htotEq : BitVec.ofNat 64 lay.totalBytes +
          BitVec.setWidth 64 ph.rom_bytes = in0Len :=
        bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at htotB; exact htotB)
      clear hpbB htotB hpoolE hlitE hassertE hlemmaE hdtE htotE
      have hpbNat : ph.toWire.probBytes.toNat = lay.totalBytes := by
        have h1 := congrArg BitVec.toNat hpbEq
        rw [bv64_ofNat_toNat_of_lt (by omega), bv32_setWidth64_toNat] at h1
        exact h1.symm
      have htotIn0 : lay.totalBytes + ph.toWire.romBytes.toNat = in0.length := by
        have h1 := congrArg BitVec.toNat htotEq
        have hrLt := ph.rom_bytes.isLt
        rw [hin0Len, bv64_add_toNat (by
          rw [bv64_ofNat_toNat_of_lt (by omega), bv32_setWidth64_toNat]; omega),
          bv64_ofNat_toNat_of_lt (by omega), bv32_setWidth64_toNat] at h1
        exact h1
      have hhv : ph.toWire.headerValid = true := by
        unfold ProbHeader.headerValid CpcProbHdr.toWire probMagic formatVersion
        simp only [Bool.and_eq_true, beq_iff_eq]
        exact ⟨⟨⟨⟨⟨congrArg UInt32.ofBitVec hmagic, congrArg UInt32.ofBitVec hver⟩,
          congrArg UInt32.ofBitVec hr0⟩, congrArg UInt32.ofBitVec hr1⟩,
          congrArg UInt32.ofBitVec hr2⟩, congrArg UInt32.ofBitVec hr3⟩
      have htotLeIn0 : lay.totalBytes ≤ in0.length := by omega
      have hdLe : Wire.align8 (lay.dtOff + 4 * ph.n_dt.toNat) ≤ lay.totalBytes := Nat.le_of_eq hdEq
      -- 4 flat odd-padding joins via `wp_join0_same`
      refine wp_join0_same
        (ph.n_pool.toNat % 2 = 1 → u32AtBytes in0 (lay.poolOff / 4 + ph.n_pool.toNat) = 0)
        (fun _ hpadP => ?_) (fun _ hJp => ?_)
      · refine wp_join0_same
          (ph.n_asserts.toNat % 2 = 1 → u32AtBytes in0 (lay.assertOff / 4 + ph.n_asserts.toNat) = 0)
          (fun _ hpadA => ?_) (fun _ hJa => ?_)
        · refine wp_join0_same
            (ph.n_lemmas.toNat % 2 = 1 → u32AtBytes in0 (lay.lemmaOff / 4 + ph.n_lemmas.toNat) = 0)
            (fun _ hpadL => ?_) (fun _ hJl => ?_)
          · refine wp_join0_same
              (ph.n_dt.toNat % 2 = 1 → u32AtBytes in0 (lay.dtOff / 4 + ph.n_dt.toNat) = 0)
              (fun _ hpadD => ?_) (fun _ hJd => ?_)
            · c0_hfast_nogrp_nobound
              exact hhQ.elim 1#64 (Or.inr rfl) (fun _ => by
                refine ⟨hfit, ?_, ?_, ?_⟩
                · unfold RawProbFramed; dsimp only; rw [hphEq, hlayEq]
                  exact ⟨hge64, hhv, hpadD, hnsLt, hnyLt, hnnLt, hpbNat, htotIn0,
                    hpadP, hpadA, hpadL⟩
                · rw [hphEq]; exact hnoRom
                · rw [hphEq]; exact hnoDt)
            · (try c0_hstraight); refine ld_ph_off 36 hmPh ph.slice_n_dt ?_; c0_hstraight
              refine wp_jnz_split' (fun hoddB => ?_) (fun hevenB => ?_)
              · have hodd := bv32_odd_of_and1
                  (of_decide_eq_true (by dsimp [Arg.val] at hoddB; exact hoddB))
                (try c0_hstraight); refine ld_ph_off 36 hmPh ph.slice_n_dt ?_; c0_hstraight
                apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
                refine ⟨in0Ptr, in0, _ / 4, R, by rw [secOff_div4_mul4 hdm8], hfit,
                  pad_u32_in_bounds hdm8 hdLe htotLeIn0 hodd, hhm.elim, ?_⟩
                c0_hstraight
                refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0)
                  (fun hzB => ?_)
                c0_hfast_nogrp_nobound; exact hJd fun _ => by
                  have heq : BitVec.ofNat 32 (u32AtBytes in0 (_ / 4 + _)) = 0#32 :=
                    bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hzB; exact hzB)
                  have hnat := congrArg BitVec.toNat heq
                  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)] at hnat
                  exact hnat
              · have heven := bv32_even_of_and1
                  (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hevenB; exact hevenB))
                c0_hfast_nogrp_nobound; exact hJd fun hodd => by omega
          · (try c0_hstraight); refine ld_ph_off 32 hmPh ph.slice_n_lemmas ?_; c0_hstraight
            refine wp_jnz_split' (fun hoddB => ?_) (fun hevenB => ?_)
            · have hodd := bv32_odd_of_and1
                (of_decide_eq_true (by dsimp [Arg.val] at hoddB; exact hoddB))
              (try c0_hstraight); refine ld_ph_off 32 hmPh ph.slice_n_lemmas ?_; c0_hstraight
              apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
              refine ⟨in0Ptr, in0, _ / 4, R, by rw [secOff_div4_mul4 hlm8], hfit,
                pad_u32_in_bounds hlm8 hlmLe htotLeIn0 hodd, hhm.elim, ?_⟩
              c0_hstraight
              refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0)
                (fun hzB => ?_)
              c0_hfast_nogrp_nobound; exact hJl fun _ => by
                have heq : BitVec.ofNat 32 (u32AtBytes in0 (_ / 4 + _)) = 0#32 :=
                  bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hzB; exact hzB)
                have hnat := congrArg BitVec.toNat heq
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)] at hnat
                exact hnat
            · have heven := bv32_even_of_and1
                (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hevenB; exact hevenB))
              c0_hfast_nogrp_nobound; exact hJl fun hodd => by omega
        · (try c0_hstraight); refine ld_ph_off 28 hmPh ph.slice_n_asserts ?_; c0_hstraight
          refine wp_jnz_split' (fun hoddB => ?_) (fun hevenB => ?_)
          · have hodd := bv32_odd_of_and1
              (of_decide_eq_true (by dsimp [Arg.val] at hoddB; exact hoddB))
            (try c0_hstraight); refine ld_ph_off 28 hmPh ph.slice_n_asserts ?_; c0_hstraight
            apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
            refine ⟨in0Ptr, in0, _ / 4, R, by rw [secOff_div4_mul4 ham8], hfit,
              pad_u32_in_bounds ham8 haLe htotLeIn0 hodd, hhm.elim, ?_⟩
            c0_hstraight
            refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0)
              (fun hzB => ?_)
            c0_hfast_nogrp_nobound; exact hJa fun _ => by
              have heq : BitVec.ofNat 32 (u32AtBytes in0 (_ / 4 + _)) = 0#32 :=
                bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hzB; exact hzB)
              have hnat := congrArg BitVec.toNat heq
              rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)] at hnat
              exact hnat
          · have heven := bv32_even_of_and1
              (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hevenB; exact hevenB))
            c0_hfast_nogrp_nobound; exact hJa fun hodd => by omega
      · (try c0_hstraight); refine ld_ph_off 20 hmPh ph.slice_n_pool ?_; c0_hstraight
        refine wp_jnz_split' (fun hoddB => ?_) (fun hevenB => ?_)
        · have hodd := bv32_odd_of_and1
            (of_decide_eq_true (by dsimp [Arg.val] at hoddB; exact hoddB))
          (try c0_hstraight); refine ld_ph_off 20 hmPh ph.slice_n_pool ?_; c0_hstraight
          apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
          refine ⟨in0Ptr, in0, _ / 4, R, by rw [secOff_div4_mul4 hpm8], hfit,
            pad_u32_in_bounds hpm8 hpLe htotLeIn0 hodd, hhm.elim, ?_⟩
          c0_hstraight
          refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0)
            (fun hzB => ?_)
          c0_hfast_nogrp_nobound; exact hJp fun _ => by
            have heq : BitVec.ofNat 32 (u32AtBytes in0 (_ / 4 + _)) = 0#32 :=
              bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hzB; exact hzB)
            have hnat := congrArg BitVec.toNat heq
            rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)] at hnat
            exact hnat
        · have heven := bv32_even_of_and1
            (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hevenB; exact hevenB))
          c0_hfast_nogrp_nobound; exact hJp fun hodd => by omega
    · -- Entry of Join 2 (`ALLOW_DT_QUANT`)
      refine wp_jnz_split' (fun hnoDtB => ?_) (fun hallowDtB => ?_)
      · (try c0_hstraight); refine ld_ph_off 36 hmPh ph.slice_n_dt ?_; c0_hstraight
        refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hdt0B => ?_)
        c0_hfast_nogrp_nobound
        exact hJ2 fun _ =>
          congrArg UInt32.ofBitVec (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hdt0B; exact
            hdt0B))
      · have hallow : modeAllowDtQuant mode = true := by
          unfold modeAllowDtQuant
          have hne : (mode &&& 2#64) ≠ 0#64 :=
            of_decide_eq_false (by dsimp [Arg.val] at hallowDtB; exact hallowDtB)
          exact bne_iff_ne.mpr hne
        c0_hfast_nogrp_nobound
        exact hJ2 fun hf => absurd hallow (by rw [hf]; decide)
  · -- Entry of Join 1 (`REQUIRE_NO_ROM`)
    refine wp_jnz_split' (fun hreqRomB => ?_) (fun hallowRomB => ?_)
    · (try c0_hstraight); refine ld_ph_off 44 hmPh ph.slice_rom_bytes ?_; c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hrom0B => ?_)
      c0_hfast_nogrp_nobound
      exact hJ1 fun _ =>
        congrArg UInt32.ofBitVec (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hrom0B; exact
          hrom0B))
    · have hno : modeRequireNoRom mode = false := by
        unfold modeRequireNoRom
        exact bne_eq_false_iff_eq.mpr
          (bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hallowRomB; exact hallowRomB))
      c0_hfast_nogrp_nobound
      exact hJ1 fun ht => absurd ht (by rw [hno]; decide)

/-! ## 3. Mode-Parameterized Sort & Symbol Table WP Proofs -/

public theorem cpc_check_one_sort_mode_wp (Γ : Env) :
    ∀ xs m Q X, cpcCheckOneSortModeSpec xs m Q X →
      Func.wp Γ cpc_check_one_sort_mode_body xs m Q X := by
  rintro ⟨sortBase, idx, baseId, mode, ⟨⟩⟩ m Q X
    ⟨base, bs, sortOff, R, hsb, hfit, hlen, hbid, hm, hQ⟩
  subst hsb
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hmSr := bytes_focus_sortRec (off := sortOff + 16 * idx.toNat) (by omega) (by omega) hm
  clear hm
  let sr := sortRecAt bs (sortOff + 16 * idx.toNat)
  unfold Func.wp cpc_check_one_sort_mode_body
  sym =>
    fstep; fstep; fstep
    ftactic =>
      simp only [bv32_idx_shl4_eq, ptr_add_ofNat_assoc]
      sym =>
        fsteps
        all_goals ftactic => try exact herr0
        all_goals ftactic =>
          have hselfEq : sr.self_id = baseId + idx := by assumption
          have hselfNat : sr.self_id.toNat = baseId.toNat + idx.toNat := by
            rw [hselfEq, BitVec.toNat_add, Nat.mod_eq_of_lt hbid]
          refine hQ 1#64 (Or.inr rfl) (fun _ => ?_)
          first
          | (have hsub : modeAllowSubExt mode = true := bne_iff_ne.mpr (by assumption)
             have haLt : sr.a.toNat < baseId.toNat + idx.toNat := by
               rw [← hselfNat]; dsimp only [sr] at *; bv_omega
             have hbLt : sr.b.toNat < baseId.toNat + idx.toNat := by
               rw [← hselfNat]; dsimp only [sr] at *; bv_omega
             unfold RawOneSortOkMode; simp only [hsub, ↓reduceIte]
             exact ⟨hselfNat, Or.inr ⟨by assumption, haLt, hbLt⟩⟩)
          | (have hb0 : sr.b = 0#32 := by assumption
             have hnonArr :
                 (sr.kind = 0#32 ∧ sr.a = 0#32) ∨
                 (sr.kind = 1#32 ∧ sr.a = 0#32) ∨
                 (sr.kind = 2#32 ∧ modeAllowReal mode = true ∧ sr.a = 0#32) ∨
                 (sr.kind = 3#32 ∧ 1 ≤ sr.a.toNat ∧ sr.a.toNat < maxBvWidth) ∨
                 sr.kind = 5#32 ∨
                 (sr.kind = 9#32 ∧ modeAllowDtQuant mode = true) := by
               first
               | exact Or.inl ⟨by assumption, by assumption⟩
               | exact Or.inr (Or.inl ⟨by assumption, by assumption⟩)
               | exact Or.inr (Or.inr (Or.inl ⟨by assumption,
                   bne_iff_ne.mpr (by assumption), by assumption⟩))
               | (have hge1 : 1 ≤ sr.a.toNat := by
                    have h : (1#32 : BitVec 32).toNat ≤ sr.a.toNat := by assumption
                    simpa using h
                  have hltMax : sr.a.toNat < maxBvWidth := by
                    have h : sr.a.toNat < (0x10000000#32 : BitVec 32).toNat := by assumption
                    simpa [maxBvWidth] using h
                  exact Or.inr (Or.inr (Or.inr (Or.inl ⟨by assumption, hge1, hltMax⟩))))
               | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by assumption)))))
               | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by assumption,
                   bne_iff_ne.mpr (by assumption)⟩))))
             unfold RawOneSortOkMode
             cases modeAllowSubExt mode
             · exact ⟨hselfNat, hb0, hnonArr⟩
             · exact ⟨hselfNat, Or.inl ⟨hb0, hnonArr⟩⟩)

public theorem cpc_check_sort_table_mode_wp (Γ : Env)
    (hOne : Γ.Has "cpc_check_one_sort_mode" cpcCheckOneSortModeSpec) :
    ∀ xs m Q X, cpcCheckSortTableModeSpec xs m Q X →
      Func.wp Γ cpc_check_sort_table_mode_body xs m Q X := by
  rintro ⟨sortBase, count, baseId, mode, ⟨⟩⟩ m Q X
    ⟨base, bs, sortOff, R, hsb, hfit, hlen, hbid, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hbid32 : baseId.toNat + count.toNat < 2 ^ 32 := by
    simpa [noneId] using Nat.lt_trans hbid (by decide)
  unfold Func.wp cpc_check_sort_table_mode_body
  refine wp_loop_inv (ts := [i32])
    (fun (i, ()) mL =>
      mL = m ∧ i.toNat ≤ count.toNat ∧
      ∀ k < i.toNat, RawOneSortOkMode mode (sortRecAt bs (sortOff + 16 * k)) (baseId.toNat + k))
    (fun (i, ()) _ => count.toNat - i.toNat)
    (fun J hJ => by
      c0_hfast_nogrp_nobound
      exact hJ (0#32, ()) m ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
    (fun J (i, ()) mL ⟨hmEq, hle, hpre⟩ ih => ?_)
  subst hmEq; c0_hstraight
  refine wp_jnz_split' (fun hltB => ?_) (fun hgeB => ?_)
  · have hlt : i.toNat < count.toNat := by dsimp [Arg.val] at hltB; simpa [BitVec.ult] using hltB
    try c0_hstraight
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hOne
    refine ⟨base, bs, sortOff, R, hsb, hfit, by omega, by omega, hm, fun r hr01 hrOk => ?_⟩
    c0_hstraight
    refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hnzB => ?_)
    have h1 : r = 1#64 := by
      rcases hr01 with rfl | rfl
      · dsimp [Arg.val] at hnzB; simp at hnzB
      · rfl
    have hiOk := hrOk h1
    have hsucc : (i + 1#32).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    c0_hfast_nogrp_nobound
    refine ih (i + 1#32, ()) mL (by dsimp only; rw [hsucc]; omega) ⟨rfl, by omega, fun k hk => ?_⟩
    rw [hsucc] at hk
    by_cases hki : k < i.toNat
    · exact hpre k hki
    · have heq : k = i.toNat := by omega
      subst heq; exact hiOk
  · have hge : count.toNat ≤ i.toNat := by dsimp [Arg.val] at hgeB; simpa [BitVec.ult] using hgeB
    have heq : i.toNat = count.toNat := by omega
    c0_hfast_nogrp_nobound
    exact hQ 1#64 (Or.inr rfl) (fun _ k hk => hpre k (by omega))

public theorem cpc_check_sym_kind_mode_wp (Γ : Env) :
    ∀ xs m Q X, cpcCheckSymKindModeSpec xs m Q X →
      Func.wp Γ cpc_check_sym_kind_mode_body xs m Q X := by
  rintro ⟨ka, mode, ⟨⟩⟩ m Q X hQ
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  unfold Func.wp cpc_check_sym_kind_mode_body
  sym =>
    fsteps
    all_goals ftactic => try exact herr0
    all_goals ftactic =>
      refine hQ 1#64 (Or.inr rfl) (fun _ => ?_)
      first
      | exact Or.inl (by assumption)
      | exact Or.inr (Or.inl ⟨by assumption, by assumption⟩)
      | exact Or.inr (Or.inr ⟨Or.inl (by assumption), bne_iff_ne.mpr (by assumption)⟩)
      | exact Or.inr (Or.inr ⟨Or.inr (by assumption), bne_iff_ne.mpr (by assumption)⟩)

public theorem cpc_check_sym_table_mode_wp (Γ : Env)
    (hPoolBase : Γ.Has "cpc_local_pool_base" cpcLocalPoolBaseSpec)
    (hSymKind : Γ.Has "cpc_check_sym_kind_mode" cpcCheckSymKindModeSpec)
    (hPoolLt : Γ.Has "cpc_check_pool_lt" cpcCheckPoolLtSpec) :
    ∀ xs m Q X, cpcCheckSymTableModeSpec xs m Q X →
      Func.wp Γ cpc_check_sym_table_mode_body xs m Q X := by
  rintro ⟨in0Ptr, certPtr, isCertW, mode, ⟨⟩⟩ m Q X ⟨in0, cert, R, hdagm, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hdag := hdagm.1
  rcases hdag with ⟨hpf, hin0Fit, hcertB⟩
  have hpb := probLayout_bounds hpf; dsimp only at hpb
  let ph := probHdrAt in0
  have hmPh := bytes_focus_probHdr hpf.1 (by omega) (cpcBufs_in0 hm)
  unfold Func.wp cpc_check_sym_table_mode_body
  iterate 3 (
    (try c0_hstraight)
    (first
      | refine ld_ph_0 ph hmPh ?_ | refine ld_ph_off 4 hmPh ph.slice_version ?_
      | refine ld_ph_off 8 hmPh ph.slice_n_sorts ?_ | refine ld_ph_off 12 hmPh ph.slice_n_syms ?_
      | refine ld_ph_off 16 hmPh ph.slice_n_nodes ?_ | refine ld_ph_off 20 hmPh ph.slice_n_pool ?_
      | refine ld_ph_off 24 hmPh ph.slice_n_lit ?_
      | refine ld_ph_off 28 hmPh ph.slice_n_asserts ?_
      | refine ld_ph_off 32 hmPh ph.slice_n_lemmas ?_ | refine ld_ph_off 36 hmPh ph.slice_n_dt ?_
      | refine ld_ph_off 40 hmPh ph.slice_prob_bytes ?_
      | refine ld_ph_off 44 hmPh ph.slice_rom_bytes ?_
      | refine ld_ph_off 48 hmPh ph.slice_reserved0 ?_
      | refine ld_ph_off 52 hmPh ph.slice_reserved1 ?_
      | refine ld_ph_off 56 hmPh ph.slice_reserved2 ?_
      | refine ld_ph_off 60 hmPh ph.slice_reserved3 ?_))
  try c0_hstraight
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPoolBase
  have hisCertBne : (isCertW != 0#32) = decide (isCertW ≠ 0#32) := by
    cases h : (isCertW == 0#32) with
    | true =>
      have heq : isCertW = 0#32 := of_decide_eq_true h
      simp [heq]
    | false =>
      have hne : isCertW ≠ 0#32 := of_decide_eq_false h
      simp [hne]
  refine ⟨isCertW != 0#32, in0, cert, R, by rw [hisCertBne]; exact hdagm.1,
    by rw [hisCertBne]; simp, by rw [hisCertBne]; exact hm, ?_⟩
  (try c0_hstraight)
  (first
    | refine ld_ph_0 ph hmPh ?_ | refine ld_ph_off 4 hmPh ph.slice_version ?_
    | refine ld_ph_off 8 hmPh ph.slice_n_sorts ?_ | refine ld_ph_off 12 hmPh ph.slice_n_syms ?_
    | refine ld_ph_off 16 hmPh ph.slice_n_nodes ?_ | refine ld_ph_off 20 hmPh ph.slice_n_pool ?_)
  c0_hstraight
  -- Branch on `is_cert != 0` via `wp_join_state` into the unified loop
  let isCert : Bool := decide (isCertW ≠ 0#32)
  have hisCertEq : (isCertW ≠ 0#32) ↔ isCert = true := by simp [isCert]
  let bsBuf : List UInt8 := if isCert then cert else in0
  let basePtr : BitVec 64 := if isCert then certPtr else in0Ptr
  let symOff : Nat :=
    if isCert then (certHdrAt cert).toWire.layout.symXOff else ph.toWire.layout.symOff
  let poolOff : Nat :=
    if isCert then (certHdrAt cert).toWire.layout.poolXOff else ph.toWire.layout.poolOff
  let cntW : BitVec 32 := if isCert then (certHdrAt cert).n_syms_x else ph.n_syms
  let baseIdW : BitVec 32 := if isCert then ph.n_syms else 0#32
  let sortBndW : BitVec 32 := if isCert then ph.n_sorts + (certHdrAt cert).n_sorts_x else ph.n_sorts
  let nPoolW : BitVec 32 := if isCert then (certHdrAt cert).n_pool_x else ph.n_pool
  refine wp_join_state (ts := [i64, i32, i32, i32, i32])
    (fun _ : Unit =>
      (basePtr + BitVec.ofNat 64 symOff, cntW, baseIdW, sortBndW, nPoolW, ()))
    (fun _ m' => m' = m ∧
      basePtr.toNat + bsBuf.length < 2 ^ 64 ∧
      symOff + 16 * cntW.toNat ≤ bsBuf.length ∧
      poolOff % 4 = 0 ∧
      poolOff + 4 * nPoolW.toNat ≤ bsBuf.length ∧
      baseIdW.toNat + cntW.toNat < noneId.toNat ∧
      sortBndW.toNat = rawSortBound isCert in0 cert ∧
      rawLocalPoolBase isCert in0Ptr certPtr in0 cert = basePtr + BitVec.ofNat 64 poolOff ∧
      ∃ Rbuf, (bytes basePtr bsBuf ⋆ Rbuf) m')
    (fun _ _ m' hInv => ?_) (fun J hJ => ?_)
  · rcases hInv with ⟨rfl, hbufFit, hsymBnd, hpoolMod4, hpoolBnd, hbidMax, hsbEq, hpoolBaseEq,
      Rbuf, hmBuf⟩
    have hbid32 : baseIdW.toNat + cntW.toNat < 2 ^ 32 := by
      simpa [noneId] using Nat.lt_trans hbidMax (by decide)
    dsimp only [Blocks.get]; try c0_hstraight
    refine wp_loop_inv (ts := [i32])
      (fun (i, ()) mL => mL = m' ∧ i.toNat ≤ cntW.toNat ∧
        ∀ k < i.toNat, RawOneSymOkMode mode bsBuf (poolOff / 4) nPoolW.toNat sortBndW.toNat
          (baseIdW.toNat + k) (symRecAt bsBuf (symOff + 16 * k)))
      (fun (i, ()) _ => cntW.toNat - i.toNat)
      (fun J hJ0 => by
        c0_hfast_nogrp_nobound
        exact hJ0 (0#32, ()) m' ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
      (fun J (i, ()) mL ⟨hmEq, hle, hpre⟩ ih => ?_)
    subst hmEq; c0_hstraight
    refine wp_jnz_split' (fun hltB => ?_) (fun hgeB => ?_)
    · have hlt : i.toNat < cntW.toNat := by
        dsimp [Arg.val] at hltB; simpa [BitVec.ult] using hltB
      let yr := symRecAt bsBuf (symOff + 16 * i.toNat)
      have hmYr := bytes_focus_symRec (off := symOff + 16 * i.toNat) (by omega) (by omega) hmBuf
      try c0_hstraight
      refine wp_load_bytes_zero rfl (by decide) hmYr
        (by dsimp [Arg.val]; rw [bv32_idx_shl4_eq, ptr_add_ofNat_assoc])
        (by rw [yr.toBytes_length]; decide) (by rw [yr.toBytes_length]; decide) yr.slice_self_id ?_
      c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hselfB => ?_)
      have hselfNat : yr.self_id.toNat = baseIdW.toNat + i.toNat := by
        have heq : yr.self_id = baseIdW + i :=
          bne_eq_false_iff_eq.mp (by dsimp [Arg.val] at hselfB; exact hselfB)
        rw [heq, BitVec.toNat_add, Nat.mod_eq_of_lt (by omega)]
      (try c0_hstraight)
      refine wp_load_bytes_off 4 rfl (by decide) hmYr
        (by dsimp [Arg.val]; rw [bv32_idx_shl4_eq]; simp only [ptr_add_ofNat_assoc, Nat.add_assoc])
        (by rw [yr.toBytes_length]; decide) (by rw [yr.toBytes_length]; decide) yr.slice_kind_arity
          ?_
      (try c0_hstraight)
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSymKind
      intro rK hrK01 hrKOk; c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hrK1B => ?_)
      have hkindOk : RawSymKindOkMode mode yr.kind_arity := hrKOk (by
        rcases hrK01 with rfl | rfl
        · dsimp [Arg.val] at hrK1B; simp at hrK1B
        · rfl)
      (try c0_hstraight)
      refine wp_load_bytes_off 4 rfl (by decide) hmYr
        (by dsimp [Arg.val]; rw [bv32_idx_shl4_eq]; simp only [ptr_add_ofNat_assoc, Nat.add_assoc])
        (by rw [yr.toBytes_length]; decide) (by rw [yr.toBytes_length]; decide) yr.slice_kind_arity
          ?_
      (try c0_hstraight)
      refine wp_load_bytes_off 8 rfl (by decide) hmYr
        (by dsimp [Arg.val]; rw [bv32_idx_shl4_eq]; simp only [ptr_add_ofNat_assoc, Nat.add_assoc])
        (by rw [yr.toBytes_length]; decide) (by rw [yr.toBytes_length]; decide) yr.slice_ret_sort ?_
      c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hretB => ?_)
      have hretLt : yr.ret_sort.toNat < sortBndW.toNat := by
        dsimp [Arg.val] at hretB; simpa [BitVec.ule] using hretB
      (try c0_hstraight)
      refine wp_load_bytes_off 12 rfl (by decide) hmYr
        (by dsimp [Arg.val]; rw [bv32_idx_shl4_eq]; simp only [ptr_add_ofNat_assoc, Nat.add_assoc])
        (by rw [yr.toBytes_length]; decide) (by rw [yr.toBytes_length]; decide)
          yr.slice_arg_pool_off ?_
      c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hpoolOkB => ?_)
      have hargBnd : yr.arg_pool_off.toNat + (yr.kind_arity >>> 8).toNat ≤ nPoolW.toNat := by
        have hle : (BitVec.setWidth 64 yr.arg_pool_off +
            BitVec.setWidth 64 (yr.kind_arity >>> 8)).toNat ≤
            (BitVec.setWidth 64 nPoolW).toNat := by
          dsimp [Arg.val] at hpoolOkB; simpa [BitVec.ult] using hpoolOkB
        have haLt := yr.arg_pool_off.isLt; have hbLt := (yr.kind_arity >>> 8).isLt
        rw [bv64_add_toNat (by rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]; omega),
          bv32_setWidth64_toNat, bv32_setWidth64_toNat, bv32_setWidth64_toNat] at hle
        exact hle
      (try c0_hstraight)
      refine wp_load_bytes_off 12 rfl (by decide) hmYr
        (by dsimp [Arg.val]; rw [bv32_idx_shl4_eq]; simp only [ptr_add_ofNat_assoc, Nat.add_assoc])
        (by rw [yr.toBytes_length]; decide) (by rw [yr.toBytes_length]; decide)
          yr.slice_arg_pool_off ?_
      (try c0_hstraight)
      have harLtNone : (yr.kind_arity >>> 8).toNat < noneId.toNat := by
        have h1 : (yr.kind_arity >>> 8).toNat = yr.kind_arity.toNat / 256 := by
          rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        have h2 := yr.kind_arity.isLt
        simpa [noneId] using show (yr.kind_arity >>> 8).toNat < 4294967295 by omega
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPoolLt
      refine ⟨basePtr, bsBuf, poolOff / 4, Rbuf,
        by rw [hisCertBne, hpoolBaseEq]; congr 1; congr 1; omega,
        hbufFit, Nat.le_of_lt harLtNone,
        by change 4 * (poolOff / 4 + yr.arg_pool_off.toNat + (yr.kind_arity >>> 8).toNat) ≤
          _; omega,
        hmBuf, fun rP hrP01 hrPOk => ?_⟩
      c0_hstraight
      refine wp_jnz_split' (fun _ => by c0_hfast_nogrp_nobound; exact herr0) (fun hrP1B => ?_)
      have hpoolLtOk : RawPoolLt bsBuf (poolOff / 4 + yr.arg_pool_off.toNat)
          (yr.kind_arity >>> 8).toNat sortBndW.toNat := hrPOk (by
        rcases hrP01 with rfl | rfl
        · dsimp [Arg.val] at hrP1B; simp at hrP1B
        · rfl)
      have hsucc : (i + 1#32).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      c0_hfast_nogrp_nobound
      refine ih (i + 1#32, ()) mL (by dsimp only; rw [hsucc]; omega) ⟨rfl, by omega, fun k hk => ?_⟩
      rw [hsucc] at hk
      by_cases hki : k < i.toNat
      · exact hpre k hki
      · have heq : k = i.toNat := by omega
        subst heq; exact ⟨hselfNat, hkindOk, hretLt, hargBnd, hpoolLtOk⟩
    · have hge : cntW.toNat ≤ i.toNat := by
        dsimp [Arg.val] at hgeB; simpa [BitVec.ult] using hgeB
      have heq : i.toNat = cntW.toNat := by omega
      c0_hfast_nogrp_nobound
      apply hQ 1#64 (Or.inr rfl)
      intro _
      dsimp only
      split
      · rename_i hne
        have hc : isCert = true := hisCertEq.mp hne
        have hsbC : sortBndW.toNat =
            (probHdrAt in0).toWire.nSorts.toNat + (certHdrAt cert).toWire.nSortsX.toNat := by
          rw [hsbEq]; unfold rawSortBound; simp [hc]
        intro k hk
        have hcntC : cntW.toNat = (certHdrAt cert).toWire.nSymsX.toNat := by
          simp only [cntW, hc, ↓reduceIte]; rfl
        have hk' := hpre k (by omega)
        simp only [bsBuf, symOff, poolOff, baseIdW, nPoolW, hc, ↓reduceIte, hsbC] at hk'
        exact hk'
      · rename_i hne
        have hf : isCert = false := Bool.eq_false_iff.mpr (fun hc => hne (hisCertEq.mpr hc))
        have hsbP : sortBndW.toNat = (probHdrAt in0).toWire.nSorts.toNat := by
          rw [hsbEq]; unfold rawSortBound; simp [hf]
        intro k hk
        have hcntP : cntW.toNat = (probHdrAt in0).toWire.nSyms.toNat := by
          simp only [cntW, hf, Bool.false_eq_true, ↓reduceIte]; rfl
        have hk' := hpre k (by omega)
        simp only [bsBuf, symOff, poolOff, baseIdW, nPoolW, hf, Bool.false_eq_true,
          ↓reduceIte, hsbP] at hk'
        exact hk'
  · -- Entry of `is_cert != 0` branch
    refine wp_jnz_split' (fun hcertTrueB => ?_) (fun hcertFalseB => ?_)
    · have hne : isCertW ≠ 0#32 := by
        dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hcertTrueB
        exact of_decide_eq_true hcertTrueB
      have hc : isCert = true := hisCertEq.mp hne
      have hdecT : decide (isCertW ≠ 0#32) = true := hc
      simp only [hdecT, ↓reduceIte] at hcertB
      rcases hcertB with ⟨hcf, hcertFit, htotS, htotSy, _⟩
      have hcb := certLayout_bounds hcf; dsimp only at hcb
      let ch := certHdrAt cert
      have hmCert : (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ R)) m := by
        unfold cpcBufs at hm; simp only [hdecT, ↓reduceIte] at hm; exact sep_cast hm (by ac_rfl)
      have hmCh := bytes_focus_certHdr hcf.1 (by omega) hmCert
      iterate 6
        ((try c0_hstraight)
         first
         | refine wp_load_hdr64_u32 8 hmCh (congrArg (_ + ·) rfl) (CpcCertHdr.toBytes_length ch)
             (by decide) (CpcCertHdr.slice_n_sorts_x ch) ?_
         | refine wp_load_hdr64_u32 12 hmCh (congrArg (_ + ·) rfl) (CpcCertHdr.toBytes_length ch)
             (by decide) (CpcCertHdr.slice_n_syms_x ch) ?_
         | refine wp_load_hdr64_u32 20 hmCh (congrArg (_ + ·) rfl) (CpcCertHdr.toBytes_length ch)
             (by decide) (CpcCertHdr.slice_n_pool_x ch) ?_
         | refine ld_ph_0 ph hmPh ?_
         | refine ld_ph_off 4 hmPh ph.slice_version ?_
         | refine ld_ph_off 8 hmPh ph.slice_n_sorts ?_
         | refine ld_ph_off 12 hmPh ph.slice_n_syms ?_
         | refine ld_ph_off 16 hmPh ph.slice_n_nodes ?_)
      c0_hfast_nogrp_nobound
      have hsymAddr : certPtr + 64#64 + (BitVec.setWidth 64 ch.n_sorts_x <<< (4 : Nat)) =
          basePtr + BitVec.ofNat 64 symOff := by
        have hsy : symOff = 64 + 16 * ch.n_sorts_x.toNat := by
          simp only [symOff, hc, ↓reduceIte]; exact hcb.2.1
        simp only [basePtr, hc, ↓reduceIte, hsy, bv32_idx_shl4_eq, ptr_add_ofNat_assoc]
      have hnsP : ph.n_sorts.toNat = (probHdrAt in0).toWire.nSorts.toNat := rfl
      have hnsC : ch.n_sorts_x.toNat = (certHdrAt cert).toWire.nSortsX.toNat := rfl
      have hnyC : ch.n_syms_x.toNat = (certHdrAt cert).toWire.nSymsX.toNat := rfl
      have hnpC : ch.n_pool_x.toNat = (certHdrAt cert).toWire.nPoolX.toNat := rfl
      have htotS32 : ph.n_sorts.toNat + ch.n_sorts_x.toNat < 2 ^ 32 := by
        rw [hnsP, hnsC]; simpa [noneId] using Nat.lt_trans htotS (by decide)
      have hsbC : sortBndW.toNat = rawSortBound isCert in0 cert := by
        simp only [sortBndW, rawSortBound, hc, ↓reduceIte]
        rw [BitVec.toNat_add, Nat.mod_eq_of_lt htotS32]; rfl
      have hsymOffC : symOff = (certHdrAt cert).toWire.layout.symXOff := by
        simp only [symOff, hc, ↓reduceIte]
      have hpoolOffC : poolOff = (certHdrAt cert).toWire.layout.poolXOff := by
        simp only [poolOff, hc, ↓reduceIte]
      have hJ' := hJ () m ⟨rfl,
        by simp only [basePtr, bsBuf, hc, ↓reduceIte]; exact hcertFit,
        by
          simp only [cntW, bsBuf, hc, ↓reduceIte, hsymOffC]
          change (certHdrAt cert).toWire.layout.symXOff +
            16 * (certHdrAt cert).toWire.nSymsX.toNat ≤ cert.length
          omega,
        by simp only [hpoolOffC]; exact hcb.2.2.2.2.1,
        by
          simp only [nPoolW, bsBuf, hc, ↓reduceIte, hpoolOffC]
          change (certHdrAt cert).toWire.layout.poolXOff +
            4 * (certHdrAt cert).toWire.nPoolX.toNat ≤ cert.length
          omega,
        by simp only [baseIdW, cntW, hc, ↓reduceIte]; exact htotSy,
        hsbC,
        by unfold rawLocalPoolBase; simp [basePtr, poolOff, hc],
        bytes in0Ptr in0 ⋆ R, by simp only [basePtr, bsBuf, hc, ↓reduceIte]; exact hmCert⟩
      change J (certPtr + 64#64 + (BitVec.setWidth 64 ch.n_sorts_x <<< (4 : Nat)),
        ch.n_syms_x, ph.n_syms, ph.n_sorts + ch.n_sorts_x, ch.n_pool_x, ()) m
      rw [hsymAddr]
      simpa [cntW, baseIdW, sortBndW, nPoolW, hc] using hJ'
    · have heq0 : isCertW = 0#32 := by
        dsimp [Arg.val, liftCmp, CmpOp.evalBits] at hcertFalseB
        exact bne_eq_false_iff_eq.mp hcertFalseB
      have hf : isCert = false := by simp [isCert, heq0]
      have hdecF : decide (isCertW ≠ 0#32) = false := hf
      have hmIn0 : (bytes in0Ptr in0 ⋆ R) m := by
        unfold cpcBufs at hm; simp only [hdecF, Bool.false_eq_true, ↓reduceIte] at hm; exact hm
      c0_hfast_nogrp_nobound
      have hsymAddr : in0Ptr + 64#64 + (BitVec.setWidth 64 ph.n_sorts <<< (4 : Nat)) =
          basePtr + BitVec.ofNat 64 symOff := by
        have hsy : symOff = 64 + 16 * ph.n_sorts.toNat := by
          simp only [symOff, hf, Bool.false_eq_true, ↓reduceIte]; exact hpb.2.1
        simp only [basePtr, hf, Bool.false_eq_true, ↓reduceIte, hsy, bv32_idx_shl4_eq,
          ptr_add_ofNat_assoc]
      have hsbP : sortBndW.toNat = rawSortBound isCert in0 cert := by
        simp only [sortBndW, rawSortBound, hf, Bool.false_eq_true, ↓reduceIte]; rfl
      have hnsyP : ph.n_syms.toNat = (probHdrAt in0).toWire.nSyms.toNat := rfl
      have hnpP : ph.n_pool.toNat = (probHdrAt in0).toWire.nPool.toNat := rfl
      have hsymOffP : symOff = (probHdrAt in0).toWire.layout.symOff := by
        simp only [symOff, ph, hf, Bool.false_eq_true, ↓reduceIte]
      have hpoolOffP : poolOff = (probHdrAt in0).toWire.layout.poolOff := by
        simp only [poolOff, ph, hf, Bool.false_eq_true, ↓reduceIte]
      have hJ' := hJ () m ⟨rfl,
        by simp only [basePtr, bsBuf, hf, Bool.false_eq_true, ↓reduceIte]; exact hin0Fit,
        by simp only [cntW, bsBuf, hf, Bool.false_eq_true, ↓reduceIte, hsymOffP, hnsyP]; omega,
        by simp only [hpoolOffP]; exact hpb.2.2.2.2.1,
        by simp only [nPoolW, bsBuf, hf, Bool.false_eq_true, ↓reduceIte, hpoolOffP, hnpP]; omega,
        by simp only [baseIdW, cntW, hf, Bool.false_eq_true, ↓reduceIte,
          hnsyP]; simpa using hpf.2.2.2.2.1,
        hsbP,
        by unfold rawLocalPoolBase; simp [basePtr, poolOff, ph, hf],
        R, by simp only [basePtr, bsBuf, hf, Bool.false_eq_true, ↓reduceIte]; exact hmIn0⟩
      change J (in0Ptr + 64#64 + (BitVec.setWidth 64 ph.n_sorts <<< (4 : Nat)),
        ph.n_syms, 0#32, ph.n_sorts, ph.n_pool, ()) m
      rw [hsymAddr]
      simpa [cntW, baseIdW, sortBndW, nPoolW, hf] using hJ'

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
