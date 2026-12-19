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
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.Std.BytesU32
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalcExt.LoopTactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper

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

private theorem len_le_u64_of_fit {ptr : BitVec 64} {n : Nat} (h : ptr.toNat + n < 2 ^ 64) :
    n ≤ 2 ^ 64 :=
  Nat.le_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left n ptr.toNat) h)

private theorem align8_mul8 (k : Nat) : Wire.align8 (8 * k) = 8 * k := by
  dsimp only [Wire.align8]
  rw [Nat.add_comm, Nat.add_mul_div_left 7 k (by decide), show 7 / 8 = 0 from rfl,
    Nat.zero_add, Nat.mul_comm]

private theorem align8_hdr16 (k : Nat) : Wire.align8 (64 + 16 * k) = 64 + 16 * k := by
  have heq : 64 + 16 * k = 8 * (8 + 2 * k) := by rw [Nat.mul_add, ← Nat.mul_assoc]
  rw [heq, align8_mul8]

private theorem align8_add_mul8 {a : Nat} (ha : a % 8 = 0) (b : Nat) :
    Wire.align8 (a + b * 8) = a + 8 * b := by
  have hd := Nat.div_add_mod a 8; rw [ha, Nat.add_zero] at hd
  rw [← hd, Nat.mul_comm b 8, ← Nat.mul_add, align8_mul8]

private theorem align8_add_mul4_lt {off a b : Nat} {n : BitVec 32}
    (ho : off < a) (hb : a + 4 * 2 ^ 32 + 8 ≤ b) :
    Wire.align8 (off + n.toNat * 4) < b := by
  have h1 := Wire.align8_lt (off + n.toNat * 4)
  have h2 : n.toNat * 4 < 4 * 2 ^ 32 := by
    rw [Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_left n.isLt (by decide)
  exact Nat.lt_of_lt_of_le (Nat.lt_trans h1 (Nat.add_lt_add_right (Nat.add_lt_add ho h2) 8)) hb

private theorem mod4_of_mod8 {n : Nat} (h : n % 8 = 0) : n % 4 = 0 := by
  have hd := Nat.div_add_mod n 8; rw [h, Nat.add_zero] at hd
  rw [← hd, show 8 * (n / 8) = 4 * (2 * (n / 8)) by rw [← Nat.mul_assoc]]
  exact Nat.mul_mod_right 4 _

private theorem mul4_div4 {n : Nat} (h : n % 4 = 0) : 4 * (n / 4) = n := by
  have hd := Nat.div_add_mod n 4; rw [h, Nat.add_zero] at hd; exact hd

private theorem rec16_off_le {off n len i : Nat} (hle : off + 16 * n ≤ len) (hi : i < n) :
    off + 16 * i + 16 ≤ len :=
  Nat.le_trans (by rw [Nat.add_assoc]; exact Nat.add_le_add_left (Nat.mul_le_mul_left 16 hi) off)
    hle

private theorem bv32_add1_toNat {i n : BitVec 32} (hlt : i.toNat < n.toNat) :
    (i + 1#32).toNat = i.toNat + 1 := by
  rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
    Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hlt n.isLt)]

private theorem bv32_odd_of_and1 {v : BitVec 32} (h : (v &&& 1#32) ≠ 0#32) : v.toNat % 2 = 1 := by
  have h1 : (v &&& 1#32).toNat = v.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hne : (v &&& 1#32).toNat ≠ 0 := fun hz => h (BitVec.eq_of_toNat_eq hz)
  rw [h1] at hne; exact (Nat.mod_two_eq_zero_or_one v.toNat).resolve_left hne

private theorem bv32_even_of_and1 {v : BitVec 32} (h : (v &&& 1#32) = 0#32) : v.toNat % 2 = 0 := by
  have h1 : (v &&& 1#32).toNat = v.toNat % 2 := by
    rw [BitVec.toNat_and, show (1#32 : BitVec 32).toNat = 2 ^ 1 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod]
  have hz := congrArg BitVec.toNat h
  rw [h1] at hz; exact hz

public theorem cpc_gcd64_wp (Γ : Env) :
    ∀ xs m Q X, cpcGcd64Spec xs m Q X → Func.wp Γ cpc_gcd64_body xs m Q X := by
  rintro ⟨a0, b0, ⟨⟩⟩ m Q X hQ
  unfold cpcGcd64Spec at hQ
  dsimp only [Func.wp, cpc_gcd64_body]
  refine wp_loop_inv (ts := [i64, i64])
    (fun st mL => mL = m ∧ Nat.gcd st.1.toNat st.2.1.toNat = Nat.gcd a0.toNat b0.toNat)
    (fun st _ => st.2.1.toNat)
    (fun J hJ => by fsteps_straight; exact hJ (a0, b0, ()) m ⟨rfl, rfl⟩)
    (fun J st mL hInv ih => ?_)
  rcases st with ⟨a, b, ⟨⟩⟩; rcases hInv with ⟨rfl, hgcd⟩
  fguard_split hne heq
  · have hbPos : 0 < b.toNat := Nat.pos_of_ne_zero fun hz => hne (BitVec.eq_of_toNat_eq hz)
    have hremLt : (a % b).toNat < b.toNat := by rw [BitVec.toNat_umod]; exact Nat.mod_lt _ hbPos
    have hgcdNext : Nat.gcd b.toNat (a % b).toNat = Nat.gcd a0.toNat b0.toNat := by
      rw [BitVec.toNat_umod, Nat.gcd_comm b.toNat, ← Nat.gcd_rec, Nat.gcd_comm, hgcd]
    fsteps_straight
    exact ih (b, a % b, ()) mL hremLt ⟨rfl, hgcdNext⟩
  · have hres : a = BitVec.ofNat 64 (Nat.gcd a0.toNat b0.toNat) := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by
        have hlt := a.isLt; rw [← hgcd, heq, show (0#64 : BitVec 64).toNat = 0 from rfl,
          Nat.gcd_zero_right]; exact hlt)]
      rw [← hgcd, heq, show (0#64 : BitVec 64).toNat = 0 from rfl, Nat.gcd_zero_right]
    fsteps_straight
    simpa [hres] using hQ

private theorem bv64_align8_step {off a b : Nat} (n : BitVec 32)
    (ho : off < a) (ha : a ≤ 2 ^ 40) (hb : a + 4 * 2 ^ 32 + 8 ≤ b) :
    ((BitVec.ofNat 64 off + (BitVec.setWidth 64 n <<< (2 : Nat))) + 7#64) &&& ~~~7#64 =
      BitVec.ofNat 64 (Wire.align8 (off + n.toNat * 4)) ∧
    Wire.align8 (off + n.toNat * 4) < b :=
  ⟨by simpa [Nat.mul_comm _ 4, BitVec.shiftLeft_eq'] using
      bv64_align8_add_shl2 (off := off) (n := n) (Nat.lt_of_lt_of_le ho ha),
   align8_add_mul4_lt ho hb⟩

private theorem ld_ph_0 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} (ph : CpcProbHdr) {R : Mem 64 → Prop}
    {k : Val i32 → Expr Val Cont rs} (hm : (bytes base ph.toBytes ⋆ R) m)
    (hk : wp Γ Q X (k ph.magic) m) : wp Γ Q X (.load i32 (.var base) k) m :=
  wp_load_bytes_zero rfl (by decide) hm rfl (by rw [ph.toBytes_length]; decide)
    (by rw [ph.toBytes_length]; decide) ph.slice_magic hk

private theorem ld_ph_off {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {ph : CpcProbHdr} {R : Mem 64 → Prop} (off : Nat)
    {v : BitVec 32} {k : Val i32 → Expr Val Cont rs} (hm : (bytes base ph.toBytes ⋆ R) m)
    (hs : (ph.toBytes.drop off).take 4 = Int.toBytes 4 v.toInt) (hk : wp Γ Q X (k v) m)
    (hb : off + 4 ≤ 64) :
    wp Γ Q X (.load i32 (.var (base + BitVec.ofNat 64 off)) k) m :=
  wp_load_hdr64_u32 off hm rfl ph.toBytes_length hb hs hk

private theorem ld_ch_off {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {ch : CpcCertHdr} {R : Mem 64 → Prop} (off : Nat)
    {v : BitVec 32} {k : Val i32 → Expr Val Cont rs} (hm : (bytes base ch.toBytes ⋆ R) m)
    (hs : (ch.toBytes.drop off).take 4 = Int.toBytes 4 v.toInt) (hk : wp Γ Q X (k v) m)
    (hb : off + 4 ≤ 64) :
    wp Γ Q X (.load i32 (.var (base + BitVec.ofNat 64 off)) k) m :=
  wp_load_hdr64_u32 off hm rfl ch.toBytes_length hb hs hk

private theorem ld_rec16_0 {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {recOff : Nat} {i : BitVec 32} {bs : List UInt8} {R : Mem 64 → Prop}
    {v : BitVec 32} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes (base + BitVec.ofNat 64 (recOff + 16 * i.toNat)) bs ⋆ R) m)
    (hlen : bs.length = 16) (hs : bs.take 4 = Int.toBytes 4 v.toInt) (hk : wp Γ Q X (k v) m) :
    wp Γ Q X (.load i32 (.var (base + BitVec.ofNat 64 recOff +
      (BitVec.setWidth 64 i <<< (4 : Nat)))) k) m :=
  wp_load_bytes_zero rfl (by decide) hm
    (by dsimp [Arg.val]; rw [cpc_bv32_idx_shl4_eq, ptr_add_ofNat_assoc])
    (by rw [hlen]; decide) (by rw [hlen]; decide) hs hk

private theorem ld_rec16_off {rs : List Ty} {Γ : Env} {Q : Post rs} {X : XPost} {m : Mem 64}
    {base : BitVec 64} {recOff : Nat} {i : BitVec 32} {bs : List UInt8} {R : Mem 64 → Prop}
    (off : Nat) {v : BitVec 32} {k : Val i32 → Expr Val Cont rs}
    (hm : (bytes (base + BitVec.ofNat 64 (recOff + 16 * i.toNat)) bs ⋆ R) m)
    (hlen : bs.length = 16) (hs : (bs.drop off).take 4 = Int.toBytes 4 v.toInt)
    (hk : wp Γ Q X (k v) m) (hb : off + 4 ≤ 16) :
    wp Γ Q X (.load i32 (.var (base + BitVec.ofNat 64 recOff +
      (BitVec.setWidth 64 i <<< (4 : Nat)) + BitVec.ofNat 64 off)) k) m :=
  wp_load_bytes_off off rfl (by decide) hm
    (by dsimp [Arg.val]; rw [cpc_bv32_idx_shl4_eq]; simp only [ptr_add_ofNat_assoc, Nat.add_assoc])
    (by rw [hlen]; exact hb) (by rw [hlen]; decide) hs hk

private theorem wp_ret_join {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {entry : Tup Cont [[i64]] → Expr Val Cont [i64]}
    (hentry : ∀ (J : Cont [i64]), (∀ r, Q (r, ()) m → J (r, ()) m) →
      wp Γ Q X (entry (J, ())) m) :
    wp Γ Q X (.group (sig := [[i64]])
      (fun _ => .cons (fun st => .ret (.var st.1, ())) .nil) entry) m :=
  wp_join_state (fun r : BitVec 64 => (r, ())) (fun r m' => m' = m ∧ Q (r, ()) m)
    (fun _ r _ ⟨hm, hq⟩ => by subst hm; fsteps_straight; exact hq)
    (fun J hJ => hentry J fun r hq => hJ r m ⟨rfl, hq⟩)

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
  dsimp only [ProbHeader.layout, CpcProbHdr.toWire, probHeaderBytes, recordBytes]
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  simp only [UInt32.toNat_ofBitVec]
  have hs : Wire.align8 (64 + ph.n_sorts.toNat * 16) = 64 + 16 * ph.n_sorts.toNat := by
    rw [Nat.mul_comm _ 16, align8_hdr16]
  have hy : Wire.align8 (64 + 16 * ph.n_sorts.toNat + ph.n_syms.toNat * 16) =
      64 + 16 * (ph.n_sorts.toNat + ph.n_syms.toNat) := by
    rw [Nat.mul_comm _ 16, Nat.add_assoc, ← Nat.mul_add, align8_hdr16]
  have hn : Wire.align8 (64 + 16 * (ph.n_sorts.toNat + ph.n_syms.toNat) + ph.n_nodes.toNat * 16) =
      64 + 16 * (ph.n_sorts.toNat + ph.n_syms.toNat + ph.n_nodes.toNat) := by
    rw [Nat.mul_comm _ 16, Nat.add_assoc, ← Nat.mul_add, align8_hdr16]
  rw [hs, hy, hn, align8_add_mul8 (Wire.align8_mod _)]
  let pOff := 64 + 16 * (ph.n_sorts.toNat + ph.n_syms.toNat + ph.n_nodes.toNat)
  have hpE : (64#64 + ((BitVec.setWidth 64 ph.n_sorts + BitVec.setWidth 64 ph.n_syms +
      BitVec.setWidth 64 ph.n_nodes) <<< (4 : Nat))) = BitVec.ofNat 64 pOff :=
    bv64_hdr_off3_eq ph.n_sorts ph.n_syms ph.n_nodes
  have hpBnd : pOff < 2 ^ 38 := by
    have hsum : ph.n_sorts.toNat + ph.n_syms.toNat + ph.n_nodes.toNat < 2 ^ 32 + 2 ^ 32 + 2 ^ 32 :=
      Nat.add_lt_add (Nat.add_lt_add ph.n_sorts.isLt ph.n_syms.isLt) ph.n_nodes.isLt
    exact Nat.lt_of_lt_of_le
      (Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hsum (by decide)) 64) (by decide)
  rcases bv64_align8_step (b := 2 ^ 38 + 2 ^ 35) ph.n_pool hpBnd (by decide) (by decide) with
    ⟨hlE, hlBnd⟩
  let lOff := Wire.align8 (pOff + ph.n_pool.toNat * 4)
  let aOff := lOff + 8 * ph.n_lit.toNat
  have h8lit : 8 * ph.n_lit.toNat < 8 * 2 ^ 32 :=
    Nat.mul_lt_mul_of_pos_left ph.n_lit.isLt (by decide)
  have haBnd : aOff < 2 ^ 39 := Nat.lt_of_lt_of_le (Nat.add_lt_add hlBnd h8lit) (by decide)
  have haE : BitVec.ofNat 64 lOff + (BitVec.setWidth 64 ph.n_lit <<< (3 : Nat)) =
      BitVec.ofNat 64 aOff := by
    rw [show BitVec.setWidth 64 ph.n_lit <<< (3 : Nat) = BitVec.setWidth 64 ph.n_lit <<< 3#64 from
      (BitVec.shiftLeft_eq' (x := BitVec.setWidth 64 ph.n_lit) (y := 3#64)).symm, bv32_sw64_shl3_eq]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, bv64_ofNat_toNat_of_lt (Nat.lt_trans hlBnd (by decide)),
      bv64_ofNat_toNat_of_lt (Nat.lt_trans h8lit (by decide)),
      bv64_ofNat_toNat_of_lt (Nat.lt_trans haBnd (by decide)),
      Nat.mod_eq_of_lt (Nat.lt_trans haBnd (by decide))]
  rcases bv64_align8_step (b := 2 ^ 39 + 2 ^ 35) ph.n_asserts haBnd (by decide) (by decide) with
    ⟨hlmE, hlmBnd⟩
  rcases bv64_align8_step (b := 2 ^ 39 + 2 ^ 36) ph.n_lemmas hlmBnd (by decide) (by decide) with
    ⟨hdE, hdBnd⟩
  rcases bv64_align8_step (b := 2 ^ 40) ph.n_dt hdBnd (by decide) (by decide) with ⟨htE, htBnd⟩
  refine ⟨hpE, ?_, ?_, ?_, ?_, ?_, htBnd⟩
  · rw [hpE]; exact hlE
  · rw [hpE, hlE]; exact haE
  · rw [hpE, hlE, haE]; exact hlmE
  · rw [hpE, hlE, haE, hlmE]; exact hdE
  · rw [hpE, hlE, haE, hlmE, hdE]; exact htE

public theorem cpc_prob_dt_off_wp (Γ : Env) :
    ∀ xs m Q X, cpcProbDtOffSpec xs m Q X → Func.wp Γ cpc_prob_dt_off_body xs m Q X := by
  rintro ⟨in0Ptr, ⟨⟩⟩ m Q X ⟨mode, in0, R, hpfm, hfit, hm, hQ⟩
  have hmPh := bytes_focus_probHdr hpfm.1.1 (len_le_u64_of_fit hfit) hm
  let ph := probHdrAt in0
  have hoffs := probHdr_all_offs_mode ph
  dsimp only [Func.wp, cpc_prob_dt_off_body]
  fsteps_straight; refine ld_ph_off 8 hmPh ph.slice_n_sorts ?_ (by decide)
  fsteps_straight; refine ld_ph_off 12 hmPh ph.slice_n_syms ?_ (by decide)
  fsteps_straight; refine ld_ph_off 16 hmPh ph.slice_n_nodes ?_ (by decide)
  fsteps_straight; refine ld_ph_off 20 hmPh ph.slice_n_pool ?_ (by decide)
  fsteps_straight; refine ld_ph_off 24 hmPh ph.slice_n_lit ?_ (by decide)
  fsteps_straight; refine ld_ph_off 28 hmPh ph.slice_n_asserts ?_ (by decide)
  fsteps_straight; refine ld_ph_off 32 hmPh ph.slice_n_lemmas ?_ (by decide)
  fsteps_straight
  dsimp only [Val, i64, i32]
  simp only [show (OfNat.ofNat 7 : BitVec 64) = 7#64 from rfl,
    show (OfNat.ofNat 64 : BitVec 64) = 64#64 from rfl]
  rw [hoffs.2.2.2.2.1]; exact hQ

/-! ## 2. `cpc_prob_hdr_ok_mode` -/

private theorem probHdr_section_bounds_mode (ph : CpcProbHdr) :
    let lay := ph.toWire.layout
    lay.poolOff % 8 = 0 ∧ Wire.align8 (lay.poolOff + 4 * ph.n_pool.toNat) ≤ lay.totalBytes ∧
    lay.assertOff % 8 = 0 ∧ Wire.align8 (lay.assertOff + 4 * ph.n_asserts.toNat) ≤ lay.totalBytes ∧
    lay.lemmaOff % 8 = 0 ∧ Wire.align8 (lay.lemmaOff + 4 * ph.n_lemmas.toNat) ≤ lay.totalBytes ∧
    lay.dtOff % 8 = 0 ∧ Wire.align8 (lay.dtOff + 4 * ph.n_dt.toNat) = lay.totalBytes := by
  dsimp only [ProbHeader.layout, CpcProbHdr.toWire, probHeaderBytes, recordBytes]
  simp only [UInt32.toNat_ofBitVec, Nat.mul_comm _ 4]
  have hstep (a b : Nat) : a ≤ Wire.align8 (a + b) :=
    Nat.le_trans (Nat.le_add_right a b) (Wire.align8_ge _)
  exact ⟨Wire.align8_mod _,
    Nat.le_trans (hstep _ _) (Nat.le_trans (hstep _ _) (Nat.le_trans (hstep _ _) (hstep _ _))),
    Wire.align8_mod _, Nat.le_trans (hstep _ _) (hstep _ _),
    Wire.align8_mod _, hstep _ _, Wire.align8_mod _, trivial⟩

private theorem secOff_div4_mul4 {secOff : Nat} (hm8 : secOff % 8 = 0) :
    4 * (secOff / 4) = secOff :=
  mul4_div4 (mod4_of_mod8 hm8)

private theorem pad_u32_in_bounds {secOff cnt total len : Nat}
    (hm8 : secOff % 8 = 0) (hle : Wire.align8 (secOff + 4 * cnt) ≤ total)
    (htot : total ≤ len) (hodd : cnt % 2 = 1) :
    4 * (secOff / 4 + cnt) + 4 ≤ len := by
  rw [Nat.mul_add, secOff_div4_mul4 hm8]
  have hs := Nat.div_add_mod secOff 8; rw [hm8, Nat.add_zero] at hs
  have hc := Nat.div_add_mod cnt 2; rw [hodd] at hc
  have heq : secOff + 4 * cnt = 8 * (secOff / 8 + cnt / 2) + 4 := by
    conv => lhs; rw [← hs, ← hc]
    rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.add_assoc, ← Nat.mul_add]
  have hal : Wire.align8 (secOff + 4 * cnt) = secOff + 4 * cnt + 4 := by
    rw [heq]; dsimp only [Wire.align8]
    rw [Nat.add_assoc, show 4 + 7 = 3 + 8 from rfl, ← Nat.add_assoc, Nat.add_comm _ 3,
      Nat.add_assoc, ← Nat.mul_succ, Nat.add_mul_div_left 3 _ (by decide),
      show 3 / 8 = 0 from rfl, Nat.zero_add, Nat.mul_comm, Nat.mul_succ]
  rw [← hal]; exact Nat.le_trans hle htot

private theorem ptr_add_lt_u64_of_le_sub {ptr len : BitVec 64}
    (h : len.toNat ≤ (0xFFFFFFFFFFFFFFFF#64 - ptr).toNat) :
    ptr.toNat + len.toNat < 2 ^ 64 := by
  have hle : ptr.toNat ≤ (0xFFFFFFFFFFFFFFFF#64 : BitVec 64).toNat :=
    Nat.le_sub_one_of_lt ptr.isLt
  have hsub : (0xFFFFFFFFFFFFFFFF#64 - ptr).toNat = 2 ^ 64 - 1 - ptr.toNat := by
    rw [BitVec.toNat_sub_of_le (BitVec.le_def.mpr hle)]; rfl
  rw [hsub] at h; rw [Nat.add_comm]
  exact Nat.lt_of_le_of_lt
    (Nat.add_le_of_le_sub (c := 2 ^ 64 - 1) (Nat.le_sub_one_of_lt ptr.isLt) h) (by decide)

private theorem wp_odd_pad_check {Γ : Env} {Q : Post [i64]} {X : XPost} {m : Mem 64}
    {in0Ptr secE : Val i64} {in0 : List UInt8} {ph : CpcProbHdr} {R Rph : Mem 64 → Prop}
    {off secOff : Nat} {cnt : BitVec 32} {J : Cont []}
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec)
    (hmPh : (bytes in0Ptr ph.toBytes ⋆ Rph) m) (hm : (bytes in0Ptr in0 ⋆ R) m)
    (herr0 : Q (0#64, ()) m) (hfit : in0Ptr.toNat + in0.length < 2 ^ 64) (hb : off + 4 ≤ 64)
    (hs : (ph.toBytes.drop off).take 4 = Int.toBytes 4 cnt.toInt)
    (hsecE : secE = BitVec.ofNat 64 secOff) (hm8 : secOff % 8 = 0)
    (hsecLe : Wire.align8 (secOff + 4 * cnt.toNat) ≤ in0.length)
    (hJ : (cnt.toNat % 2 = 1 → u32AtBytes in0 (secOff / 4 + cnt.toNat) = 0) → J () m) :
    wp Γ Q X
      (.let_ { sig := [i64, i64], code := .add i64,
               args := (.var in0Ptr, .imm (BitVec.ofNat 64 off), ()) } fun p =>
       .load i32 (.var p.1) fun ld =>
       .let_ { sig := [i32, i32], code := .and i32, args := (.var ld, .imm 1, ()) } fun p =>
       .let_ { sig := [i32, i32], code := .cmp .ne i32 .bool (by decide),
               args := (.var p.1, .imm 0, ()) } fun p =>
       .jnz (.var p.1)
         (.let_ { sig := [i64, i64], code := .add i64, args := (.var in0Ptr, .var secE, ()) }
           fun p =>
          .let_ { sig := [i64, i64], code := .add i64,
                  args := (.var in0Ptr, .imm (BitVec.ofNat 64 off), ()) } fun p_1 =>
          .load i32 (.var p_1.1) fun ld =>
          .let_ { sig := [i32], code := .zext 32 64, args := (.var ld, ()) } fun p_2 =>
          .call (as := [i64, i64]) (bs := [i32]) "cpc_rd_u32" (.var p.1, .var p_2.1, ()) fun p =>
          .let_ { sig := [i32, i32], code := .cmp .ne i32 .bool (by decide),
                  args := (.var p.1, .imm 0, ()) } fun p =>
          .jnz (.var p.1) (.ret (.imm 0, ())) (.jump J ()))
         (.jump J ())) m := by
  fsteps_straight; refine ld_ph_off off hmPh hs ?_ hb
  fguard_split hoddB hevenB
  · have hodd := bv32_odd_of_and1 hoddB
    fsteps_straight; refine ld_ph_off off hmPh hs ?_ hb; fsteps_straight
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hRd32
    refine ⟨in0Ptr, in0, secOff / 4, R,
      congrArg (in0Ptr + ·) (hsecE.trans (congrArg (BitVec.ofNat 64) (secOff_div4_mul4 hm8).symm)),
      hfit, pad_u32_in_bounds hm8 hsecLe (Nat.le_refl _) hodd, hm, ?_⟩
    fguard_ok herr0 => hz; fsteps_straight
    exact hJ fun _ => by
      have hnat := congrArg BitVec.toNat hz
      rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (u32AtBytes_lt _ _)] at hnat
  · have heven := bv32_even_of_and1 hevenB
    fsteps_straight; exact hJ fun hodd => absurd (heven.symm.trans hodd) (by decide)

public theorem cpc_prob_hdr_ok_mode_wp (Γ : Env)
    (hRd32 : Γ.Has "cpc_rd_u32" cpcRdU32Spec) :
    ∀ xs m Q X, cpcProbHdrOkModeSpec xs m Q X →
      Func.wp Γ cpc_prob_hdr_ok_mode_body xs m Q X := by
  rintro ⟨in0Ptr, in0Len, mode, ⟨⟩⟩ m Q X ⟨in0, R, hin0Len, hm, hQ⟩
  have herr0 : Q (0#64, ()) m :=
    hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  dsimp only [Func.wp, cpc_prob_hdr_ok_mode_body]
  fguard_ok herr0 => hge64B
  fguard_ok herr0 => hfitB
  have hge64 : 64 ≤ in0.length := hin0Len ▸ hge64B
  have hfit : in0Ptr.toNat + in0.length < 2 ^ 64 := hin0Len ▸ ptr_add_lt_u64_of_le_sub hfitB
  clear hge64B hfitB
  have hmPh0 := bytes_focus_probHdr hge64 (len_le_u64_of_fit hfit) hm
  generalize hphEq : probHdrAt in0 = ph at hmPh0
  have hmPh := hmPh0; clear hmPh0
  have hhm : CtxBox ((bytes in0Ptr in0 ⋆ R) m) := hm
  have hhQ : CtxBox (∀ r : BitVec 64, (r = 0#64 ∨ r = 1#64) →
    (r = 1#64 → in0Ptr.toNat + in0.length < 2 ^ 64 ∧ RawProbFramedMode mode in0) →
    Q (r, ()) m) := hQ
  clear hm hQ
  fsteps_straight; refine ld_ph_0 ph hmPh ?_; fguard_ok herr0 => hmagic
  fsteps_straight; refine ld_ph_off 4 hmPh ph.slice_version ?_ (by decide); fguard_ok herr0 => hver
  -- Join 1: `if ((mode_flags & 8) != 0 && ph->rom_bytes != 0) return 0;`
  fsteps_straight
  refine wp_join0_same (modeRequireNoRom mode = true → ph.toWire.romBytes = 0)
    (fun _ hnoRom => ?_) (fun _ hJ1 => ?_)
  · -- Join 2: `if ((mode_flags & 2) == 0 && ph->n_dt != 0) return 0;`
    fsteps_straight
    refine wp_join0_same (modeAllowDtQuant mode = false → ph.toWire.nDt = 0)
      (fun _ hnoDt => ?_) (fun _ hJ2 => ?_)
    · -- reserved0..3 & n_sorts/n_syms/n_nodes < CPC_NONE_ID
      fsteps_straight; refine ld_ph_off 48 hmPh ph.slice_reserved0 ?_ (by decide)
      fguard_ok herr0 => hr0; fsteps_straight
      refine ld_ph_off 52 hmPh ph.slice_reserved1 ?_ (by decide); fguard_ok herr0 => hr1
      fsteps_straight; refine ld_ph_off 56 hmPh ph.slice_reserved2 ?_ (by decide)
      fguard_ok herr0 => hr2; fsteps_straight
      refine ld_ph_off 60 hmPh ph.slice_reserved3 ?_ (by decide); fguard_ok herr0 => hr3
      fsteps_straight; refine ld_ph_off 8 hmPh ph.slice_n_sorts ?_ (by decide)
      fguard_ok herr0 => hnsLt; fsteps_straight
      refine ld_ph_off 12 hmPh ph.slice_n_syms ?_ (by decide); fguard_ok herr0 => hnyLt
      fsteps_straight; refine ld_ph_off 16 hmPh ph.slice_n_nodes ?_ (by decide)
      fguard_ok herr0 => hnnLt
      -- Load 8 count fields + prob_bytes
      fsteps_straight; refine ld_ph_off 8 hmPh ph.slice_n_sorts ?_ (by decide)
      fsteps_straight; refine ld_ph_off 12 hmPh ph.slice_n_syms ?_ (by decide)
      fsteps_straight; refine ld_ph_off 16 hmPh ph.slice_n_nodes ?_ (by decide)
      fsteps_straight; refine ld_ph_off 20 hmPh ph.slice_n_pool ?_ (by decide)
      fsteps_straight; refine ld_ph_off 24 hmPh ph.slice_n_lit ?_ (by decide)
      fsteps_straight; refine ld_ph_off 28 hmPh ph.slice_n_asserts ?_ (by decide)
      fsteps_straight; refine ld_ph_off 32 hmPh ph.slice_n_lemmas ?_ (by decide)
      fsteps_straight; refine ld_ph_off 36 hmPh ph.slice_n_dt ?_ (by decide)
      fsteps_straight; refine ld_ph_off 40 hmPh ph.slice_prob_bytes ?_ (by decide)
      fsteps_straight
      have hoffs := probHdr_all_offs_mode ph; have hsecB := probHdr_section_bounds_mode ph
      dsimp only at hoffs hsecB
      generalize hlayEq : ph.toWire.layout = lay at hoffs hsecB
      rcases hoffs with ⟨hpoolE, _, hassertE, hlemmaE, hdtE, htotE, htotLt⟩
      rcases hsecB with ⟨hpm8, hpLe, ham8, haLe, hlm8, hlmLe, hdm8, hdEq⟩
      fguard_ok herr0 => hpbEq; fsteps_straight
      refine ld_ph_off 44 hmPh ph.slice_rom_bytes ?_ (by decide); fguard_ok herr0 => htotEq
      have htotLt64 : lay.totalBytes < 2 ^ 64 := Nat.lt_trans htotLt (by decide)
      have hpbNat : ph.toWire.probBytes.toNat = lay.totalBytes := by
        have h1 := congrArg BitVec.toNat (htotE.symm.trans hpbEq)
        rw [bv64_ofNat_toNat_of_lt htotLt64, bv32_setWidth64_toNat] at h1; exact h1.symm
      have htotIn0 : lay.totalBytes + ph.toWire.romBytes.toNat = in0.length := by
        have h1 := congrArg BitVec.toNat
          ((congrArg (· + BitVec.setWidth 64 ph.rom_bytes) htotE.symm).trans htotEq)
        rw [hin0Len, bv64_add_toNat (by
          rw [bv64_ofNat_toNat_of_lt htotLt64, bv32_setWidth64_toNat]
          exact Nat.lt_of_lt_of_le (Nat.add_lt_add htotLt ph.rom_bytes.isLt) (by decide)),
          bv64_ofNat_toNat_of_lt htotLt64, bv32_setWidth64_toNat] at h1; exact h1
      have hhv : ph.toWire.headerValid = true := by
        unfold ProbHeader.headerValid CpcProbHdr.toWire probMagic formatVersion
        simp only [Bool.and_eq_true, beq_iff_eq]
        exact ⟨⟨⟨⟨⟨congrArg UInt32.ofBitVec hmagic, congrArg UInt32.ofBitVec hver⟩,
          congrArg UInt32.ofBitVec hr0⟩, congrArg UInt32.ofBitVec hr1⟩,
          congrArg UInt32.ofBitVec hr2⟩, congrArg UInt32.ofBitVec hr3⟩
      have htotLeIn0 : lay.totalBytes ≤ in0.length := htotIn0 ▸ Nat.le_add_right _ _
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
            · fsteps_straight
              exact hhQ.elim 1#64 (Or.inr rfl) (fun _ => by
                refine ⟨hfit, ?_, ?_, ?_⟩
                · unfold RawProbFramed; dsimp only; rw [hphEq, hlayEq]
                  exact ⟨hge64, hhv, hpadD, hnsLt, hnyLt, hnnLt, hpbNat, htotIn0,
                    hpadP, hpadA, hpadL⟩
                · rw [hphEq]; exact hnoRom
                · rw [hphEq]; exact hnoDt)
            · exact wp_odd_pad_check hRd32 hmPh hhm.elim herr0 hfit (by decide)
                ph.slice_n_dt hdtE hdm8 (Nat.le_trans hdLe htotLeIn0) hJd
          · exact wp_odd_pad_check hRd32 hmPh hhm.elim herr0 hfit (by decide)
              ph.slice_n_lemmas hlemmaE hlm8 (Nat.le_trans hlmLe htotLeIn0) hJl
        · exact wp_odd_pad_check hRd32 hmPh hhm.elim herr0 hfit (by decide)
            ph.slice_n_asserts hassertE ham8 (Nat.le_trans haLe htotLeIn0) hJa
      · exact wp_odd_pad_check hRd32 hmPh hhm.elim herr0 hfit (by decide)
          ph.slice_n_pool hpoolE hpm8 (Nat.le_trans hpLe htotLeIn0) hJp
    · -- Entry of Join 2 (`ALLOW_DT_QUANT`)
      fguard_split _ hallowDt
      · fsteps_straight; refine ld_ph_off 36 hmPh ph.slice_n_dt ?_ (by decide)
        fguard_ok herr0 => hdt0
        fsteps_straight; exact hJ2 fun _ => congrArg UInt32.ofBitVec hdt0
      · have hallow : modeAllowDtQuant mode = true := bne_iff_ne.mpr hallowDt
        fsteps_straight; exact hJ2 fun hf => absurd hallow (by rw [hf]; decide)
  · -- Entry of Join 1 (`REQUIRE_NO_ROM`)
    fguard_split _ hallowRom
    · fsteps_straight; refine ld_ph_off 44 hmPh ph.slice_rom_bytes ?_ (by decide)
      fguard_ok herr0 => hrom0
      fsteps_straight; exact hJ1 fun _ => congrArg UInt32.ofBitVec hrom0
    · have hno : modeRequireNoRom mode = false := bne_eq_false_iff_eq.mpr hallowRom
      fsteps_straight; exact hJ1 fun ht => absurd ht (by rw [hno]; decide)

/-! ## 3. Mode-Parameterized Sort & Symbol Table WP Proofs -/

public theorem cpc_check_one_sort_mode_wp (Γ : Env) :
    ∀ xs m Q X, cpcCheckOneSortModeSpec xs m Q X →
      Func.wp Γ cpc_check_one_sort_mode_body xs m Q X := by
  rintro ⟨sortBase, idx, baseId, mode, ⟨⟩⟩ m Q X
    ⟨base, bs, sortOff, R, hsb, hfit, hlen, hbid, hm, hQ⟩
  subst hsb
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hmSr := bytes_focus_sortRec (off := sortOff + 16 * idx.toNat) hlen
    (len_le_u64_of_fit hfit) hm
  clear hm
  let sr := sortRecAt bs (sortOff + 16 * idx.toNat)
  dsimp only [Func.wp, cpc_check_one_sort_mode_body]
  fsteps_straight; refine ld_rec16_0 hmSr sr.toBytes_length sr.slice_self_id ?_
  fguard_ok herr0 => hselfEq
  have hselfNat : sr.self_id.toNat = baseId.toNat + idx.toNat := by
    rw [hselfEq, BitVec.toNat_add, Nat.mod_eq_of_lt hbid]
  fsteps_straight; refine ld_rec16_off 4 hmSr sr.toBytes_length sr.slice_kind ?_ (by decide)
  fsteps_straight; refine ld_rec16_off 8 hmSr sr.toBytes_length sr.slice_a ?_ (by decide)
  fguard_split hk4 _
  · refine wp_ret_join (fun _ hJT => by
      fguard_split hsub _
      · fsteps_straight; refine ld_rec16_0 hmSr sr.toBytes_length sr.slice_self_id ?_
        fguard_split haLt _
        · fsteps_straight; refine ld_rec16_off 12 hmSr sr.toBytes_length sr.slice_b ?_ (by decide)
          fsteps_straight; refine ld_rec16_0 hmSr sr.toBytes_length sr.slice_self_id ?_
          fguard_split hbLt _
          · fsteps_straight
            refine hJT 1#64 (hQ 1#64 (Or.inr rfl) (fun _ => ?_))
            have hsubT : modeAllowSubExt mode = true := bne_iff_ne.mpr hsub
            unfold RawOneSortOkMode; simp only [hsubT, ↓reduceIte]
            exact ⟨hselfNat, Or.inr ⟨hk4, hselfNat ▸ haLt, hselfNat ▸ hbLt⟩⟩
          · fsteps_straight; exact hJT 0#64 herr0
        · fsteps_straight; exact hJT 0#64 herr0
      · fsteps_straight; exact hJT 0#64 herr0)
  · fsteps_straight; refine ld_rec16_off 12 hmSr sr.toBytes_length sr.slice_b ?_ (by decide)
    fguard_ok herr0 => hb0
    have hwrap :
        ((sr.kind = 0#32 ∧ sr.a = 0#32) ∨ (sr.kind = 1#32 ∧ sr.a = 0#32) ∨
         (sr.kind = 2#32 ∧ modeAllowReal mode = true ∧ sr.a = 0#32) ∨
         (sr.kind = 3#32 ∧ 1 ≤ sr.a.toNat ∧ sr.a.toNat < maxBvWidth) ∨
         sr.kind = 5#32 ∨ (sr.kind = 9#32 ∧ modeAllowDtQuant mode = true)) →
        Q (1#64, ()) m := fun hnonArr => hQ 1#64 (Or.inr rfl) (fun _ => by
      unfold RawOneSortOkMode; cases modeAllowSubExt mode
      · exact ⟨hselfNat, hb0, hnonArr⟩
      · exact ⟨hselfNat, Or.inl ⟨hb0, hnonArr⟩⟩)
    refine wp_join0_same (sr.kind = 0#32 ∨ sr.kind = 1#32)
      (fun _ hk01 => by
        refine wp_ret_join (fun _ hJT => by
          fguard_split ha0 _
          · fsteps_straight
            exact hJT 1#64 (hwrap (hk01.elim (fun h => Or.inl ⟨h, ha0⟩)
              (fun h => Or.inr (Or.inl ⟨h, ha0⟩))))
          · fsteps_straight; exact hJT 0#64 herr0))
      (fun _ hJ01 => by
        fguard_split hk0 => exact hJ01 (Or.inl hk0)
        fguard_split hk1 => exact hJ01 (Or.inr hk1)
        fguard_split hk2 _
        · refine wp_ret_join (fun _ hJT => by
            fguard_split hreal _
            · fguard_split ha0 _
              · fsteps_straight
                exact hJT 1#64 (hwrap (Or.inr (Or.inr (Or.inl ⟨hk2, bne_iff_ne.mpr hreal, ha0⟩))))
              · fsteps_straight; exact hJT 0#64 herr0
            · fsteps_straight; exact hJT 0#64 herr0)
        · fguard_split hk3 _
          · refine wp_ret_join (fun _ hJT => by
              fguard_split hge1 _
              · fguard_split hltMax _
                · fsteps_straight
                  exact hJT 1#64 (hwrap (Or.inr (Or.inr (Or.inr (Or.inl ⟨hk3, hge1, hltMax⟩)))))
                · fsteps_straight; exact hJT 0#64 herr0
              · fsteps_straight; exact hJT 0#64 herr0)
          · fguard_split hk5 => exact hwrap (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hk5)))))
            fguard_split hk9 _
            · refine wp_ret_join (fun _ hJT => by
                fguard_split hdt _
                · fsteps_straight
                  exact hJT 1#64 (hwrap (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
                    ⟨hk9, bne_iff_ne.mpr hdt⟩))))))
                · fsteps_straight; exact hJT 0#64 herr0)
            · fsteps_straight; exact herr0)

public theorem cpc_check_sort_table_mode_wp (Γ : Env)
    (hOne : Γ.Has "cpc_check_one_sort_mode" cpcCheckOneSortModeSpec) :
    ∀ xs m Q X, cpcCheckSortTableModeSpec xs m Q X →
      Func.wp Γ cpc_check_sort_table_mode_body xs m Q X := by
  rintro ⟨sortBase, count, baseId, mode, ⟨⟩⟩ m Q X
    ⟨base, bs, sortOff, R, hsb, hfit, hlen, hbid, hm, hQ⟩
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  have hbid32 : baseId.toNat + count.toNat < 2 ^ 32 := by
    simpa [noneId] using Nat.lt_trans hbid (by decide)
  dsimp only [Func.wp, cpc_check_sort_table_mode_body]
  refine wp_loop_inv (ts := [i32])
    (fun st mL =>
      mL = m ∧ st.1.toNat ≤ count.toNat ∧
      ∀ k < st.1.toNat, RawOneSortOkMode mode (sortRecAt bs (sortOff + 16 * k)) (baseId.toNat + k))
    (fun st _ => count.toNat - st.1.toNat)
    (fun J hJ => by
      fsteps_straight
      exact hJ (0#32, ()) m ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
    (fun J st mL hInv ih => ?_)
  rcases st with ⟨i, ⟨⟩⟩; rcases hInv with ⟨rfl, hle, hpre⟩
  fguard_split hlt hge
  · fsteps_straight
    apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hOne
    refine ⟨base, bs, sortOff, R, hsb, hfit, rec16_off_le hlen hlt,
      Nat.lt_trans (Nat.add_lt_add_left hlt _) hbid32, hm, fun r hr01 hrOk => ?_⟩
    fguard_ok herr0 => hrNe
    have hiOk := hrOk (hr01.resolve_left hrNe)
    have hsucc := bv32_add1_toNat hlt
    fsteps_straight
    refine ih (i + 1#32, ()) mL (by dsimp only; rw [hsucc]; exact Nat.sub_succ_lt_self _ _ hlt)
      ⟨rfl, hsucc ▸ hlt, fun k hk => ?_⟩
    rw [hsucc] at hk
    by_cases hki : k < i.toNat
    · exact hpre k hki
    · exact (Nat.le_antisymm (Nat.le_of_lt_succ hk) (Nat.le_of_not_lt hki)) ▸ hiOk
  · have heq : i.toNat = count.toNat := Nat.le_antisymm hle hge
    fsteps_straight
    exact hQ 1#64 (Or.inr rfl) (fun _ k hk => hpre k (heq ▸ hk))

public theorem cpc_check_sym_kind_mode_wp (Γ : Env) :
    ∀ xs m Q X, cpcCheckSymKindModeSpec xs m Q X →
      Func.wp Γ cpc_check_sym_kind_mode_body xs m Q X := by
  rintro ⟨ka, mode, ⟨⟩⟩ m Q X hQ
  have herr0 : Q (0#64, ()) m := hQ 0#64 (Or.inl rfl) (fun h => absurd h (by decide))
  dsimp only [Func.wp, cpc_check_sym_kind_mode_body]
  fsteps_straight
  fguard_split hfun => exact hQ 1#64 (Or.inr rfl) (fun _ => Or.inl hfun)
  fguard_split hvar _
  · refine wp_ret_join (fun _ hJT => by
      fguard_split har0 _
      · fsteps_straight
        exact hJT 1#64 (hQ 1#64 (Or.inr rfl) (fun _ => Or.inr (Or.inl ⟨hvar, har0⟩)))
      · fsteps_straight; exact hJT 0#64 herr0)
  · refine wp_join0_same ((ka &&& 0xFF#32) = 2#32 ∨ (ka &&& 0xFF#32) = 3#32)
      (fun _ hcs => by
        refine wp_ret_join (fun _ hJT => by
          fguard_split hdt _
          · fsteps_straight
            exact hJT 1#64 (hQ 1#64 (Or.inr rfl)
              (fun _ => Or.inr (Or.inr ⟨hcs, bne_iff_ne.mpr hdt⟩)))
          · fsteps_straight; exact hJT 0#64 herr0))
      (fun _ hJ => by
        fguard_split h2 => exact hJ (Or.inl h2)
        fguard_split h3 => exact hJ (Or.inr h3)
        fsteps_straight; exact herr0)

private theorem prob_sym_pool_bounds {in0 : List UInt8} (hpf : RawProbFramed in0) :
    let ph := (probHdrAt in0).toWire
    ph.layout.symOff + 16 * ph.nSyms.toNat ≤ in0.length ∧
    ph.layout.poolOff + 4 * ph.nPool.toNat ≤ in0.length := by
  dsimp only; have hpb := probLayout_bounds hpf; dsimp only at hpb
  generalize (probHdrAt in0).toWire.layout = lay at hpb ⊢
  generalize (probHdrAt in0).toWire.nSyms.toNat = nY at hpb ⊢
  generalize (probHdrAt in0).toWire.nPool.toNat = nP at hpb ⊢
  have hpoolB : lay.poolOff + 4 * nP ≤ in0.length :=
    Nat.le_trans hpb.2.2.2.2.2.1 (Nat.le_trans (hpb.2.2.2.2.2.2.2.1 ▸ Nat.le_add_right _ _)
      (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hpb.2.2.2.2.2.2.2.2.2.1)
        (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hpb.2.2.2.2.2.2.2.2.2.2.2.2.1)
          hpb.2.2.2.2.2.2.2.2.2.2.2.2.2.2)))
  have hsymLeP : lay.symOff + 16 * nY ≤ lay.poolOff := by
    rw [hpb.2.1, hpb.2.2.2.1, Nat.add_assoc, ← Nat.mul_add]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 16 (Nat.le_add_right _ _)) 64
  exact ⟨Nat.le_trans hsymLeP (Nat.le_trans (Nat.le_add_right _ _) hpoolB), hpoolB⟩

private theorem cert_sym_pool_bounds {cert : List UInt8} (hcf : RawCertFramed cert) :
    let ch := (certHdrAt cert).toWire
    ch.layout.symXOff + 16 * ch.nSymsX.toNat ≤ cert.length ∧
    ch.layout.poolXOff + 4 * ch.nPoolX.toNat ≤ cert.length := by
  dsimp only; have hcb := certLayout_bounds hcf; dsimp only at hcb
  generalize (certHdrAt cert).toWire.layout = lay at hcb ⊢
  generalize (certHdrAt cert).toWire.nSymsX.toNat = nY at hcb ⊢
  generalize (certHdrAt cert).toWire.nPoolX.toNat = nP at hcb ⊢
  have hpoolB : lay.poolXOff + 4 * nP ≤ cert.length :=
    hcb.2.2.2.2.2.2.2.2.2.2.2.2.2 ▸ Nat.le_trans hcb.2.2.2.2.2.1
      (Nat.le_trans (hcb.2.2.2.2.2.2.2.1 ▸ Nat.le_add_right _ _)
        (Nat.le_trans (Nat.le_trans (Nat.le_add_right _ _) hcb.2.2.2.2.2.2.2.2.2.1)
          (Nat.le_trans (Nat.le_add_right _ _) hcb.2.2.2.2.2.2.2.2.2.2.2.1)))
  have hsymLeP : lay.symXOff + 16 * nY ≤ lay.poolXOff := by
    rw [hcb.2.1, hcb.2.2.2.1, Nat.add_assoc, ← Nat.mul_add]
    exact Nat.add_le_add_left (Nat.mul_le_mul_left 16 (Nat.le_add_right _ _)) 64
  exact ⟨Nat.le_trans hsymLeP (Nat.le_trans (Nat.le_add_right _ _) hpoolB), hpoolB⟩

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
  have hmPh := bytes_focus_probHdr hpf.1 (len_le_u64_of_fit hin0Fit) (cpcBufs_in0 hm)
  dsimp only [Func.wp, cpc_check_sym_table_mode_body]
  fsteps_straight; refine ld_ph_off 8 hmPh ph.slice_n_sorts ?_ (by decide)
  fsteps_straight; refine ld_ph_off 12 hmPh ph.slice_n_syms ?_ (by decide)
  fsteps_straight; refine ld_ph_off 8 hmPh ph.slice_n_sorts ?_ (by decide)
  fsteps_straight
  apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPoolBase
  have hisCertBne : (isCertW != 0#32) = decide (isCertW ≠ 0#32) := by
    by_cases h : isCertW = 0#32 <;> simp [h]
  refine ⟨isCertW != 0#32, in0, cert, R, by rw [hisCertBne]; exact hdagm.1,
    by rw [hisCertBne]; simp, by rw [hisCertBne]; exact hm, ?_⟩
  fsteps_straight; refine ld_ph_off 20 hmPh ph.slice_n_pool ?_ (by decide)
  fsteps_straight
  -- Branch on `is_cert != 0` via `wp_join_state` indexed by `b : Bool`
  let bsBuf (b : Bool) : List UInt8 := if b then cert else in0
  let basePtr (b : Bool) : BitVec 64 := if b then certPtr else in0Ptr
  let symOff (b : Bool) : Nat :=
    if b then (certHdrAt cert).toWire.layout.symXOff else ph.toWire.layout.symOff
  let poolOff (b : Bool) : Nat :=
    if b then (certHdrAt cert).toWire.layout.poolXOff else ph.toWire.layout.poolOff
  let cntW (b : Bool) : BitVec 32 := if b then (certHdrAt cert).n_syms_x else ph.n_syms
  let baseIdW (b : Bool) : BitVec 32 := if b then ph.n_syms else 0#32
  let sortBndW (b : Bool) : BitVec 32 :=
    if b then ph.n_sorts + (certHdrAt cert).n_sorts_x else ph.n_sorts
  let nPoolW (b : Bool) : BitVec 32 := if b then (certHdrAt cert).n_pool_x else ph.n_pool
  refine wp_join_state (ts := [i64, i32, i32, i32, i32])
    (fun b : Bool =>
      (basePtr b + BitVec.ofNat 64 (symOff b), cntW b, baseIdW b, sortBndW b, nPoolW b, ()))
    (fun b m' => m' = m ∧ b = decide (isCertW ≠ 0#32) ∧
      (basePtr b).toNat + (bsBuf b).length < 2 ^ 64 ∧
      symOff b + 16 * (cntW b).toNat ≤ (bsBuf b).length ∧
      poolOff b % 4 = 0 ∧
      poolOff b + 4 * (nPoolW b).toNat ≤ (bsBuf b).length ∧
      (baseIdW b).toNat + (cntW b).toNat < noneId.toNat ∧
      (sortBndW b).toNat = rawSortBound b in0 cert ∧
      rawLocalPoolBase b in0Ptr certPtr in0 cert = basePtr b + BitVec.ofNat 64 (poolOff b) ∧
      ∃ Rbuf, (bytes (basePtr b) (bsBuf b) ⋆ Rbuf) m')
    (fun _ b m' hInv => ?_) (fun J hJ => ?_)
  · rcases hInv with ⟨rfl, hbEq, hbufFit, hsymBnd, hpoolMod4, hpoolBnd, hbidMax, hsbEq,
      hpoolBaseEq, Rbuf, hmBuf⟩
    have hbid32 : (baseIdW b).toNat + (cntW b).toNat < 2 ^ 32 :=
      Nat.lt_trans hbidMax (by decide : noneId.toNat < 2 ^ 32)
    dsimp only [Blocks.get]; fsteps_straight
    refine wp_loop_inv (ts := [i32])
      (fun st mL => mL = m' ∧ st.1.toNat ≤ (cntW b).toNat ∧
        ∀ k < st.1.toNat, RawOneSymOkMode mode (bsBuf b) (poolOff b / 4) (nPoolW b).toNat
          (sortBndW b).toNat ((baseIdW b).toNat + k) (symRecAt (bsBuf b) (symOff b + 16 * k)))
      (fun st _ => (cntW b).toNat - st.1.toNat)
      (fun J hJ0 => by
        fsteps_straight
        exact hJ0 (0#32, ()) m' ⟨rfl, Nat.zero_le _, fun _ hk => absurd hk (Nat.not_lt_zero _)⟩)
      (fun J st mL hInv ih => ?_)
    rcases st with ⟨i, ⟨⟩⟩; rcases hInv with ⟨rfl, hle, hpre⟩
    fguard_split hlt hge
    · let yr := symRecAt (bsBuf b) (symOff b + 16 * i.toNat)
      have hmYr := bytes_focus_symRec (off := symOff b + 16 * i.toNat) (rec16_off_le hsymBnd hlt)
        (len_le_u64_of_fit hbufFit) hmBuf
      fsteps_straight; refine ld_rec16_0 hmYr yr.toBytes_length yr.slice_self_id ?_
      fguard_ok herr0 => hselfEq
      have hselfNat : yr.self_id.toNat = (baseIdW b).toNat + i.toNat := by
        rw [hselfEq, BitVec.toNat_add,
          Nat.mod_eq_of_lt (Nat.lt_trans (Nat.add_lt_add_left hlt _) hbid32)]
      fsteps_straight
      refine ld_rec16_off 4 hmYr yr.toBytes_length yr.slice_kind_arity ?_ (by decide)
      fsteps_straight
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hSymKind
      intro rK hrK01 hrKOk
      fguard_ok herr0 => hrKNe
      have hkindOk : RawSymKindOkMode mode yr.kind_arity := hrKOk (hrK01.resolve_left hrKNe)
      fsteps_straight
      refine ld_rec16_off 4 hmYr yr.toBytes_length yr.slice_kind_arity ?_ (by decide)
      fsteps_straight; refine ld_rec16_off 8 hmYr yr.toBytes_length yr.slice_ret_sort ?_ (by decide)
      fguard_ok herr0 => hretLt
      fsteps_straight
      refine ld_rec16_off 12 hmYr yr.toBytes_length yr.slice_arg_pool_off ?_ (by decide)
      fguard_ok herr0 => hpoolOkB
      have hargBnd : yr.arg_pool_off.toNat + (yr.kind_arity >>> 8).toNat ≤ (nPoolW b).toNat := by
        rw [bv64_add_toNat (by
          rw [bv32_setWidth64_toNat, bv32_setWidth64_toNat]
          exact Nat.lt_of_lt_of_le (Nat.add_lt_add yr.arg_pool_off.isLt (yr.kind_arity >>> 8).isLt)
            (by decide)),
          bv32_setWidth64_toNat, bv32_setWidth64_toNat, bv32_setWidth64_toNat] at hpoolOkB
        exact hpoolOkB
      fsteps_straight
      refine ld_rec16_off 12 hmYr yr.toBytes_length yr.slice_arg_pool_off ?_ (by decide)
      fsteps_straight
      have harLtNone : (yr.kind_arity >>> 8).toNat < noneId.toNat := by
        rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
        exact Nat.div_lt_of_lt_mul
          (Nat.lt_of_lt_of_le yr.kind_arity.isLt (by decide : 2 ^ 32 ≤ 2 ^ 8 * noneId.toNat))
      apply wp_call_of_spec; dsimp only [vals, Arg.val]; apply hPoolLt
      refine ⟨basePtr b, bsBuf b, poolOff b / 4, Rbuf,
        by rw [hisCertBne, ← hbEq, hpoolBaseEq, mul4_div4 hpoolMod4],
        hbufFit, Nat.le_of_lt harLtNone,
        by
          change 4 * (poolOff b / 4 + yr.arg_pool_off.toNat + (yr.kind_arity >>> 8).toNat) ≤ _
          rw [Nat.add_assoc, Nat.mul_add, mul4_div4 hpoolMod4]
          exact Nat.le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left 4 hargBnd) _) hpoolBnd,
        hmBuf, fun rP hrP01 hrPOk => ?_⟩
      fguard_ok herr0 => hrPNe
      have hpoolLtOk : RawPoolLt (bsBuf b) (poolOff b / 4 + yr.arg_pool_off.toNat)
          (yr.kind_arity >>> 8).toNat (sortBndW b).toNat := hrPOk (hrP01.resolve_left hrPNe)
      have hsucc := bv32_add1_toNat hlt
      fsteps_straight
      refine ih (i + 1#32, ()) mL (by dsimp only; rw [hsucc]; exact Nat.sub_succ_lt_self _ _ hlt)
        ⟨rfl, hsucc ▸ hlt, fun k hk => ?_⟩
      rw [hsucc] at hk
      by_cases hki : k < i.toNat
      · exact hpre k hki
      · exact (Nat.le_antisymm (Nat.le_of_lt_succ hk) (Nat.le_of_not_lt hki)) ▸
          ⟨hselfNat, hkindOk, hretLt, hargBnd, hpoolLtOk⟩
    · have heq : i.toNat = (cntW b).toNat := Nat.le_antisymm hle hge
      fsteps_straight
      apply hQ 1#64 (Or.inr rfl); intro _; dsimp only
      cases b with
      | true =>
        rw [ite_eq_left_of_eq_true _ _ (eq_true (of_decide_eq_true hbEq.symm))]
        dsimp only [bsBuf, symOff, poolOff, baseIdW, nPoolW, cntW] at hpre heq
        rw [hsbEq] at hpre; exact fun k hk => hpre k (heq.symm ▸ hk)
      | false =>
        rw [ite_eq_right_of_eq_false _ _ (eq_false (of_decide_eq_false hbEq.symm))]
        dsimp only [bsBuf, symOff, poolOff, baseIdW, nPoolW, cntW] at hpre heq
        rw [hsbEq] at hpre; exact fun k hk => hpre k (heq.symm ▸ hk)
  · -- Entry of `is_cert != 0` branch
    fguard_split hne heq0
    · have hdecT : decide (isCertW ≠ 0#32) = true := decide_eq_true hne
      simp only [hdecT, ↓reduceIte] at hcertB
      rcases hcertB with ⟨hcf, hcertFit, htotS, htotSy, _⟩
      have hcb := certLayout_bounds hcf; dsimp only at hcb
      have hcbSP := cert_sym_pool_bounds hcf; dsimp only at hcbSP
      let ch := certHdrAt cert
      have hmCert : (bytes certPtr cert ⋆ (bytes in0Ptr in0 ⋆ R)) m := by
        unfold cpcBufs at hm; simp only [hdecT, ↓reduceIte] at hm; fperm hm
      have hmCh := bytes_focus_certHdr hcf.1 (len_le_u64_of_fit hcertFit) hmCert
      fsteps_straight; refine ld_ch_off 8 hmCh ch.slice_n_sorts_x ?_ (by decide)
      fsteps_straight; refine ld_ch_off 12 hmCh ch.slice_n_syms_x ?_ (by decide)
      fsteps_straight; refine ld_ph_off 12 hmPh ph.slice_n_syms ?_ (by decide)
      fsteps_straight; refine ld_ph_off 8 hmPh ph.slice_n_sorts ?_ (by decide)
      fsteps_straight; refine ld_ch_off 8 hmCh ch.slice_n_sorts_x ?_ (by decide)
      fsteps_straight; refine ld_ch_off 20 hmCh ch.slice_n_pool_x ?_ (by decide)
      fsteps_straight
      have hsymAddr : certPtr + 64#64 + (BitVec.setWidth 64 ch.n_sorts_x <<< (4 : Nat)) =
          certPtr + BitVec.ofNat 64 (certHdrAt cert).toWire.layout.symXOff := by
        rw [hcb.2.1, cpc_bv32_idx_shl4_eq, ptr_add_ofNat_assoc]; rfl
      have htotS32 : ph.n_sorts.toNat + ch.n_sorts_x.toNat < 2 ^ 32 :=
        Nat.lt_trans htotS (by decide : noneId.toNat < 2 ^ 32)
      have hJ' := hJ true m ⟨rfl, hdecT.symm, hcertFit, hcbSP.1, hcb.2.2.2.2.1, hcbSP.2, htotSy,
        by rw [show (sortBndW true).toNat = (ph.n_sorts + ch.n_sorts_x).toNat from rfl,
          BitVec.toNat_add, Nat.mod_eq_of_lt htotS32]; rfl,
        rfl, bytes in0Ptr in0 ⋆ R, hmCert⟩
      change J (certPtr + 64#64 + (BitVec.setWidth 64 ch.n_sorts_x <<< (4 : Nat)),
        ch.n_syms_x, ph.n_syms, ph.n_sorts + ch.n_sorts_x, ch.n_pool_x, ()) m
      rw [hsymAddr]; exact hJ'
    · have hdecF : decide (isCertW ≠ 0#32) = false := decide_eq_false (fun h => h heq0)
      have hmIn0 : (bytes in0Ptr in0 ⋆ R) m := by
        unfold cpcBufs at hm; simp only [hdecF, Bool.false_eq_true, ↓reduceIte] at hm; exact hm
      have hpbSP := prob_sym_pool_bounds hpf; dsimp only at hpbSP
      fsteps_straight
      have hsymAddr : in0Ptr + 64#64 + (BitVec.setWidth 64 ph.n_sorts <<< (4 : Nat)) =
          in0Ptr + BitVec.ofNat 64 ph.toWire.layout.symOff := by
        rw [hpb.2.1, cpc_bv32_idx_shl4_eq, ptr_add_ofNat_assoc]; rfl
      have hJ' := hJ false m ⟨rfl, hdecF.symm, hin0Fit, hpbSP.1, hpb.2.2.2.2.1, hpbSP.2,
        by change 0 + ph.n_syms.toNat < _; rw [Nat.zero_add]; exact hpf.2.2.2.2.1,
        rfl, rfl, R, hmIn0⟩
      change J (in0Ptr + 64#64 + (BitVec.setWidth 64 ph.n_sorts <<< (4 : Nat)),
        ph.n_syms, 0#32, ph.n_sorts, ph.n_pool, ()) m
      rw [hsymAddr]; exact hJ'

end LeanQbe.T.Examples.Cpc.CheckCore.Proofs.Validate
