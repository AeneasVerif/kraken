/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.X509.X509
public import LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509
public import LeanQbe.T.Examples.BoringSsl.Src.Header
public import LeanQbe.T.Examples.BoringSsl.Src.Ssl.SslX509
public import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared Proof Infrastructure for `Proofs.Ssl.SslX509` (`Basic`)

FrameCalc V2.9 helpers (`0` `public section`, `<= std3`) shared across all `9` per-function
`Ssl.SslX509` WP proof leaves.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslX509

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Ssl.SslX509
open LeanQbe.T.Examples.BoringSsl.Src
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

/-! ## 1. Generic `wpRoInd` Call, Loop, Join, & Stackalloc Helpers -/

public theorem wpRoInd_call_m {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as bs rs : List Ty} {hint : InlineHint} {f : Sym} {S : Spec as bs} (hS : Γ.Has f S)
    {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} {Q : Post rs}
    {X : XPost} (hpre : S (vals args) m (fun r m' => wpRoInd ro Γ Ψ Q X (k r) m') X) :
    wpRoInd ro Γ Ψ Q X (.call f (hint := hint) args k) m :=
  ⟨_, _, hS _ _ _ _ hpre, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

public theorem wpRoInd_loop_inv {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (Inv : Tup Val ts → Mem 64 → Prop) (μ : Tup Val ts → Mem 64 → Nat)
    (hentry : ∀ J : Cont ts, (∀ xs ml, Inv xs ml → J xs ml) →
      wpRoInd ro Γ Ψ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) xs ml, Inv xs ml →
      (∀ ys ml', μ ys ml' < μ xs ml → Inv ys ml' → J ys ml') →
      wpRoInd ro Γ Ψ Q X (Blocks.get (bodies (J, ())) .here xs) ml) :
    wpRoInd ro Γ Ψ Q X (.group (sig := [ts]) bodies entry) m := by
  dsimp only [wpRoInd]; rintro ⟨J, ⟨⟩⟩ hc
  have hc1 : ∀ xs ml, wpRoInd ro Γ Ψ Q X (Blocks.get (bodies (J, ())) .here xs) ml → J xs ml := by
    generalize hb : bodies (J, ()) = bs at hc ⊢; cases bs with | cons _ _ => exact hc.1
  refine hentry J fun xs ml hi => ?_
  have hRec : ∀ n ys ml', μ ys ml' = n → Inv ys ml' → J ys ml' := fun n => by
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro ys ml' hμ hI
      exact hc1 ys ml' (hbody J ys ml' hI fun zs ml'' hlt hI' =>
        ih (μ zs ml'') (hμ ▸ hlt) zs ml'' rfl hI')
  exact hRec (μ xs ml) xs ml rfl hi

public theorem wpRoInd_join {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs ts : List Ty} {Q : Post rs} {X : XPost} {m : Mem 64}
    {b : Tup Val ts → Expr Val Cont rs}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (Inv : Tup Val ts → Mem 64 → Prop)
    (hentry : ∀ J : Cont ts, (∀ xs m', Inv xs m' → J xs m') →
      wpRoInd ro Γ Ψ Q X (entry (J, ())) m)
    (hjoin : ∀ xs m', Inv xs m' → wpRoInd ro Γ Ψ Q X (b xs) m') :
    wpRoInd ro Γ Ψ Q X (.group (fun _ => .cons b .nil) entry) m :=
  FC.Head.wpRoInd_unroll_group fun J hJ => hentry J fun xs m' hi => hJ xs m' (hjoin xs m' hi)

public theorem stackalloc_reclaim {p : BitVec 64} {sz : Nat} {P : Mem 64 → Prop} {mo : Mem 64}
    (h : (region p sz ⋆ P) mo) : ∃ m', (Eq m' ⋆ region p sz) mo ∧ P m' := by
  have h' : (P ⋆ region p sz) mo := by fperm h
  rcases sep_iff.mp h' with ⟨m1, m2, hu, hd, hP, hR⟩
  exact ⟨m1, sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hR⟩, hP⟩

public theorem eq_At_to_region_sep {p : BitVec 64} {bs : List UInt8} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hl : bs.length = n) (hm : (Eq (bs.At p) ⋆ R) m) :
    (region p n ⋆ R) m :=
  sep_mono (fun _ h => ⟨bs, hl, h.symm⟩) hm

public theorem sep_eq_m_elim {P : Mem 64 → Prop} {p : BitVec 64} {bs : List UInt8}
    {m ma : Mem 64} (hm : P m) (hall : (Eq m ⋆ bytes p bs) ma) : (P ⋆ Eq (bs.At p)) ma := by
  dsimp only [bytes] at hall; rcases sep_iff.mp hall with ⟨_, m2, hu, hd, rfl, h2⟩
  exact sep_iff.mpr ⟨m, m2, hu, hd, hm, h2⟩

/-! ## 2. `sslX509NullReserved` & Non-Null Stackalloc Helpers -/

public theorem mem_inter_empty_iff {a b : Mem 64} :
    a.inter b = ∅ ↔ ∀ k, k ∈ a → k ∉ b := by
  rw [ExtHashMap.eq_empty_iff_forall_not_mem]
  simp only [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, not_and]

public theorem stackalloc_ptr_ne_zero {ro : RoState} {m ma : Mem 64} {p : BitVec 64}
    {bs : List UInt8} (hpos : 0 < bs.length) (hnr : sslX509NullReserved ro m)
    (hdisj : (bs.At p).inter ro.mem = ∅) (hall : (Eq m ⋆ bytes p bs) ma) :
    p ≠ 0#64 := by
  intro hp0; subst hp0
  have h0in : (0#64 : BitVec 64) ∈ bs.At 0#64 := by
    rw [mem_At_iff]; exact ⟨0, hpos, by simp⟩
  rcases hnr with hm0 | hro0
  · rcases sep_iff.mp hall with ⟨_, _, _, hd, rfl, h2⟩
    dsimp only [bytes] at h2; rw [← h2] at hd
    exact mem_inter_empty_iff.mp hd 0#64 hm0 h0in
  · exact mem_inter_empty_iff.mp hdisj 0#64 h0in hro0

public theorem nullReserved_of_sep_l {ro : RoState} {m ma : Mem 64} {P : Mem 64 → Prop}
    (hnr : sslX509NullReserved ro m) (hall : (Eq m ⋆ P) ma) : sslX509NullReserved ro ma := by
  rcases hnr with hm0 | hro0
  · left; rcases sep_iff.mp hall with ⟨_, _, hu, _, rfl, _⟩
    rw [← hu]; exact ExtHashMap.mem_union_iff.mpr (Or.inl hm0)
  · exact Or.inr hro0

public theorem nullReserved_of_region_update {ro : RoState} {p : BitVec 64} {n : Nat}
    {R : Mem 64 → Prop} {m1 m2 : Mem 64}
    (hnr : sslX509NullReserved ro m1)
    (h2 : (region p n ⋆ (fun mr => R mr ∧ (∀ m0, region p n m0 →
      ((0#64 : BitVec 64) ∈ m1 → (0#64 : BitVec 64) ∈ m0 ∨ (0#64 : BitVec 64) ∈ mr)))) m2) :
    sslX509NullReserved ro m2 := by
  rcases hnr with hm0 | hro0
  · left
    rcases sep_iff.mp h2 with ⟨m2a, m2b, hu2, _, hreg2, _, h0or⟩
    rw [← hu2]
    rcases h0or m2a hreg2 hm0 with ha | hb
    · exact ExtHashMap.mem_union_iff.mpr (Or.inl ha)
    · exact ExtHashMap.mem_union_iff.mpr (Or.inr hb)
  · exact Or.inr hro0

public theorem sep_region_carry_null {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p n ⋆ R) m) :
    (region p n ⋆ (fun mr => R mr ∧ (∀ m0, region p n m0 →
      ((0#64 : BitVec 64) ∈ m → (0#64 : BitVec 64) ∈ m0 ∨ (0#64 : BitVec 64) ∈ mr)))) m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨bs1, hl1, rfl⟩, hR⟩
  refine sep_iff.mpr ⟨bs1.At p, m2, hu, hd, ⟨bs1, hl1, rfl⟩, hR, ?_⟩
  rintro m0 ⟨bs0, hl0, rfl⟩ h0
  rw [← hu] at h0
  rcases ExtHashMap.mem_union_iff.mp h0 with ha | hb
  · left; simpa [mem_At_iff, hl1, hl0] using ha
  · exact Or.inr hb

/-! ## 3. `BytesReadable`, `X509FrameBytesReadable`, & Big-Endian Readers -/

public theorem load_byte_of_bytesReadable {ro : RoState} {m : Mem 64} {p : BitVec 64}
    {bs : List UInt8} {off : Nat} (hbr : BytesReadable ro m p bs) (hlt : off < bs.length)
    (hmax : bs.length < 2 ^ 64) :
    loadVal (roLoadMem ro.mem m) i8 (p + BitVec.ofNat 64 off) = some (bs[off]'hlt).toBitVec := by
  rcases hbr with ⟨R, hm⟩ | ⟨hdisj, R_ro, hro⟩
  · exact load_byte_off_ro ro p bs bs.length off R m rfl hlt hmax hm
  · exact load_byte_off_ro_mem ro p bs bs.length off R_ro m hdisj rfl hlt hmax hro

public theorem bytesReadable_subslice {ro : RoState} {m : Mem 64} {p : BitVec 64}
    {bs : List UInt8} {off n : Nat} (hbr : BytesReadable ro m p bs)
    (hfit : off + n ≤ bs.length) (hmax : bs.length < 2 ^ 64) :
    BytesReadable ro m (p + BitVec.ofNat 64 off) ((bs.drop off).take n) := by
  rcases hbr with ⟨R, hm⟩ | ⟨hdisj, R_ro, hro⟩
  · left
    have hf := sep_slice_focus p bs bs.length off n R m rfl hfit hmax hm
    exact ⟨_, hf⟩
  · right
    have hf := sep_slice_focus p bs bs.length off n R_ro ro.mem rfl hfit hmax hro
    exact ⟨hdisj, _, hf⟩

public theorem bytesReadable_of_x509Frame {ro : RoState} {m : Mem 64} {P R : Mem 64 → Prop}
    {p : BitVec 64} {bs : List UInt8} (hm : (P ⋆ R) m)
    (hfr : X509FrameBytesReadable ro m R p bs) : BytesReadable ro m p bs := by
  rcases hfr with hR | hRo
  · left
    rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, hP, hR2⟩
    obtain ⟨R', hbs⟩ := hR m2 hR2
    have hc : (P ⋆ (Eq (bs.At p) ⋆ R')) m := sep_iff.mpr ⟨m1, m2, hu, hd, hP, hbs⟩
    exact ⟨P ⋆ R', by fperm hc⟩
  · exact Or.inr hRo

public theorem x509FrameBytesReadable_lift {ro : RoState} {m : Mem 64} {P R : Mem 64 → Prop}
    {p : BitVec 64} {bs : List UInt8} (hfr : X509FrameBytesReadable ro m R p bs) :
    ((∀ mr, (P ⋆ R) mr → ∃ R', (Eq (bs.At p) ⋆ R') mr) ∨
     (m.inter ro.mem = ∅ ∧ ∃ R_ro, (Eq (bs.At p) ⋆ R_ro) ro.mem)) := by
  rcases hfr with hR | hRo
  · left; intro mr hmr
    rcases sep_iff.mp hmr with ⟨m1, m2, hu, hd, hP, hR2⟩
    obtain ⟨R', hbs⟩ := hR m2 hR2
    have hc : (P ⋆ (Eq (bs.At p) ⋆ R')) mr := sep_iff.mpr ⟨m1, m2, hu, hd, hP, hbs⟩
    exact ⟨P ⋆ R', by fperm hc⟩
  · exact Or.inr hRo

public theorem x509Frame_ram_subslice {R : Mem 64 → Prop} {p : BitVec 64} {bs : List UInt8}
    {off n : Nat} (hfit : off + n ≤ bs.length) (hmax : bs.length < 2 ^ 64)
    (hR : ∀ mr, R mr → ∃ R', (Eq (bs.At p) ⋆ R') mr) :
    ∀ mr, R mr → ∃ R', (Eq (((bs.drop off).take n).At (p + BitVec.ofNat 64 off)) ⋆ R') mr := by
  intro mr hmr
  obtain ⟨R', hbs⟩ := hR mr hmr
  exact ⟨_, sep_slice_focus p bs bs.length off n R' mr rfl hfit hmax hbs⟩

private theorem nat_mul_pow2_or_add (a b k : Nat) (hb : b < 2 ^ k) :
    (a * 2 ^ k) ||| b = a * 2 ^ k + b := by
  apply Nat.eq_of_testBit_eq; intro i; rw [Nat.testBit_or]
  have hpos : 0 < 2 ^ k := Nat.pow_pos (by decide)
  by_cases hi : i < k
  · have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
    have hpow2 : 2 ^ (k - i) = 2 * 2 ^ (k - i - 1) := by
      have h := Nat.pow_succ' (m := 2) (n := k - i - 1)
      rwa [show (k - i - 1).succ = k - i by omega] at h
    have ha : (a * 2 ^ k).testBit i = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq, hpow, ← Nat.mul_assoc,
        Nat.mul_comm (a * 2 ^ i) _, Nat.mul_left_comm _ a _, ← Nat.mul_assoc,
        Nat.mul_div_cancel _ (Nat.pow_pos (by decide)), hpow2,
        Nat.mul_left_comm a 2 _, Nat.mul_mod_right]; decide
    have hab : (a * 2 ^ k + b).testBit i = b.testBit i := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hpow,
        ← Nat.mul_assoc, Nat.mul_comm a (2 ^ i), Nat.mul_assoc,
        Nat.mul_add_div (Nat.pow_pos (by decide)), hpow2,
        Nat.mul_left_comm a 2 _, Nat.add_comm (2 * _), Nat.add_mul_mod_self_left]
    rw [ha, hab, Bool.false_or]
  · have hge : k ≤ i := by omega
    have hb' : b.testBit i = false := by
      rw [Nat.testBit_eq_decide_div_mod_eq,
        Nat.div_eq_of_lt (Nat.lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hge))]; decide
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← Nat.pow_add, Nat.add_sub_of_le hge]
    have ha : (a * 2 ^ k).testBit i = a.testBit (i - k) := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hpow,
        ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ hpos]
    have hab : (a * 2 ^ k + b).testBit i = a.testBit (i - k) := by
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq, hpow,
        ← Nat.div_div_eq_div_mul, Nat.mul_comm a _, Nat.mul_add_div hpos,
        Nat.div_eq_of_lt hb, Nat.add_zero]
    rw [hb', ha, hab, Bool.or_false]

public theorem hsReadU16Bv_toNat (b0 b1 : UInt8) :
    (hsReadU16Bv b0 b1).toNat = b0.toNat * 256 + b1.toNat := by
  dsimp only [hsReadU16Bv]
  have hbv : ∀ x y : BitVec 8,
      ((BitVec.setWidth 16 x <<< 8) ||| BitVec.setWidth 16 y).toNat = x.toNat * 256 + y.toNat := by
    intro x y; have hx := x.isLt; have hy := y.isLt
    rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 16),
      Nat.mod_eq_of_lt (by omega : y.toNat < 2 ^ 16),
      Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by omega : x.toNat * 2 ^ 8 < 2 ^ 16)]
    exact nat_mul_pow2_or_add x.toNat y.toNat 8 hy
  simpa [UInt8.toNat_toBitVec] using hbv b0.toBitVec b1.toBitVec

public theorem hsReadU24Bv_toNat (b0 b1 b2 : UInt8) :
    (hsReadU24Bv b0 b1 b2).toNat = b0.toNat * 65536 + b1.toNat * 256 + b2.toNat := by
  dsimp only [hsReadU24Bv]
  have hbv : ∀ x y z : BitVec 8,
      (((BitVec.setWidth 32 x <<< 16) ||| (BitVec.setWidth 32 y <<< 8)) |||
        BitVec.setWidth 32 z).toNat = x.toNat * 65536 + y.toNat * 256 + z.toNat := by
    intro x y z; have hx := x.isLt; have hy := y.isLt; have hz := z.isLt
    rw [BitVec.toNat_or, BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_shiftLeft,
      BitVec.toNat_setWidth, BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (by omega : x.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : y.toNat < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : z.toNat < 2 ^ 32),
      Nat.shiftLeft_eq, Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt (by omega : x.toNat * 2 ^ 16 < 2 ^ 32),
      Nat.mod_eq_of_lt (by omega : y.toNat * 2 ^ 8 < 2 ^ 32)]
    rw [nat_mul_pow2_or_add x.toNat (y.toNat * 2 ^ 8) 16 (by omega)]
    rw [show x.toNat * 2 ^ 16 + y.toNat * 2 ^ 8 = (x.toNat * 256 + y.toNat) * 2 ^ 8 by omega]
    exact nat_mul_pow2_or_add (x.toNat * 256 + y.toNat) z.toNat 8 hz
  simpa [UInt8.toNat_toBitVec] using hbv b0.toBitVec b1.toBitVec b2.toBitVec

/-! ## 4. `c0ArrFromBytes` & Certificate Pubkey Length Helpers -/

public theorem c0ArrToBytes_fromBytes_u8 {n : Nat} (bs : List UInt8) (hlen : bs.length = n) :
    c0ArrToBytes (c0ScalarToBytes 1 8) (c0ArrFromBytes (c0ScalarFromBytes 8) 1 n bs) = bs := by
  refine c0ArrToBytes_fromBytes 1 n (c0ScalarToBytes 1 8) (c0ScalarFromBytes 8)
    (fun x => by simp [c0ScalarToBytes, toBytes_1_bv8]) ?_ bs (by omega)
  intro b hb
  rcases b with _ | ⟨x, _ | _⟩ <;> simp at hb
  simp only [c0ScalarToBytes, c0ScalarFromBytes, toBytes_1_bv8]
  have h1 : (BitVec.ofInt 8 (Int.ofBytes [x])).toNat = x.toNat := by
    have hlt := x.toBitVec.isLt
    rw [show Int.ofBytes [x] = (x.toNat : Int) by simp [Int.ofBytes], BitVec.toNat_ofInt]
    dsimp only [UInt8.toNat] at hlt ⊢; omega
  rw [h1, UInt8.ofNat_toNat]

public theorem c0ArrFromBytes_toBytes_u8 {n : Nat} (xs : C0Arr (BitVec 8) n) :
    c0ArrFromBytes (c0ScalarFromBytes 8) 1 n (c0ArrToByteList xs) = xs := by
  refine c0ArrFromBytes_toBytes 1 n (c0ScalarToBytes 1 8) (c0ScalarFromBytes 8) ?_ ?_ xs
  · intro x; simp [c0ScalarToBytes, toBytes_1_bv8]
  · intro x; simp only [c0ScalarToBytes, c0ScalarFromBytes, toBytes_1_bv8]
    apply BitVec.eq_of_toNat_eq
    have hlt := x.isLt
    rw [show Int.ofBytes [UInt8.ofNat x.toNat] = ((UInt8.ofNat x.toNat).toNat : Int) by
        simp [Int.ofBytes],
      BitVec.toNat_ofInt, UInt8.toNat_ofNat', Nat.mod_eq_of_lt hlt]
    omega

public theorem extractEd25519CertFull_pub_length {certDer : List UInt8} {mode depth : Nat}
    {ext : ExtractedEd25519Cert} (h : extractEd25519CertFull certDer mode depth = some ext) :
    ext.pub32.length = 32 := by
  unfold extractEd25519CertFull Spec.Crypto.X509.X509.extractEd25519CertFull at h
  dsimp only at h
  cases h0 : derGetTlv certDer 0x30 with
  | none => rw [h0] at h; contradiction
  | some p0 =>
    rcases p0 with ⟨certSeq, r0⟩; rw [h0] at h
    cases r0 with
    | cons _ _ => contradiction
    | nil =>
      dsimp only at h
      by_cases h1 : decide (certSeq.length > certDer.length) = true
      · rw [ite_eq_left h1] at h; contradiction
      · rw [ite_eq_right h1] at h
        cases h2 : derGetTlv certSeq 0x30 with
        | none => rw [h2] at h; contradiction
        | some p2 =>
          rcases p2 with ⟨tbs0, certSeq1⟩; rw [h2] at h; try dsimp only at h
          by_cases h3 : decide (certDer.length - certSeq1.length ≤ certDer.length - certSeq.length)
              = true
          · rw [ite_eq_left h3] at h; contradiction
          · rw [ite_eq_right h3] at h; try dsimp only at h
            cases h4 : derGetTlv certSeq1 0x30 with
            | none => rw [h4] at h; contradiction
            | some p4 =>
              rcases p4 with ⟨sigAlg, certSeq2⟩; rw [h4] at h; try dsimp only at h
              by_cases h5 : (!isEd25519AlgSeq sigAlg) = true
              · rw [ite_eq_left h5] at h; contradiction
              · rw [ite_eq_right h5] at h; try dsimp only at h
                cases h6 : derGetTlv certSeq2 0x03 with
                | none => rw [h6] at h; contradiction
                | some p6 =>
                  rcases p6 with ⟨sigBits, r6⟩; rw [h6] at h
                  cases r6 with
                  | cons _ _ => contradiction
                  | nil =>
                    try dsimp only at h
                    by_cases h7 : (sigBits.length != 65 || sigBits.getD 0 1 != 0 ||
                        decide (certDer.length < 64)) = true
                    · rw [ite_eq_left h7] at h; contradiction
                    · rw [ite_eq_right h7] at h; try dsimp only at h
                      by_cases h8 : decide (certDer.length - 64 < certDer.length - certSeq1.length)
                          = true
                      · rw [ite_eq_left h8] at h; contradiction
                      · rw [ite_eq_right h8] at h; try simp only at h
                        split at h
                        · contradiction
                        · rename_i _ ver tbs1 _
                          cases h10 : derGetTlv tbs1 0x02 with
                          | none => rw [h10] at h; contradiction
                          | some p10 =>
                            rcases p10 with ⟨serial, tbs2⟩; rw [h10] at h; try dsimp only at h
                            by_cases h11 : (!Spec.Crypto.X509.X509.derIntegerValid serial false)
                                = true
                            · rw [ite_eq_left h11] at h; contradiction
                            · rw [ite_eq_right h11] at h; try dsimp only at h
                              cases h12 : derGetTlv tbs2 0x30 with
                              | none => rw [h12] at h; contradiction
                              | some p12 =>
                                rcases p12 with ⟨tbsSigAlg, tbs3⟩; rw [h12] at h
                                try dsimp only at h
                                by_cases h13 : (!isEd25519AlgSeq tbsSigAlg) = true
                                · rw [ite_eq_left h13] at h; contradiction
                                · rw [ite_eq_right h13] at h; try dsimp only at h
                                  cases h14 : derGetTlv tbs3 0x30 with
                                  | none => rw [h14] at h; contradiction
                                  | some p14 =>
                                    rcases p14 with ⟨issuer, tbs4⟩; rw [h14] at h
                                    try dsimp only at h
                                    by_cases h15 : (!Spec.Crypto.X509.X509.checkDerName issuer ||
                                        (mode == 1 && issuer.isEmpty)) = true
                                    · rw [ite_eq_left h15] at h; contradiction
                                    · rw [ite_eq_right h15] at h; try dsimp only at h
                                      cases h16 : derGetTlv tbs4 0x30 with
                                      | none => rw [h16] at h; contradiction
                                      | some p16 =>
                                        rcases p16 with ⟨validity, tbs5⟩; rw [h16] at h
                                        try dsimp only at h
                                        cases h17 : Spec.Crypto.X509.X509.parseDerTime14 validity
                                        with
                                        | none => rw [h17] at h; contradiction
                                        | some p17 =>
                                          rcases p17 with ⟨nb14, val1⟩; rw [h17] at h
                                          try dsimp only at h
                                          cases h18 : Spec.Crypto.X509.X509.parseDerTime14 val1 with
                                          | none => rw [h18] at h; contradiction
                                          | some p18 =>
                                            rcases p18 with ⟨na14, r18⟩; rw [h18] at h
                                            cases r18 with
                                            | cons _ _ => contradiction
                                            | nil =>
                                              try dsimp only at h
                                              by_cases h19 : (!Spec.Crypto.X509.X509.bytesLexLe
                                                  nb14 na14) = true
                                              · rw [ite_eq_left h19] at h; contradiction
                                              · rw [ite_eq_right h19] at h; try dsimp only at h
                                                cases h20 : derGetTlv tbs5 0x30 with
                                                | none => rw [h20] at h; contradiction
                                                | some p20 =>
                                                  rcases p20 with ⟨subject, tbs6⟩; rw [h20] at h
                                                  try dsimp only at h
                                                  by_cases h21 :
                                                      (!Spec.Crypto.X509.X509.checkDerName subject
                                                        || (mode == 1 && subject.isEmpty)) = true
                                                  · rw [ite_eq_left h21] at h; contradiction
                                                  · rw [ite_eq_right h21] at h; try dsimp only at h
                                                    cases h22 : derGetTlv tbs6 0x30 with
                                                    | none => rw [h22] at h; contradiction
                                                    | some p22 =>
                                                      rcases p22 with ⟨spki, tbs7⟩; rw [h22] at h
                                                      try dsimp only at h
                                                      cases h23 : derGetTlv spki 0x30 with
                                                      | none => rw [h23] at h; contradiction
                                                      | some p23 =>
                                                        rcases p23 with ⟨spkiAlg, spki1⟩
                                                        rw [h23] at h; try dsimp only at h
                                                        by_cases h24 : (!isEd25519AlgSeq spkiAlg)
                                                            = true
                                                        · rw [ite_eq_left h24] at h; contradiction
                                                        · rw [ite_eq_right h24] at h
                                                          try dsimp only at h
                                                          cases h25 : derGetTlv spki1 0x03 with
                                                          | none => rw [h25] at h; contradiction
                                                          | some p25 =>
                                                            rcases p25 with ⟨pkBits, r25⟩
                                                            rw [h25] at h
                                                            cases r25 with
                                                            | cons _ _ => contradiction
                                                            | nil =>
                                                              try dsimp only at h
                                                              by_cases h26 : (pkBits.length != 33 ||
                                                                  pkBits.getD 0 1 != 0) = true
                                                              · rw [ite_eq_left h26] at h
                                                                contradiction
                                                              · rw [ite_eq_right h26] at h
                                                                split at h
                                                                · contradiction
                                                                · injection h with hEq; subst hEq
                                                                  simp only [Bool.or_eq_true,
                                                                    bne_iff_ne, not_or,
                                                                    Classical.not_not] at h26
                                                                  simp [h26.1]

public theorem verifyEd25519CertDepth_pub_length {certDer caPk pub32 : List UInt8}
    {mode depth : Nat} (h : verifyEd25519CertDepth certDer caPk mode depth = some pub32) :
    pub32.length = 32 := by
  unfold verifyEd25519CertDepth Spec.Crypto.X509.X509.verifyEd25519CertDepth at h
  cases he : Spec.Crypto.X509.X509.extractEd25519CertFull certDer mode depth with
  | none => simp [he] at h
  | some ext =>
    rw [he] at h; dsimp only at h
    split at h
    · injection h with hp; subst hp; exact extractEd25519CertFull_pub_length he
    · contradiction

#assert_std3 wpRoInd_call_m
#assert_std3 wpRoInd_loop_inv
#assert_std3 wpRoInd_join
#assert_std3 stackalloc_reclaim
#assert_std3 eq_At_to_region_sep
#assert_std3 sep_eq_m_elim
#assert_std3 mem_inter_empty_iff
#assert_std3 stackalloc_ptr_ne_zero
#assert_std3 nullReserved_of_sep_l
#assert_std3 nullReserved_of_region_update
#assert_std3 sep_region_carry_null
#assert_std3 load_byte_of_bytesReadable
#assert_std3 bytesReadable_subslice
#assert_std3 bytesReadable_of_x509Frame
#assert_std3 x509FrameBytesReadable_lift
#assert_std3 x509Frame_ram_subslice
#assert_std3 hsReadU16Bv_toNat
#assert_std3 hsReadU24Bv_toNat
#assert_std3 c0ArrToBytes_fromBytes_u8
#assert_std3 c0ArrFromBytes_toBytes_u8
#assert_std3 extractEd25519CertFull_pub_length
#assert_std3 verifyEd25519CertDepth_pub_length

end LeanQbe.T.Examples.BoringSsl.Proofs.Ssl.SslX509
