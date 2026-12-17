/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.WP
public import LeanQbe.T.Rodata
public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.Logic.SpecTable
public import LeanQbe.T.Logic.CanonicalEnv
public import LeanQbe.T.Native.NatBytes
public import LeanQbe.T.Examples.Bignum
public import LeanQbe.T.Examples.FiatCrypto.Kit.LimbMem
public import LeanQbe.T.Examples.FiatCrypto.Kit.SatLimbMath
public import LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubMath
public import LeanQbe.T.Examples.FiatCrypto.P256Ecc.CurveMath
public import LeanQbe.T.Examples.FiatCrypto.P256Ecc.Proofs
public import LeanQbe.T.Examples.FiatCrypto.P256Ecc.BoringSslProgram
public import LeanQbe.T.Examples.FiatCrypto.P256Ecc.BoringSslProofs
public import LeanQbe.T.Examples.BoringSsl.Ref.Base
public import LeanQbe.T.Examples.BoringSsl.Ref.Der
public import LeanQbe.T.Examples.BoringSsl.Ref.EcdsaP256
public import LeanQbe.T.Examples.BoringSsl.Spec.Ref.EcdsaP256
public import LeanQbe.T.Examples.BoringSsl.Spec.Core
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbs
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
public import LeanQbe.T.Examples.BoringSsl.Proofs.Ref.EcdsaP256
public import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.Bytes
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Region
import LeanQbe.T.Logic.FrameCalc.Std.RegionBytes
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Logic.FrameCalc.Tactic
meta import LeanQbe.T.Logic.FrameCalc.C0Stepper
meta import LeanQbe.T.Logic.FrameCalc.Std.C0
meta import LeanQbe.T.Native.Std3Guard

/-!
# Shared FrameCalc V2.9 Helpers for `Proofs.Crypto.Fipsmodule.Ecdsa`

Reusable DOIT safety certification (`bssl_ecdsa_fns_doit`), `.rodata` loaders, separation-logic
and `array64`/`bytes64`/`EcdsaFeMem`/`EcdsaJacMem` bridges, `wpRoInd` loop & stackalloc
combinators, and pure `BitVec 64` carry/borrow/32-bit-split arithmetic lemmas (`<= std3`,
`0` `public section`, `set_option framecalc.check true`).
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native LeanQbe.T.SemExt
open LeanQbe.T.Examples.Bignum
open LeanQbe.T.Examples.FiatCrypto.Kit
open LeanQbe.T.Examples.FiatCrypto.Kit.SatLimbMath
open LeanQbe.T.Examples.FiatCrypto.P256.P256AddSubMath
open LeanQbe.T.Examples.FiatCrypto.P256Ecc
open LeanQbe.T.Examples.BoringSsl.Ref
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Bytestring.Cbs
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Digest.Digests
open LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Ecdsa.Ecdsa
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib
open scoped LeanQbe.T.FC

/-! ## 1. Whole-Module Static DOIT Safety & Signature Alignment -/

/-- All `30` C++0 functions in `bssl_ecdsa_fns` are DOIT-safe (`0` div/rem/fp ops). -/
public theorem bssl_ecdsa_fns_doit :
    bssl_ecdsa_fns.all fnIsDoitSafe = true := by
  t_kernel_rfl

/-- `Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa.specs ro` matches `bssl_ecdsa_fns` 1-to-1. -/
public theorem bssl_ecdsa_specs_sigs (ro : RoState) :
    (Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa.specs ro).map SpecEntry.sig =
      bssl_ecdsa_fns.map Fn.sig :=
  rfl

public theorem bssl_ecdsa_specs_nodup (ro : RoState) :
    ((Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa.specs ro).map SpecEntry.name).Nodup := by
  dsimp only [Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa.specs, List.map, SpecEntry.name]; decide

public theorem bssl_ecdsa_specs_noExit (ro : RoState) :
    (Spec.Crypto.Fipsmodule.Ecdsa.Ecdsa.specs ro).all SpecEntry.noExit = true :=
  rfl

/-! ## 2. Separation-Logic, `BytesReadable`, `array64`, & `EcdsaFeMem` Bridges -/

public theorem sep_exists_split {A B : Mem 64 → Prop} {m_out : Mem 64} (h : (A ⋆ B) m_out) :
    ∃ m', (Eq m' ⋆ B) m_out ∧ A m' := by
  obtain ⟨ml, mr, hu, hd, hml, hmr⟩ := sep_iff.mp h
  exact ⟨ml, sep_iff.mpr ⟨ml, mr, hu, hd, rfl, hmr⟩, hml⟩

public theorem sep_subst_eq_l {A B : Mem 64 → Prop} {m0 m1 : Mem 64}
    (h1 : (Eq m0 ⋆ A) m1) (h2 : B m0) : (B ⋆ A) m1 := by
  obtain ⟨ml, mr, hu, hd, hml, hmr⟩ := sep_iff.mp h1
  exact sep_iff.mpr ⟨ml, mr, hu, hd, hml ▸ h2, hmr⟩

public theorem bytes_to_region_sep {p : BitVec 64} {bs : List UInt8} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hl : bs.length = n) (hm : (bytes p bs ⋆ R) m) :
    (region p n ⋆ R) m := sep_mono (fun _ h => hl ▸ bytes_to_region h) hm

public theorem eq_At_to_region_sep {p : BitVec 64} {bs : List UInt8} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hl : bs.length = n) (hm : (Eq (bs.At p) ⋆ R) m) :
    (region p n ⋆ R) m := bytes_to_region_sep hl hm

public theorem region_split_sep {p : BitVec 64} {a b : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hfit : a + b ≤ 2 ^ 64) (hm : (region p (a + b) ⋆ R) m) :
    (region p a ⋆ region (p + BitVec.ofNat 64 a) b ⋆ R) m := by
  rw [region_split hfit] at hm; fperm hm

public theorem bytes_append_sep {p : BitVec 64} {a b : List UInt8}
    {R : Mem 64 → Prop} {m : Mem 64} (hfit : a.length + b.length ≤ 2 ^ 64)
    (hm : (bytes p a ⋆ bytes (p + BitVec.ofNat 64 a.length) b ⋆ R) m) :
    (bytes p (a ++ b) ⋆ R) m := by
  unfold bytes at hm ⊢; rw [Mem.At_append_sep a b p hfit]; fperm hm

public theorem ecdsaRamReadable_slice {p : BitVec 64} {bs : List UInt8} {m : Mem 64}
    (h : EcdsaRamReadable m p bs) {off len : Nat} (hle : off + len ≤ bs.length)
    (hfit : bs.length ≤ 2 ^ 64) :
    EcdsaRamReadable m (p + BitVec.ofNat 64 off) ((bs.drop off).take len) := by
  obtain ⟨R, hm⟩ := h
  have h1 : bs = bs.take off ++ (bs.drop off).take len ++ bs.drop (off + len) := by
    have ha := List.take_append_drop off bs; have hb := List.take_append_drop len (bs.drop off)
    rw [List.drop_drop] at hb; rw [List.append_assoc, hb, ha]
  have l1 : (bs.take off).length = off := List.length_take_of_le (by omega)
  have l2 : ((bs.drop off).take len).length = len := by
    rw [List.length_take, List.length_drop]; omega
  rw [h1, List.append_assoc, Mem.At_append_sep _ _ p (by simp [l1, l2]; omega),
    Mem.At_append_sep _ _ (p + BitVec.ofNat 64 (bs.take off).length) (by simp [l2]; omega),
    l1, l2] at hm
  exact ⟨Eq ((bs.take off).At p) ⋆
    Eq ((bs.drop (off + len)).At (p + BitVec.ofNat 64 off + BitVec.ofNat 64 len)) ⋆ R,
    by fperm hm⟩

public theorem bytesReadable_slice {ro : RoState} {m : Mem 64} {p : BitVec 64} {bs : List UInt8}
    (h : BytesReadable ro m p bs) {off len : Nat} (hle : off + len ≤ bs.length)
    (hfit : bs.length ≤ 2 ^ 64) :
    BytesReadable ro m (p + BitVec.ofNat 64 off) ((bs.drop off).take len) := by
  rcases h with hram | ⟨hdisj, hro⟩
  · exact Or.inl (ecdsaRamReadable_slice hram hle hfit)
  · exact Or.inr ⟨hdisj, ecdsaRamReadable_slice hro hle hfit⟩

public theorem ecdsaFrameReadable_to_bytesReadable {ro : RoState} {m : Mem 64}
    {P R : Mem 64 → Prop} {p : BitVec 64} {bs : List UInt8}
    (hm : (P ⋆ R) m) (hf : EcdsaFrameReadable ro m R p bs) : BytesReadable ro m p bs := by
  rcases hf with hram | ⟨hdisj, hro⟩
  · obtain ⟨ml, mr, hu, hd, hml, hmr⟩ := sep_iff.mp hm
    obtain ⟨R', hR'⟩ := hram mr hmr
    exact Or.inl ⟨R' ⋆ Eq ml, by
      have hj : (Eq ml ⋆ (Eq (bs.At p) ⋆ R')) m := sep_iff.mpr ⟨ml, mr, hu, hd, rfl, hR'⟩
      fperm hj⟩
  · exact Or.inr ⟨hdisj, hro⟩

public theorem load_byte_of_bytesReadable {ro : RoState} {m : Mem 64} {p : BitVec 64}
    {bs : List UInt8} (hb : BytesReadable ro m p bs) {i : Nat} (hi : i < bs.length)
    (hfit : bs.length < 2 ^ 64) :
    loadVal (roLoadMem ro.mem m) i8 (p + BitVec.ofNat 64 i) = some (bs[i]'hi).toBitVec := by
  rcases hb with ⟨R, hm⟩ | ⟨hdisj, R_ro, hro⟩
  · exact Base.load_byte_off_ro ro p bs bs.length i R m rfl hi hfit hm
  · exact Base.load_byte_off_ro_mem ro p bs bs.length i R_ro m hdisj rfl hi hfit hro

private theorem bytes64_slice_eq : ∀ (ws : List (BitVec 64)) (i : Nat) (hi : i < ws.length),
    ((bytes64 ws).drop (8 * i)).take 8 = Int.toBytes 8 (ws[i]'hi).toInt
  | [], _, hi => absurd hi (by simp)
  | w :: rest, 0, _ => by
    simp only [Nat.mul_zero, List.drop_zero, bytes64, List.flatMap_cons, List.getElem_cons_zero]
    rw [List.take_append_of_le_length (by rw [Int.toBytes_length]; omega),
      List.take_of_length_le (by rw [Int.toBytes_length]; omega)]
  | w :: rest, k + 1, hi => by
    simp only [bytes64, List.flatMap_cons, List.getElem_cons_succ,
      show 8 * (k + 1) = 8 + 8 * k by omega]
    rw [List.drop_append, List.drop_eq_nil_of_le (by rw [Int.toBytes_length]; omega),
      List.nil_append, Int.toBytes_length, show 8 + 8 * k - 8 = 8 * k by omega]
    exact bytes64_slice_eq rest k (Nat.lt_of_succ_lt_succ hi)

public theorem load_u64_of_bytesReadable {ro : RoState} {m : Mem 64} {p : BitVec 64}
    {ws : List (BitVec 64)} (hb : BytesReadable ro m p (bytes64 ws))
    {i : Nat} (hi : i < ws.length) (hfit : 8 * ws.length < 2 ^ 64) :
    loadVal (roLoadMem ro.mem m) i64 (p + BitVec.ofNat 64 (8 * i)) = some (ws[i]'hi) := by
  have hlen : (bytes64 ws).length = 8 * ws.length := bytes64_length ws
  have hslice := bytes64_slice_eq ws i hi
  rcases hb with ⟨R, hm⟩ | ⟨hdisj, R_ro, hro⟩
  · have h := Base.loadVal_bits_mem_off ro p (bytes64 ws) (8 * ws.length) (8 * i) 64
      (ws[i]'hi) R m hlen (by simp [Ty.bytes, Ty.size]; omega) hfit
      (by simpa [Ty.bytes, Ty.size] using hslice) hm
    rwa [Base.bv64_ofInt_eq_ofNat (by omega)] at h
  · have h := Base.loadVal_bits_ro_off ro p (bytes64 ws) (8 * ws.length) (8 * i) 64
      (ws[i]'hi) R_ro m hdisj hlen (by simp [Ty.bytes, Ty.size]; omega) hfit
      (by simpa [Ty.bytes, Ty.size] using hslice) hro
    rwa [Base.bv64_ofInt_eq_ofNat (by omega)] at h

public theorem feMem_eq_ecdsaFeMem (p : BitVec 64) (v : Nat) :
    feMem p v = EcdsaFeMem p v := rfl

public theorem jacMem_eq_ecdsaJacMem (p : BitVec 64) (P : JacPt) :
    jacMem p P = EcdsaJacMem p P := rfl

public theorem affMem_eq_ecdsaAffMem (p : BitVec 64) (x y : Nat) :
    affMem p x y = EcdsaAffMem p x y := rfl

/-! ## 3. `wpRoInd` Call, Loop, & StackAlloc Combinators -/

public theorem wpRoInd_call_has {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs as bs : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {f : Sym} {S : Spec as bs} {args : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val Cont rs} (hHas : Γ.Has f S) (P : Post bs)
    (hPre : S (vals args) m P X) (hk : ∀ r m', P r m' → wpRoInd ro Γ Ψ Q X (k r) m') :
    wpRoInd ro Γ Ψ Q X (.call f args k) m :=
  ⟨P, X, hHas _ _ _ _ hPre, hk, fun _ _ _ _ hx => hx⟩

public theorem wpRoInd_loop_pure {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {α : Type}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (proj : α → Tup Val ts) (μ : α → Nat) (Inv : α → Prop)
    (hentry : ∀ J : Cont ts, (∀ a, Inv a → J (proj a) m) → wpRoInd ro Γ Ψ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) a, Inv a → (∀ a', μ a' < μ a → Inv a' → J (proj a') m) →
      wpRoInd ro Γ Ψ Q X (Blocks.get (bodies (J, ())) .here (proj a)) m) :
    wpRoInd ro Γ Ψ Q X (.group (sig := [ts]) bodies entry) m := by
  dsimp only [wpRoInd]; rintro ⟨J, ⟨⟩⟩ hc
  have hc1 : ∀ xs ml, wpRoInd ro Γ Ψ Q X (Blocks.get (bodies (J, ())) .here xs) ml → J xs ml := by
    generalize hb : bodies (J, ()) = bs at hc ⊢; cases bs with | cons _ _ => exact hc.1
  have hRec : ∀ k a, μ a = k → Inv a → J (proj a) m := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      intro a hk hi
      exact hc1 (proj a) m (hbody J a hi fun a' hlt hi' => ih (μ a') (hk ▸ hlt) a' rfl hi')
  exact hentry J fun a hi => hRec (μ a) a rfl hi

public theorem wpRoInd_loop_mem {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {Q : Post rs} {X : XPost} {m : Mem 64} {α : Type}
    {bodies : Tup Cont [ts] → Blocks Val Cont rs [ts]}
    {entry : Tup Cont [ts] → Expr Val Cont rs}
    (proj : α → Tup Val ts) (μ : α → Nat) (Inv : α → Mem 64 → Prop)
    (hentry : ∀ J : Cont ts, (∀ a ml, Inv a ml → J (proj a) ml) →
      wpRoInd ro Γ Ψ Q X (entry (J, ())) m)
    (hbody : ∀ (J : Cont ts) a ml, Inv a ml →
      (∀ a' ml', μ a' < μ a → Inv a' ml' → J (proj a') ml') →
      wpRoInd ro Γ Ψ Q X (Blocks.get (bodies (J, ())) .here (proj a)) ml) :
    wpRoInd ro Γ Ψ Q X (.group (sig := [ts]) bodies entry) m := by
  dsimp only [wpRoInd]; rintro ⟨J, ⟨⟩⟩ hc
  have hc1 : ∀ xs ml, wpRoInd ro Γ Ψ Q X (Blocks.get (bodies (J, ())) .here xs) ml → J xs ml := by
    generalize hb : bodies (J, ()) = bs at hc ⊢; cases bs with | cons _ _ => exact hc.1
  have hRec : ∀ k a ml, μ a = k → Inv a ml → J (proj a) ml := by
    intro k; induction k using Nat.strongRecOn with
    | ind k ih =>
      intro a ml hk hi
      exact hc1 (proj a) ml (hbody J a ml hi fun a' ml' hlt hi' =>
        ih (μ a') (hk ▸ hlt) a' ml' rfl hi')
  exact hentry J fun a ml hi => hRec (μ a) a ml rfl hi

public theorem wpRoInd_sa_region {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {size align : Nat} {Q : Post rs} {X : XPost} {H : Mem 64 → Prop} {m : Mem 64}
    {body : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    (hm : H m) (hok : StackAllocOk size align) (hdisj : m.inter ro.mem = ∅)
    (hbody : ∀ (p : BitVec 64) (m_all : Mem 64),
      (region p size ⋆ H) m_all → m_all.inter ro.mem = ∅ →
      ∀ (done : Cont ts),
        (∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p size) m_out →
          (∀ m', H' m' → wpRoInd ro Γ Ψ Q X (k res) m') → done res m_out) →
        wpRoInd ro Γ Ψ (fun r m_out => ∃ m', (Eq m' ⋆ region p size) m_out ∧ Q r m')
          (fun g cs xs m_out => (X g cs xs ⋆ region p size) m_out) (body p done) m_all) :
    wpRoInd ro Γ Ψ Q X (.stackalloc size align body k) m := by
  refine ⟨hok, fun p bs _ hlen hroDisj m_all hmall done hdone => ?_⟩
  have hdisj_all : m_all.inter ro.mem = ∅ := by
    obtain ⟨m1, m2, hu, _, hm1, hm2⟩ := sep_iff.mp hmall
    subst hm1; subst hm2; rw [← hu]
    apply Std.ExtHashMap.ext_getElem?; intro k
    have hd1 : (m.inter ro.mem)[k]? = none := by rw [hdisj]; simp
    have hd2 : ((bs.At p).inter ro.mem)[k]? = none := by rw [hroDisj]; simp
    simp only [Std.ExtHashMap.getElem?_empty] at hd1 hd2 ⊢
    simp at hd1 hd2 ⊢
    rintro (h | h)
    · exact hd1 h
    · exact hd2 h
  exact hbody p m_all
    (bytes_to_region_sep hlen (by have h := sep_subst_eq_l hmall hm; fperm h)) hdisj_all done
    fun res m_out H' hsep hk =>
      hdone res m_out (let ⟨m', h1, h2⟩ := sep_exists_split hsep; ⟨m', h1, hk m' h2⟩)

/-! ## 4. Pure `BitVec 64` Arithmetic Bridges (`mul64_128`, Carry, Borrow, Mask) -/

public theorem littleEndian_append (a b : List UInt8) :
    littleEndian (a ++ b) = littleEndian a + 2 ^ (8 * a.length) * littleEndian b := by
  induction a with
  | nil => simp [littleEndian]
  | cons x xs ih =>
    simp only [List.cons_append, littleEndian, List.length_cons, ih]
    rw [show 2 ^ (8 * (xs.length + 1)) = 256 * 2 ^ (8 * xs.length) by
      rw [Nat.mul_add, Nat.pow_add, Nat.mul_comm], Nat.mul_add, ← Nat.mul_assoc, Nat.add_assoc]

public theorem littleEndian_step (bs : List UInt8) (i : Nat) (hi : i < bs.length) :
    littleEndian (bs.take (i + 1)) =
      littleEndian (bs.take i) + 2 ^ (8 * i) * (bs[i]'hi).toNat := by
  rw [List.take_succ_eq_append_getElem hi, littleEndian_append,
    List.length_take_of_le (by omega), littleEndian, littleEndian, Nat.mul_zero, Nat.add_zero]

public theorem bv64_or_byte_shl (acc : Nat) (b : UInt8) (i : Nat)
    (hi : i < 8) (hacc : acc < 2 ^ (8 * i)) :
    (BitVec.ofNat 64 acc |||
      BitVec.setWidth 64 b.toBitVec <<< ((BitVec.ofNat 64 i * 8#64).toNat % 64)) =
      BitVec.ofNat 64 (acc + 2 ^ (8 * i) * b.toNat) := by
  apply BitVec.eq_of_toNat_eq; have hb : b.toNat < 256 := b.toBitVec.isLt
  have hsh : (BitVec.ofNat 64 i * 8#64).toNat % 64 = 8 * i := by
    rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), show (8 : Nat) % 2 ^ 64 = 8 from rfl,
      Nat.mod_eq_of_lt (by omega : i * 8 < 2 ^ 64), Nat.mul_comm,
      Nat.mod_eq_of_lt (by omega : 8 * i < 64)]
  have hpow : 2 ^ (8 * i) ≤ 2 ^ 56 := Nat.pow_le_pow_right (by omega) (by omega)
  have hprod : b.toNat * 2 ^ (8 * i) < 2 ^ 64 := by
    have := Nat.mul_le_mul (by omega : b.toNat ≤ 255) hpow
    have : 255 * 2 ^ 56 < 2 ^ 64 := by decide
    omega
  have hsum : acc + 2 ^ (8 * i) * b.toNat < 2 ^ 64 := by
    have h2 := Nat.mul_le_mul hpow (by omega : b.toNat + 1 ≤ 256)
    have : 2 ^ 56 * 256 = 2 ^ 64 := by decide
    rw [Nat.mul_add, Nat.mul_one] at h2; omega
  have hbw : (BitVec.setWidth 64 b.toBitVec).toNat = b.toNat := by
    rw [BitVec.toNat_setWidth, UInt8.toNat_toBitVec, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_or, BitVec.toNat_ofNat, BitVec.toNat_shiftLeft, hsh, hbw, Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (by omega : acc < 2 ^ 64), Nat.mod_eq_of_lt hprod, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hsum, Nat.or_comm, ← Nat.shiftLeft_eq, ← Nat.shiftLeft_add_eq_or_of_lt hacc,
    Nat.shiftLeft_eq, Nat.mul_comm, Nat.add_comm]

/-- Exact 32-bit-split `64×64 -> 128` widening multiply identity matching `ecdsa_mul64_128`. -/
public theorem mul64_split32_spec (a b : BitVec 64) :
    let a0 := a &&& 0xffffffff#64
    let a1 := a >>> 32
    let b0 := b &&& 0xffffffff#64
    let b1 := b >>> 32
    let p00 := a0 * b0
    let p01 := a0 * b1
    let p10 := a1 * b0
    let p11 := a1 * b1
    let mid := (p00 >>> 32) + (p01 &&& 0xffffffff#64) + (p10 &&& 0xffffffff#64)
    let outLo := (p00 &&& 0xffffffff#64) ||| (mid <<< 32)
    let outHi := p11 + (p01 >>> 32) + (p10 >>> 32) + (mid >>> 32)
    outLo = BitVec.ofNat 64 (mulSplit64 a.toNat b.toNat).1 ∧
    outHi = BitVec.ofNat 64 (mulSplit64 a.toNat b.toNat).2 := by
  dsimp only [mulSplit64]
  have ha := a.isLt; have hb := b.isLt
  have hmask : ∀ x : BitVec 64, (x &&& 0xffffffff#64).toNat = x.toNat % 2 ^ 32 := fun x => by
    have h1 : (0xffffffff#64 : BitVec 64) = BitVec.ofNat 64 (2 ^ 32 - 1) := by decide
    rw [h1, BitVec.toNat_and, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide),
      Nat.and_two_pow_sub_one_eq_mod]
  have hshr : ∀ x : BitVec 64, (x >>> 32).toNat = x.toNat / 2 ^ 32 := fun x => by
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have ha0 : (a &&& 0xffffffff#64).toNat = a.toNat % 2 ^ 32 := hmask a
  have ha1 : (a >>> 32).toNat = a.toNat / 2 ^ 32 := hshr a
  have hb0 : (b &&& 0xffffffff#64).toNat = b.toNat % 2 ^ 32 := hmask b
  have hb1 : (b >>> 32).toNat = b.toNat / 2 ^ 32 := hshr b
  let x0 := a.toNat % 2 ^ 32; let x1 := a.toNat / 2 ^ 32
  let y0 := b.toNat % 2 ^ 32; let y1 := b.toNat / 2 ^ 32
  have hx0 : x0 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hx1 : x1 < 2 ^ 32 := by omega
  have hy0 : y0 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hy1 : y1 < 2 ^ 32 := by omega
  have hmulLt : ∀ u v, u < 2 ^ 32 → v < 2 ^ 32 → u * v < 2 ^ 64 := fun u v hu hv =>
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_pred_of_lt hu) (Nat.le_pred_of_lt hv)) (by decide)
  have hp00 : ((a &&& 0xffffffff#64) * (b &&& 0xffffffff#64)).toNat = x0 * y0 := by
    rw [BitVec.toNat_mul, ha0, hb0, Nat.mod_eq_of_lt (hmulLt _ _ hx0 hy0)]
  have hp01 : ((a &&& 0xffffffff#64) * (b >>> 32)).toNat = x0 * y1 := by
    rw [BitVec.toNat_mul, ha0, hb1, Nat.mod_eq_of_lt (hmulLt _ _ hx0 hy1)]
  have hp10 : ((a >>> 32) * (b &&& 0xffffffff#64)).toNat = x1 * y0 := by
    rw [BitVec.toNat_mul, ha1, hb0, Nat.mod_eq_of_lt (hmulLt _ _ hx1 hy0)]
  have hp11 : ((a >>> 32) * (b >>> 32)).toNat = x1 * y1 := by
    rw [BitVec.toNat_mul, ha1, hb1, Nat.mod_eq_of_lt (hmulLt _ _ hx1 hy1)]
  let midN := (x0 * y0) / 2 ^ 32 + (x0 * y1) % 2 ^ 32 + (x1 * y0) % 2 ^ 32
  have hmidLt : midN < 2 ^ 64 := by
    have : (x0 * y0) / 2 ^ 32 < 2 ^ 32 := by
      have := hmulLt x0 y0 hx0 hy0; omega
    have : (x0 * y1) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have : (x1 * y0) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    omega
  have hmid : ((((a &&& 0xffffffff#64) * (b &&& 0xffffffff#64)) >>> 32) +
      (((a &&& 0xffffffff#64) * (b >>> 32)) &&& 0xffffffff#64) +
      (((a >>> 32) * (b &&& 0xffffffff#64)) &&& 0xffffffff#64)).toNat = midN := by
    rw [BitVec.toNat_add, BitVec.toNat_add, hshr, hmask, hmask, hp00, hp01, hp10,
      Nat.mod_eq_of_lt (by omega : x0 * y0 / 2 ^ 32 + x0 * y1 % 2 ^ 32 < 2 ^ 64),
      Nat.mod_eq_of_lt hmidLt]
  have hab : a.toNat * b.toNat =
      ((x0 * y0) % 2 ^ 32 + 2 ^ 32 * (midN % 2 ^ 32)) +
      2 ^ 64 * (x1 * y1 + (x0 * y1) / 2 ^ 32 + (x1 * y0) / 2 ^ 32 + midN / 2 ^ 32) := by
    have haE : a.toNat = x0 + 2 ^ 32 * x1 := (Nat.mod_add_div a.toNat (2 ^ 32)).symm.trans (by
      rw [Nat.add_comm])
    have hbE : b.toNat = y0 + 2 ^ 32 * y1 := (Nat.mod_add_div b.toNat (2 ^ 32)).symm.trans (by
      rw [Nat.add_comm])
    have h1 := Nat.div_add_mod (x0 * y0) (2 ^ 32)
    have h2 := Nat.div_add_mod (x0 * y1) (2 ^ 32)
    have h3 := Nat.div_add_mod (x1 * y0) (2 ^ 32)
    have h4 := Nat.div_add_mod midN (2 ^ 32)
    have hexp : a.toNat * b.toNat =
        x0 * y0 + 2 ^ 32 * (x0 * y1 + x1 * y0) + 2 ^ 64 * (x1 * y1) := by
      rw [haE, hbE, Nat.add_mul, Nat.mul_add, Nat.mul_add]
      have h64 : (2 ^ 32 : Nat) * 2 ^ 32 = 2 ^ 64 := by decide
      have t1 : 2 ^ 32 * x1 * y0 = 2 ^ 32 * (x1 * y0) := by ac_rfl
      have t2 : x0 * (2 ^ 32 * y1) = 2 ^ 32 * (x0 * y1) := by ac_rfl
      have t3 : 2 ^ 32 * x1 * (2 ^ 32 * y1) = 2 ^ 64 * (x1 * y1) := by
        rw [← h64]; ac_rfl
      rw [t1, t2, t3, Nat.mul_add]; omega
    rw [hexp]
    have h64 : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
    have hmidDef : midN = (x0 * y0) / 2 ^ 32 + (x0 * y1) % 2 ^ 32 + (x1 * y0) % 2 ^ 32 := rfl
    omega
  have hloBound : (x0 * y0) % 2 ^ 32 + 2 ^ 32 * (midN % 2 ^ 32) < 2 ^ 64 := by
    have : (x0 * y0) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have : midN % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    omega
  have hhiBound : x1 * y1 + (x0 * y1) / 2 ^ 32 + (x1 * y0) / 2 ^ 32 + midN / 2 ^ 32 < 2 ^ 64 := by
    have : a.toNat * b.toNat < 2 ^ 64 * 2 ^ 64 :=
      Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_pred_of_lt ha) (Nat.le_pred_of_lt hb)) (by decide)
    omega
  constructor
  · apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_or, hmask, hp00, BitVec.toNat_shiftLeft, hmid, Nat.shiftLeft_eq,
      BitVec.toNat_ofNat]
    have hmod_ab :
        (a.toNat * b.toNat) % 2 ^ 64 = (x0 * y0) % 2 ^ 32 + 2 ^ 32 * (midN % 2 ^ 32) := by
      rw [hab, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hloBound]
    rw [hmod_ab, Nat.mod_eq_of_lt hloBound]
    have hsh : (midN * 2 ^ 32) % 2 ^ 64 = 2 ^ 32 * (midN % 2 ^ 32) := by
      have h64 : (2 ^ 64 : Nat) = 2 ^ 32 * 2 ^ 32 := by decide
      rw [Nat.mul_comm, h64, Nat.mul_mod_mul_left]
    rw [hsh, Nat.or_comm, Nat.mul_comm (2 ^ 32), ← Nat.shiftLeft_eq,
      ← Nat.shiftLeft_add_eq_or_of_lt (Nat.mod_lt _ (by decide)),
      Nat.shiftLeft_eq, Nat.mul_comm, Nat.add_comm]
  · apply BitVec.eq_of_toNat_eq
    have hdiv_ab : (a.toNat * b.toNat) / 2 ^ 64 =
        x1 * y1 + (x0 * y1) / 2 ^ 32 + (x1 * y0) / 2 ^ 32 + midN / 2 ^ 32 := by
      rw [hab, Nat.add_mul_div_left _ _ (by decide), Nat.div_eq_of_lt hloBound, Nat.zero_add]
    rw [BitVec.toNat_ofNat, hdiv_ab, Nat.mod_eq_of_lt hhiBound,
      BitVec.toNat_add, BitVec.toNat_add, BitVec.toNat_add,
      hp11, hshr, hshr, hshr, hp01, hp10, hmid,
      Nat.mod_eq_of_lt (by omega : x1 * y1 + x0 * y1 / 2 ^ 32 < 2 ^ 64),
      Nat.mod_eq_of_lt (by omega : x1 * y1 + x0 * y1 / 2 ^ 32 + x1 * y0 / 2 ^ 32 < 2 ^ 64),
      Nat.mod_eq_of_lt hhiBound]

/-- Exact borrow-chain step matching `b1 = ai < bi; d1 = ai - bi; b2 = d1 < bw; d = d1 - bw;
bw' = b1 | b2` against `SatLimbMath.subBorrow64`. -/
public theorem bv64_sub_borrow_step (ai bi bw : BitVec 64) (hbw : bw.toNat ≤ 1) :
    let b1 : BitVec 64 := if ai.ult bi then 1#64 else 0#64
    let d1 : BitVec 64 := ai - bi
    let b2 : BitVec 64 := if d1.ult bw then 1#64 else 0#64
    let d : BitVec 64 := d1 - bw
    let bw' : BitVec 64 := b1 ||| b2
    (d.toNat, bw'.toNat) = subBorrow64 bw.toNat ai.toNat bi.toNat := by
  have ha := ai.isLt; have hb := bi.isLt
  dsimp only [subBorrow64]
  by_cases h1 : ai.toNat < bi.toNat
  · have hu1 : ai.ult bi = true := by simp [BitVec.ult, h1]
    have hd1 : (ai - bi).toNat = ai.toNat + 2 ^ 64 - bi.toNat := by
      rw [BitVec.toNat_sub]; omega
    have hnotle : ¬ (bi.toNat + bw.toNat ≤ ai.toNat) := by omega
    have hu2 : (ai - bi).ult bw = false := by
      simp [BitVec.ult, hd1]; omega
    simp only [hu1, hu2, ↓reduceIte, Bool.false_eq_true, hnotle, Prod.mk.injEq]
    refine ⟨?_, by decide⟩
    rw [BitVec.toNat_sub, hd1]; omega
  · have hu1 : ai.ult bi = false := by simp [BitVec.ult]; omega
    have hd1 : (ai - bi).toNat = ai.toNat - bi.toNat := by
      rw [BitVec.toNat_sub]; omega
    by_cases h2 : ai.toNat - bi.toNat < bw.toNat
    · have hu2 : (ai - bi).ult bw = true := by simp [BitVec.ult, hd1, h2]
      have hnotle : ¬ (bi.toNat + bw.toNat ≤ ai.toNat) := by omega
      simp only [hu1, hu2, ↓reduceIte, Bool.false_eq_true, hnotle, Prod.mk.injEq]
      refine ⟨?_, by decide⟩
      rw [BitVec.toNat_sub, hd1]; omega
    · have hu2 : (ai - bi).ult bw = false := by simp [BitVec.ult, hd1]; omega
      have hle : bi.toNat + bw.toNat ≤ ai.toNat := by omega
      simp only [hu1, hu2, ↓reduceIte, Bool.false_eq_true, hle, Prod.mk.injEq]
      refine ⟨?_, by decide⟩
      rw [BitVec.toNat_sub, hd1]; omega

/-- Exact carry-chain step matching `s1 = a + b; c1 = s1 < a; s2 = s1 + c; c2 = s2 < s1;
c' = c1 | c2` against `SatLimbMath.addCarry64`. -/
public theorem bv64_add_carry_step (a b c : BitVec 64) (hc : c.toNat ≤ 1) :
    let s1 : BitVec 64 := a + b
    let c1 : BitVec 64 := if s1.ult a then 1#64 else 0#64
    let s2 : BitVec 64 := s1 + c
    let c2 : BitVec 64 := if s2.ult s1 then 1#64 else 0#64
    let c' : BitVec 64 := c1 ||| c2
    (s2.toNat, c'.toNat) = addCarry64 c.toNat a.toNat b.toNat := by
  have ha := a.isLt; have hb := b.isLt
  dsimp only [addCarry64]
  by_cases h1 : a.toNat + b.toNat < 2 ^ 64
  · have hs1 : (a + b).toNat = a.toNat + b.toNat := by rw [BitVec.toNat_add]; omega
    have hu1 : (a + b).ult a = false := by simp [BitVec.ult, hs1]
    by_cases h2 : a.toNat + b.toNat + c.toNat < 2 ^ 64
    · have hs2 : ((a + b) + c).toNat = a.toNat + b.toNat + c.toNat := by
        rw [BitVec.toNat_add, hs1]; omega
      have hu2 : ((a + b) + c).ult (a + b) = false := by simp [BitVec.ult, hs1, hs2]
      simp only [hu1, hu2, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · rw [hs2]; omega
      · rw [show (0#64 ||| 0#64 : BitVec 64).toNat = 0 from rfl]; omega
    · have hs2 : ((a + b) + c).toNat = a.toNat + b.toNat + c.toNat - 2 ^ 64 := by
        rw [BitVec.toNat_add, hs1]; omega
      have hu2 : ((a + b) + c).ult (a + b) = true := by simp [BitVec.ult, hs1, hs2]; omega
      simp only [hu1, hu2, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]
      refine ⟨?_, ?_⟩
      · rw [hs2]; omega
      · rw [show (0#64 ||| 1#64 : BitVec 64).toNat = 1 from rfl]; omega
  · have hs1 : (a + b).toNat = a.toNat + b.toNat - 2 ^ 64 := by rw [BitVec.toNat_add]; omega
    have hu1 : (a + b).ult a = true := by simp [BitVec.ult, hs1]; omega
    have hs2 : ((a + b) + c).toNat = a.toNat + b.toNat + c.toNat - 2 ^ 64 := by
      rw [BitVec.toNat_add, hs1]; omega
    have hu2 : ((a + b) + c).ult (a + b) = false := by simp [BitVec.ult, hs1, hs2]; omega
    simp only [hu1, hu2, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · rw [hs2]; omega
    · rw [show (1#64 ||| 0#64 : BitVec 64).toNat = 1 from rfl]; omega

/-- Branchless mask select `(d & ~(0 - k)) | (x & (0 - k))` equals `if k = 0 then d else x`. -/
public theorem bv64_mask_select (k d x : BitVec 64) (hk : k = 0#64 ∨ k = 1#64) :
    ((d &&& ~~~(0#64 - k)) ||| (x &&& (0#64 - k))) = if k = 0#64 then d else x := by
  have hones : ∀ v : BitVec 64, v &&& 0xffffffffffffffff#64 = v := fun v => by
    apply BitVec.eq_of_getLsbD_eq; intro i hi
    simp only [BitVec.getLsbD_and, show (0xffffffffffffffff#64 : BitVec 64).getLsbD i = true by
      rw [show (0xffffffffffffffff#64 : BitVec 64) = BitVec.allOnes 64 from rfl,
        BitVec.getLsbD_allOnes]; exact decide_eq_true hi, Bool.and_true]
  rcases hk with rfl | rfl
  · simp only [↓reduceIte, BitVec.sub_zero, BitVec.and_zero, BitVec.or_zero]
    exact hones d
  · have h1 : (0#64 - 1#64 : BitVec 64) = 0xffffffffffffffff#64 := by decide
    have h2 : ~~~(0#64 - 1#64 : BitVec 64) = 0#64 := by decide
    rw [h2, h1]; simp only [BitVec.and_zero, BitVec.zero_or, show (1#64 = 0#64) ↔ False by decide,
      ↓reduceIte]
    exact hones x

/-! ## 6. Shared Region / `array64` / `storeMem` Frame Helpers -/

public theorem sep_region_to_bytes {a : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region a n ⋆ R) m) : ∃ bs : List UInt8, bs.length = n ∧ (Eq (bs.At a) ⋆ R) m := by
  obtain ⟨ml, mr, hu, hd, ⟨bs, hlen, h1⟩, hmr⟩ := sep_iff.mp hm
  exact ⟨bs, hlen, sep_iff.mpr ⟨ml, mr, hu, hd, h1.symm, hmr⟩⟩

public theorem region_to_cell64 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 8 ⋆ R) m) : ∃ v : BitVec 64, (cell64 p v ⋆ R) m := by
  obtain ⟨v, hv⟩ := sep_ex_l.mp (sep_mono (fun _ h => region_to_cell_bits (b := 8) h) hm)
  exact ⟨v, by simpa only [← cell64_eq_cell] using hv⟩

public theorem region_to_array64_n :
    ∀ (n : Nat) (_hn : 8 * n ≤ 2 ^ 64) (p : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64),
      (region p (8 * n) ⋆ R) m →
      ∃ xs : List (BitVec 64), xs.length = n ∧ (array64 p xs ⋆ R) m
  | 0, _, p, R, m, hm => by
    refine ⟨[], rfl, ?_⟩
    simpa only [Nat.mul_zero, region_zero, array64] using hm
  | n + 1, hn, p, R, m, hm => by
    rw [show 8 * (n + 1) = 8 + 8 * n by omega] at hm
    have hsp := region_split_sep (p := p) (a := 8) (b := 8 * n) (by omega) hm
    obtain ⟨v, hv⟩ := region_to_cell64 (by fperm hsp)
    obtain ⟨xs, hxl, hxs⟩ := region_to_array64_n n (by omega) (p + 8#64) (cell64 p v ⋆ R) m
      (by fperm hv)
    refine ⟨v :: xs, by simp [hxl], ?_⟩
    simp only [array64]
    fperm hxs

public theorem region32_to_array64 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 32 ⋆ R) m) :
    ∃ v0 v1 v2 v3 : BitVec 64, (array64 p [v0, v1, v2, v3] ⋆ R) m := by
  obtain ⟨xs, hlen, hxs⟩ := region_to_array64_n 4 (by decide) p R m hm
  rcases xs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | _⟩⟩⟩⟩ <;> try (simp at hlen; done)
  exact ⟨v0, v1, v2, v3, hxs⟩

public theorem region40_to_array64_5 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 40 ⋆ R) m) :
    ∃ v0 v1 v2 v3 v4 : BitVec 64, (array64 p [v0, v1, v2, v3, v4] ⋆ R) m := by
  obtain ⟨xs, hlen, hxs⟩ := region_to_array64_n 5 (by decide) p R m hm
  rcases xs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | _⟩⟩⟩⟩⟩ <;>
    try (simp at hlen; done)
  exact ⟨v0, v1, v2, v3, v4, hxs⟩

public theorem region48_to_array64_6 {p : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p 48 ⋆ R) m) :
    ∃ v0 v1 v2 v3 v4 v5 : BitVec 64, (array64 p [v0, v1, v2, v3, v4, v5] ⋆ R) m := by
  obtain ⟨xs, hlen, hxs⟩ := region_to_array64_n 6 (by decide) p R m hm
  rcases xs with _ | ⟨v0, _ | ⟨v1, _ | ⟨v2, _ | ⟨v3, _ | ⟨v4, _ | ⟨v5, _ | _⟩⟩⟩⟩⟩⟩ <;>
    try (simp at hlen; done)
  exact ⟨v0, v1, v2, v3, v4, v5, hxs⟩

public theorem ecdsa_littleEndian_bytes64 (xs : List (BitVec 64)) :
    littleEndian (bytes64 xs) = limbsVal xs :=
  FiatCrypto.Kit.littleEndian_bytes64 xs

public theorem array64_to_bytes_sep {p : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : 8 * xs.length ≤ 2 ^ 64)
    (hm : (array64 p xs ⋆ R) m) :
    (Eq ((bytes64 xs).At p) ⋆ R) m := by
  rwa [FiatCrypto.Kit.array64_eq_bytes64_At p xs hlen] at hm

public theorem bytes_to_array64_sep {p : BitVec 64} {xs : List (BitVec 64)}
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : 8 * xs.length ≤ 2 ^ 64)
    (hm : (Eq ((bytes64 xs).At p) ⋆ R) m) :
    (array64 p xs ⋆ R) m := by
  rwa [FiatCrypto.Kit.array64_eq_bytes64_At p xs hlen]

public theorem array64_to_region_sep {p : BitVec 64} {xs : List (BitVec 64)} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hl : 8 * xs.length = n) (hn : n ≤ 2 ^ 64)
    (hm : (array64 p xs ⋆ R) m) :
    (region p n ⋆ R) m :=
  eq_At_to_region_sep (by rw [bytes64_length, hl]) (array64_to_bytes_sep (by omega) hm)

public theorem load_cell64_ro {ro : RoState} {p v : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (cell64 p v ⋆ R) m) : loadVal (roLoadMem ro.mem m) i64 p = some v := by
  rw [cell64_eq_cell] at hm
  exact loadVal_roLoadMem_of_mem (loadVal_cell (t := i64) (by decide) hm)

public theorem ecdsaFrameReadable_storeMem {ro : RoState} {m : Mem 64} {R : Mem 64 → Prop}
    {p : BitVec 64} {bs : List UInt8} {t : Ty} {a : BitVec 64} {v : Val t}
    (hst : storeOk m t a) (hfr : EcdsaFrameReadable ro m R p bs) :
    EcdsaFrameReadable ro (storeMem m t a v) R p bs := by
  rcases hfr with hram | ⟨hdisj, hro⟩
  · exact Or.inl hram
  · exact Or.inr ⟨storeMem_inter_eq_empty_of_disjoint hdisj hst, hro⟩

public theorem array64_split_idx :
    ∀ (xs : List (BitVec 64)) (p : BitVec 64) (i : Nat) (hi : i < xs.length)
      (R : Mem 64 → Prop) (m : Mem 64),
      (array64 p xs ⋆ R) m →
      (cell64 (p + BitVec.ofNat 64 (8 * i)) xs[i] ⋆
        (array64 p (xs.take i) ⋆
          array64 (p + BitVec.ofNat 64 (8 * (i + 1))) (xs.drop (i + 1)) ⋆ R)) m
  | [], _, _, hi, _, _, _ => by simp at hi
  | x :: xs, p, 0, _, R, m, hm => by
    simp only [List.getElem_cons_zero, List.take_zero, List.drop_succ_cons, List.drop_zero,
      Nat.mul_zero, Nat.zero_add, Nat.mul_one, BitVec.add_zero, array64] at hm ⊢
    fperm hm
  | x :: xs, p, i + 1, hi, R, m, hm => by
    simp only [array64] at hm
    have hrec := array64_split_idx xs (p + 8#64) i (by simp at hi; omega) (cell64 p x ⋆ R) m
      (by fperm hm)
    have ha1 : p + 8#64 + BitVec.ofNat 64 (8 * i) = p + BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have ha2 : p + 8#64 + BitVec.ofNat 64 (8 * (i + 1)) =
        p + BitVec.ofNat 64 (8 * (i + 2)) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    rw [ha1, ha2] at hrec
    simp only [List.getElem_cons_succ, List.take_succ_cons, List.drop_succ_cons, array64]
    fperm hrec

public theorem array64_join_idx :
    ∀ (xs : List (BitVec 64)) (p : BitVec 64) (i : Nat) (_hi : i < xs.length)
      (v : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64),
      (cell64 (p + BitVec.ofNat 64 (8 * i)) v ⋆
        (array64 p (xs.take i) ⋆
          array64 (p + BitVec.ofNat 64 (8 * (i + 1))) (xs.drop (i + 1)) ⋆ R)) m →
      (array64 p (xs.set i v) ⋆ R) m
  | [], _, _, hi, _, _, _, _ => by simp at hi
  | x :: xs, p, 0, _, v, R, m, hm => by
    simp only [List.set_cons_zero, List.take_zero, List.drop_succ_cons, List.drop_zero,
      Nat.mul_zero, Nat.zero_add, Nat.mul_one, BitVec.add_zero, array64] at hm ⊢
    fperm hm
  | x :: xs, p, i + 1, hi, v, R, m, hm => by
    have ha1 : p + BitVec.ofNat 64 (8 * (i + 1)) = p + 8#64 + BitVec.ofNat 64 (8 * i) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    have ha2 : p + BitVec.ofNat 64 (8 * (i + 2)) =
        p + 8#64 + BitVec.ofNat 64 (8 * (i + 1)) := by
      rw [BitVec.add_assoc]; congr 1
      apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat]; omega
    simp only [List.take_succ_cons, List.drop_succ_cons, array64] at hm
    rw [ha1, ha2] at hm
    have hrec := array64_join_idx xs (p + 8#64) i (by simp at hi; omega) v (cell64 p x ⋆ R) m
      (by fperm hm)
    simp only [List.set_cons_succ, array64]
    fperm hrec

public theorem array64_load_idx {ro : RoState} {p : BitVec 64} {xs : List (BitVec 64)}
    {i : Nat} (hi : i < xs.length) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 p xs ⋆ R) m) :
    loadVal (roLoadMem ro.mem m) i64 (p + BitVec.ofNat 64 (8 * i)) = some xs[i] :=
  load_cell64_ro (array64_split_idx xs p i hi R m hm)

public theorem array64_store_idx {p : BitVec 64} {xs : List (BitVec 64)}
    {i : Nat} (hi : i < xs.length) (v : BitVec 64) {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (array64 p xs ⋆ R) m) :
    storeOk m i64 (p + BitVec.ofNat 64 (8 * i)) ∧
    (array64 p (xs.set i v) ⋆ R) (storeMem m i64 (p + BitVec.ofNat 64 (8 * i)) v) := by
  obtain ⟨hst, hm'⟩ := store_cell64 v (array64_split_idx xs p i hi R m hm)
  exact ⟨hst, array64_join_idx xs p i hi v R _ hm'⟩

/-! ## 7. `cpp0_rodata!` Stack-Allocation Zero-Init Peelers (`wpRoInd`) -/

public theorem store_region_off_u64 {p : BitVec 64} {n off : Nat}
    (hfit : off + 8 ≤ n) (hn : n ≤ 2 ^ 64) (v : BitVec 64)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region p n ⋆ R) m) :
    storeOk m i64 (p + BitVec.ofNat 64 off) ∧
      (region p n ⋆ R) (storeMem m i64 (p + BitVec.ofNat 64 off) v) := by
  have h1 : (region p off ⋆ region (p + BitVec.ofNat 64 off) (n - off) ⋆ R) m := by
    rw [show n = off + (n - off) by omega] at hm
    exact region_split_sep (p := p) (a := off) (b := n - off) (by omega) hm
  have h2 : (region (p + BitVec.ofNat 64 off) 8 ⋆
      (region (p + BitVec.ofNat 64 off + 8#64) (n - off - 8) ⋆ (region p off ⋆ R))) m := by
    have h1' : (region (p + BitVec.ofNat 64 off) (8 + (n - off - 8)) ⋆ (region p off ⋆ R)) m := by
      rw [show 8 + (n - off - 8) = n - off by omega]; fperm h1
    have hsp := region_split_sep (p := p + BitVec.ofNat 64 off) (a := 8) (b := n - off - 8)
      (by omega) h1'
    fperm hsp
  obtain ⟨v0, hv0⟩ := region_to_cell64 h2
  obtain ⟨hst, hm'⟩ := store_cell64 v hv0
  have hreg1 : (region (p + BitVec.ofNat 64 off) 8 ⋆
      (region (p + BitVec.ofNat 64 off + 8#64) (n - off - 8) ⋆ (region p off ⋆ R)))
      (storeMem m i64 (p + BitVec.ofNat 64 off) v) :=
    sep_mono (fun _ h => cell_to_region (b := 8) (by simpa only [cell64_eq_cell] using h)) hm'
  have hmerge1 : (region (p + BitVec.ofNat 64 off) (n - off) ⋆ (region p off ⋆ R))
      (storeMem m i64 (p + BitVec.ofNat 64 off) v) := by
    rw [show n - off = 8 + (n - off - 8) by omega,
      region_split (a := p + BitVec.ofNat 64 off) (by omega)]
    fperm hreg1
  have hmerge2 : (region p n ⋆ R) (storeMem m i64 (p + BitVec.ofNat 64 off) v) := by
    rw [show n = off + (n - off) by omega, region_split (a := p) (by omega)]
    fperm hmerge1
  exact ⟨hst, hmerge2⟩

public theorem store_region_off_u8 {p : BitVec 64} {n off : Nat}
    (hfit : off + 1 ≤ n) (hn : n < 2 ^ 64) (v : BitVec 8)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (region p n ⋆ R) m) :
    storeOk m i8 (p + BitVec.ofNat 64 off) ∧
      (region p n ⋆ R) (storeMem m i8 (p + BitVec.ofNat 64 off) v) := by
  obtain ⟨bs, hlen, hbm⟩ := sep_region_to_bytes hm
  obtain ⟨hst, hm'⟩ := Base.store_byte_off p bs n off v R m hlen (by omega) hn hbm
  exact ⟨hst, eq_At_to_region_sep (by simp [hlen]) hm'⟩

@[expose] public def ecdsaZeroU64From {rs : List Ty} (p : Val i64) (off : Nat) :
    Nat → Expr Val Cont rs → Expr Val Cont rs
  | 0, k => k
  | n + 1, k =>
    .let_ { sig := [i64, i64], code := OpCode.add i64,
            args := (Arg.var p, Arg.imm (BitVec.ofNat 64 off), ()) } fun q =>
    .store (t := i64) (Arg.imm 0#64) (Arg.var q.fst) (ecdsaZeroU64From p (off + 8) n k)

private theorem wpRoInd_zero_u64_0 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    {k : Expr Val Cont rs} (hm : (region p n ⋆ R) m) (hdisj : m.inter ro.mem = ∅)
    (h8 : 8 ≤ n) (hn : n ≤ 2 ^ 64)
    (hk : ∀ m', (region p n ⋆ R) m' → m'.inter ro.mem = ∅ → wpRoInd ro Γ Ψ Q X k m') :
    wpRoInd ro Γ Ψ Q X (.store (t := i64) (Arg.imm 0#64) (Arg.var p) k) m := by
  have hst := store_region_off_u64 (off := 0) (by omega) hn 0#64 hm
  rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hst
  exact ⟨hst.1, hk _ hst.2 (storeMem_inter_eq_empty_of_disjoint hdisj hst.1)⟩

private theorem wpRoInd_zero_u64_off {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p : BitVec 64} {n : Nat} {off : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} {k : Expr Val Cont rs}
    (hm : (region p n ⋆ R) m) (hdisj : m.inter ro.mem = ∅) (hfit : off.toNat + 8 ≤ n)
    (hn : n ≤ 2 ^ 64)
    (hk : ∀ m', (region p n ⋆ R) m' → m'.inter ro.mem = ∅ → wpRoInd ro Γ Ψ Q X k m') :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var p, Arg.imm off, ()) } fun q =>
       .store (t := i64) (Arg.imm 0#64) (Arg.var q.fst) k) m := by
  dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, i64]
  have hst := store_region_off_u64 (off := off.toNat) hfit hn 0#64 hm
  rw [show BitVec.ofNat 64 off.toNat = off by simp] at hst
  exact ⟨hst.1, hk _ hst.2 (storeMem_inter_eq_empty_of_disjoint hdisj hst.1)⟩

private theorem wpRoInd_zeroU64From {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p : BitVec 64} {sz : Nat} {R : Mem 64 → Prop}
    {k : Expr Val Cont rs} :
    ∀ {off cnt : Nat} {m : Mem 64},
      (region p sz ⋆ R) m → m.inter ro.mem = ∅ → off + 8 * cnt ≤ sz → sz ≤ 2 ^ 64 →
      (∀ m', (region p sz ⋆ R) m' → m'.inter ro.mem = ∅ → wpRoInd ro Γ Ψ Q X k m') →
      wpRoInd ro Γ Ψ Q X (ecdsaZeroU64From p off cnt k) m
  | _, 0, _, hm, hdisj, _, _, hk => hk _ hm hdisj
  | off, cnt + 1, _, hm, hdisj, hfit, hsz, hk =>
    wpRoInd_zero_u64_off hm hdisj
      (by simp [Nat.mod_eq_of_lt (by omega : off < 2 ^ 64)]; omega) hsz
      fun _ h1 hd1 => wpRoInd_zeroU64From h1 hd1 (by omega) hsz hk

private theorem wpRoInd_sa_zeroU64 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    {sz al cnt : Nat} {Q : Post rs} {X : XPost} {H : Mem 64 → Prop} {m : Mem 64}
    {b : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    (hm : H m) (hok : StackAllocOk sz al) (hdisj : m.inter ro.mem = ∅)
    (hfit : 8 + 8 * cnt ≤ sz) (hsz : sz ≤ 2 ^ 64)
    (hb : ∀ p m1, (region p sz ⋆ H) m1 → m1.inter ro.mem = ∅ → ∀ d : Cont ts,
      (∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p sz) m_out →
        (∀ m', H' m' → wpRoInd ro Γ Ψ Q X (k res) m') → d res m_out) →
      wpRoInd ro Γ Ψ (fun r m_out => ∃ m', (Eq m' ⋆ region p sz) m_out ∧ Q r m')
        (fun g cs xs m_out => (X g cs xs ⋆ region p sz) m_out) (b p d) m1) :
    wpRoInd ro Γ Ψ Q X (.stackalloc sz al (fun p d =>
      .store (t := i64) (Arg.imm 0#64) (Arg.var p) (ecdsaZeroU64From p 8 cnt (b p d))) k) m :=
  wpRoInd_sa_region hm hok hdisj fun p _ h0 hd0 d hd =>
    wpRoInd_zero_u64_0 h0 hd0 (by omega) hsz fun _ h1 hd1 =>
      wpRoInd_zeroU64From h1 hd1 (by omega) hsz fun _ h2 hd2 => hb p _ h2 hd2 d hd

public theorem wpRoInd_sa_z1 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    (sz cnt : Nat) {Q : Post rs} {X : XPost} {H : Mem 64 → Prop} {m : Mem 64}
    {b : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    (hm : H m) (hdisj : m.inter ro.mem = ∅)
    (hb : ∀ p m1, (region p sz ⋆ H) m1 → m1.inter ro.mem = ∅ → ∀ d : Cont ts,
      (∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p sz) m_out →
        (∀ m', H' m' → wpRoInd ro Γ Ψ Q X (k res) m') → d res m_out) →
      wpRoInd ro Γ Ψ (fun r m_out => ∃ m', (Eq m' ⋆ region p sz) m_out ∧ Q r m')
        (fun g cs xs m_out => (X g cs xs ⋆ region p sz) m_out) (b p d) m1)
    (hfit : 8 + 8 * cnt ≤ sz := by decide) (hsz : sz < 2 ^ 31 := by decide) :
    wpRoInd ro Γ Ψ Q X (.stackalloc sz 1 (fun p d =>
      .store (t := i64) (Arg.imm 0#64) (Arg.var p) (ecdsaZeroU64From p 8 cnt (b p d))) k) m :=
  wpRoInd_sa_zeroU64 hm ⟨by decide, ⟨16, rfl⟩, hsz⟩ hdisj hfit (by omega) hb

public theorem wpRoInd_sa_z8 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    (sz cnt : Nat) {Q : Post rs} {X : XPost} {H : Mem 64 → Prop} {m : Mem 64}
    {b : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    (hm : H m) (hdisj : m.inter ro.mem = ∅)
    (hb : ∀ p m1, (region p sz ⋆ H) m1 → m1.inter ro.mem = ∅ → ∀ d : Cont ts,
      (∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p sz) m_out →
        (∀ m', H' m' → wpRoInd ro Γ Ψ Q X (k res) m') → d res m_out) →
      wpRoInd ro Γ Ψ (fun r m_out => ∃ m', (Eq m' ⋆ region p sz) m_out ∧ Q r m')
        (fun g cs xs m_out => (X g cs xs ⋆ region p sz) m_out) (b p d) m1)
    (hfit : 8 + 8 * cnt ≤ sz := by decide) (hsz : sz < 2 ^ 31 := by decide) :
    wpRoInd ro Γ Ψ Q X (.stackalloc sz 8 (fun p d =>
      .store (t := i64) (Arg.imm 0#64) (Arg.var p) (ecdsaZeroU64From p 8 cnt (b p d))) k) m :=
  wpRoInd_sa_zeroU64 hm ⟨by decide, ⟨2, rfl⟩, hsz⟩ hdisj hfit (by omega) hb

public theorem wpRoInd_sa_z8_zeros {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    (cnt : Nat) {Q : Post rs} {X : XPost} {H : Mem 64 → Prop} {m : Mem 64}
    {b : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    (hm : H m) (hdisj : m.inter ro.mem = ∅)
    (hb : ∀ p m1, (array64 p (List.replicate (cnt + 1) 0#64) ⋆ H) m1 →
      m1.inter ro.mem = ∅ → ∀ d : Cont ts,
      (∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p (8 * (cnt + 1))) m_out →
        (∀ m', H' m' → wpRoInd ro Γ Ψ Q X (k res) m') → d res m_out) →
      wpRoInd ro Γ Ψ (fun r m_out => ∃ m', (Eq m' ⋆ region p (8 * (cnt + 1))) m_out ∧ Q r m')
        (fun g cs xs m_out => (X g cs xs ⋆ region p (8 * (cnt + 1))) m_out) (b p d) m1)
    (hsz : 8 * (cnt + 1) < 2 ^ 31 := by decide) :
    wpRoInd ro Γ Ψ Q X (.stackalloc (8 * (cnt + 1)) 8 (fun p d =>
      .store (t := i64) (Arg.imm 0#64) (Arg.var p) (ecdsaZeroU64From p 8 cnt (b p d))) k) m := by
  refine wpRoInd_sa_region hm ⟨by decide, ⟨2, rfl⟩, hsz⟩ hdisj fun p m0 h0 hd0 d hd => ?_
  obtain ⟨xs0, hxsL, hxs⟩ := region_to_array64_n (cnt + 1) (by omega) p H m0 h0
  obtain ⟨hst0, hxs1⟩ := array64_store_idx (i := 0) (by omega) 0#64 hxs
  rw [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at hst0 hxs1
  refine ⟨hst0, ?_⟩
  let Q' : Post rs := fun r m_out => ∃ m', (Eq m' ⋆ region p (8 * (cnt + 1))) m_out ∧ Q r m'
  let X' : XPost := fun g cs xs m_out => (X g cs xs ⋆ region p (8 * (cnt + 1))) m_out
  have hgo : ∀ (j : Nat) (cur : List (BitVec 64)) (ml : Mem 64),
      j ≤ cnt → cur.length = cnt + 1 → cur.take (cnt + 1 - j) = List.replicate (cnt + 1 - j) 0#64 →
      (array64 p cur ⋆ H) ml → ml.inter ro.mem = ∅ →
      wpRoInd ro Γ Ψ Q' X' (ecdsaZeroU64From p (8 * (cnt + 1 - j)) j (b p d)) ml := by
    intro j; induction j with
    | zero =>
      intro cur ml _ hcl hpref hml hmd
      rw [Nat.sub_zero] at hpref
      rw [← hcl, List.take_length] at hpref
      rw [hpref, hcl] at hml
      exact hb p ml hml hmd d hd
    | succ j ih =>
      intro cur ml hj hcl hpref hml hmd
      dsimp only [ecdsaZeroU64From, wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, i64]
      let idx := cnt + 1 - (j + 1)
      have hidx : idx < cur.length := by omega
      obtain ⟨hst, hm'⟩ := array64_store_idx (i := idx) hidx 0#64 hml
      refine ⟨hst, ?_⟩
      have hoff : 8 * idx + 8 = 8 * (cnt + 1 - j) := by omega
      rw [hoff]
      refine ih (cur.set idx 0#64) _ (by omega) (by simp [hcl]) ?_ hm'
        (storeMem_inter_eq_empty_of_disjoint hmd hst)
      have hnext : cnt + 1 - j = idx + 1 := by omega
      rw [hnext, List.take_succ_eq_append_getElem (by simp [hcl]; omega),
        List.take_set_of_le (Nat.le_refl idx), hpref, List.getElem_set_self,
        List.replicate_succ']
  have hpref0 : (xs0.set 0 0#64).take 1 = List.replicate 1 0#64 := by
    cases xs0 with
    | nil => simp at hxsL
    | cons _ _ => rfl
  have hsub : cnt + 1 - cnt = 1 := by omega
  dsimp only [wpRoInd, Arg.val]
  have hgoal := hgo cnt (xs0.set 0 0#64) _ (Nat.le_refl cnt) (by simp [hxsL])
    (by rw [hsub]; exact hpref0) hxs1 (storeMem_inter_eq_empty_of_disjoint hd0 hst0)
  rw [show 8 * (cnt + 1 - cnt) = 8 by omega] at hgoal
  exact hgoal

public theorem wpRoInd_zero_bytes_loop_reg {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {rs : List Ty} {Q : Post rs} {X : XPost} {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop}
    {m : Mem 64} {cont : Expr Val Cont rs} (hn : n < 2 ^ 64)
    (hm : (region p n ⋆ R) m) (hdisj : m.inter ro.mem = ∅)
    (hk : ∀ m', (region p n ⋆ R) m' → m'.inter ro.mem = ∅ → wpRoInd ro Γ Ψ Q X cont m') :
    wpRoInd ro Γ Ψ Q X (.group (sig := [[i64]])
      (fun Js => Blocks.cons (fun p_1 =>
        Expr.let_ { sig := [i64, i64], code := OpCode.cmp CmpOp.ult i64 Ty.bool rfl,
                    args := (Arg.var p_1.fst, Arg.imm (BitVec.ofNat 64 n), ()) } fun p_2 =>
        Expr.jnz (Arg.var p_2.fst)
          (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                       args := (Arg.var p, Arg.var p_1.fst, ()) } fun p_a =>
           Expr.store (t := i8) (Arg.imm 0#8) (Arg.var p_a.fst)
             (Expr.let_ { sig := [i64, i64], code := OpCode.add i64,
                          args := (Arg.var p_1.fst, Arg.imm 1#64, ()) } fun p_i =>
              Expr.jump Js.fst (Arg.var p_i.fst, ())))
          cont) Blocks.nil)
      (fun Js => Expr.jump Js.fst (Arg.imm 0#64, ()))) m := by
  refine wpRoInd_loop_mem (α := Nat) (proj := fun i => (BitVec.ofNat 64 i, ()))
    (μ := fun i => n - i)
    (Inv := fun i ml => i ≤ n ∧ (region p n ⋆ R) ml ∧ ml.inter ro.mem = ∅)
    (hentry := fun J hJ => by
      dsimp only [wpRoInd, vals, Arg.val]; exact hJ 0 m ⟨Nat.zero_le n, hm, hdisj⟩)
    (hbody := fun J i ml ⟨hi, hml, hmd⟩ ih => by
      dsimp only [Blocks.get, wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
        CmpOp.evalBits, i64]
      constructor
      · intro hlt
        have hilt : i < n := by
          change (BitVec.ofNat 64 i).ult (BitVec.ofNat 64 n) = true at hlt
          simp only [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : i < 2 ^ 64),
            Nat.mod_eq_of_lt hn, decide_eq_true_eq] at hlt; exact hlt
        obtain ⟨hst, hm'⟩ := store_region_off_u8 (off := i) (by omega) (by omega) 0#8 hml
        refine ⟨hst, ?_⟩
        have hadd : BitVec.ofNat 64 i + 1#64 = BitVec.ofNat 64 (i + 1) := by
          apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat,
            Nat.mod_eq_of_lt (by omega : i < 2 ^ 64), Nat.mod_eq_of_lt (by omega : i + 1 < 2 ^ 64)]
        have hgoal := ih (i + 1) _ (by omega)
          ⟨by omega, hm', storeMem_inter_eq_empty_of_disjoint hmd hst⟩
        dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, i8, i64]
        rw [← hadd] at hgoal; simpa [i8, i64] using hgoal
      · intro _; exact hk ml hml hmd)

public theorem sep_inter_empty_l {A B : Mem 64 → Prop} {m roM : Mem 64}
    (h : (A ⋆ B) m) (hd : m.inter roM = ∅) :
    ((fun m1 => A m1 ∧ m1.inter roM = ∅) ⋆ B) m := by
  obtain ⟨ml, mr, hu, hdj, hml, hmr⟩ := sep_iff.mp h
  refine sep_iff.mpr ⟨ml, mr, hu, hdj, ⟨hml, ?_⟩, hmr⟩
  apply Std.ExtHashMap.ext_getElem?; intro k
  have hn : (m.inter roM)[k]? = none := by rw [hd]; simp
  by_cases hkr : k ∈ roM
  · simp [Std.ExtHashMap.getElem?_inter, hkr] at hn ⊢
    intro hkl; apply hn; rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
    exact Or.inl hkl
  · simp [hkr]

public theorem sep_inter_empty_replace {roM m1 m2 mF : Mem 64} {p : BitVec 64}
    {bs1 bs2 : List UInt8} (hl : bs1.length = bs2.length) (hd1 : m1.inter roM = ∅)
    (h1 : (Eq (bs1.At p) ⋆ Eq mF) m1) (h2 : (Eq (bs2.At p) ⋆ Eq mF) m2) :
    m2.inter roM = ∅ := by
  obtain ⟨a1, b1, hu1, _, ha1, hb1⟩ := sep_iff.mp h1
  obtain ⟨a2, b2, hu2, _, ha2, hb2⟩ := sep_iff.mp h2
  apply Std.ExtHashMap.ext_getElem?; intro k
  have hn : (m1.inter roM)[k]? = none := by rw [hd1]; simp
  by_cases hkr : k ∈ roM
  · simp [Std.ExtHashMap.getElem?_inter, hkr] at hn ⊢
    intro hk2
    rw [← hu2, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff] at hk2
    apply hn; rw [← hu1, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]
    rcases hk2 with hka | hkb
    · left; rw [← ha2] at hka; rw [← ha1]
      obtain ⟨j, hj, rfl⟩ := (mem_At_iff _ _ _).mp hka
      exact (mem_At_iff _ _ _).mpr ⟨j, by omega, rfl⟩
    · exact Or.inr (hb1 ▸ hb2 ▸ hkb)
  · simp [hkr]

public theorem array64_det {p : BitVec 64} {xs : List (BitVec 64)} {m1 m2 : Mem 64}
    (hl : 8 * xs.length ≤ 2 ^ 64) (h1 : array64 p xs m1) (h2 : array64 p xs m2) : m1 = m2 := by
  have hb1 := array64_to_bytes_sep hl (by rw [sep_emp]; exact h1)
  have hb2 := array64_to_bytes_sep hl (by rw [sep_emp]; exact h2)
  rw [sep_emp] at hb1 hb2
  exact hb1.symm.trans hb2

public theorem sep_array64_eq_det {p : BitVec 64} {xs : List (BitVec 64)} {m0 m1 m2 : Mem 64}
    (hl : 8 * xs.length ≤ 2 ^ 64)
    (h0 : (array64 p xs ⋆ Eq m0) m1) (h2 : (array64 p xs ⋆ Eq m0) m2) : m1 = m2 := by
  obtain ⟨a1, b1, hu1, _, ha1, hb1⟩ := sep_iff.mp h0
  obtain ⟨a2, b2, hu2, _, ha2, hb2⟩ := sep_iff.mp h2
  rw [← hu1, ← hu2, array64_det hl ha1 ha2, ← hb1, ← hb2]

public theorem ecdsa_littleEndian_reverse_eq_beToNat (bs : List UInt8) :
    littleEndian bs.reverse = ecdsaBeToNat bs := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
    rw [List.reverse_cons, littleEndian_append, List.length_reverse, ih, ecdsaBeToNat_cons]
    simp only [littleEndian, Nat.mul_zero, Nat.add_zero]
    rw [show (2 : Nat) ^ (8 * tl.length) = 256 ^ tl.length by rw [Nat.pow_mul],
      Nat.mul_comm, Nat.add_comm]

public theorem ecdsa_bytes32_to_array64_val {p : BitVec 64} {bs : List UInt8} {F : Mem 64 → Prop}
    {m : Mem 64} (hlen : bs.length = 32) (hm : (Eq (bs.At p) ⋆ F) m) :
    ∃ xs : List (BitVec 64), xs.length = 4 ∧ bytes64 xs = bs ∧ limbsVal xs = littleEndian bs ∧
      (array64 p xs ⋆ F) m := by
  have hxs := FiatCrypto.Kit.bytes64_decodeLimbs64 4 bs (by omega)
  refine ⟨FiatCrypto.Kit.decodeLimbs64 4 bs, FiatCrypto.Kit.decodeLimbs64_length 4 bs, hxs, ?_, ?_⟩
  · rw [← ecdsa_littleEndian_bytes64, hxs]
  · exact bytes_to_array64_sep (by rw [FiatCrypto.Kit.decodeLimbs64_length]; decide)
      (by rwa [hxs])

public theorem ecdsa_bytes64_eq_iff_limbsVal_eq {xs ys : List (BitVec 64)}
    (hx : xs.length = 4) (hy : ys.length = 4) :
    bytes64 xs = bytes64 ys ↔ limbsVal xs = limbsVal ys := by
  constructor
  · intro h
    rw [← ecdsa_littleEndian_bytes64 xs, ← ecdsa_littleEndian_bytes64 ys, h]
  · intro h
    have h2 : bytes64 xs = decodeBytesAux (limbsVal xs) 32 := by
      have hlen : (bytes64 xs).length = 32 := by rw [bytes64_length, hx]
      have heq := (decodeBytesAux_eq_iff (limbsVal xs) (bytes64 xs)).mpr (by
        rw [← ecdsa_littleEndian_bytes64]; exact Nat.mod_eq_of_lt (littleEndian_lt _))
      rw [hlen] at heq; exact heq.symm
    have h3 : bytes64 ys = decodeBytesAux (limbsVal ys) 32 := by
      have hlen : (bytes64 ys).length = 32 := by rw [bytes64_length, hy]
      have heq := (decodeBytesAux_eq_iff (limbsVal ys) (bytes64 ys)).mpr (by
        rw [← ecdsa_littleEndian_bytes64]; exact Nat.mod_eq_of_lt (littleEndian_lt _))
      rw [hlen] at heq; exact heq.symm
    rw [h2, h3, h]

public theorem ecdsa_bytes64_eq_zeros_iff {zs : List (BitVec 64)} (hz : zs.length = 4) :
    bytes64 zs = List.replicate 32 (0 : UInt8) ↔ limbsVal zs = 0 := by
  have hz4 : List.replicate 32 (0 : UInt8) = bytes64 [0#64, 0#64, 0#64, 0#64] := by decide
  rw [hz4, ecdsa_bytes64_eq_iff_limbsVal_eq hz rfl]
  simp [limbsVal]

public theorem ecdsa_stackalloc_nonnull {ro : RoState} {m mA : Mem 64} {p : BitVec 64}
    {n : Nat} (hn : 0 < n) (hres : ecdsaNullReserved ro m)
    (hmA : (region p n ⋆ Eq m) mA) (hdisjA : mA.inter ro.mem = ∅) : p ≠ 0#64 := by
  intro hp0; subst hp0
  obtain ⟨bs, hlen, hAt⟩ := sep_region_to_bytes hmA
  obtain ⟨ml, mr, hu, hd, hml, hmr⟩ := sep_iff.mp hAt
  subst hmr
  have h0in : (0#64 : BitVec 64) ∈ ml := by
    rw [← hml]; exact (mem_At_iff bs 0#64 0#64).mpr ⟨0, by omega, by simp⟩
  rcases hres with h0m | h0ro
  · have hnone : (ml.inter m)[0#64]? = none := by rw [hd]; simp
    simp [Std.ExtHashMap.getElem?_inter, h0m] at hnone; exact hnone h0in
  · have h0A : (0#64 : BitVec 64) ∈ mA := by
      rw [← hu, Std.ExtHashMap.union_eq, Std.ExtHashMap.mem_union_iff]; exact Or.inl h0in
    have hnone : (mA.inter ro.mem)[0#64]? = none := by rw [hdisjA]; simp
    simp [Std.ExtHashMap.getElem?_inter, h0ro] at hnone; exact hnone h0A

public theorem wpRoInd_sa_z1_tail1 {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs ts : List Ty}
    (cnt : Nat) {Q : Post rs} {X : XPost} {H : Mem 64 → Prop} {m : Mem 64}
    {b : Val i64 → Cont ts → Expr Val Cont rs} {k : Tup Val ts → Expr Val Cont rs}
    (hm : H m) (hdisj : m.inter ro.mem = ∅)
    (hb : ∀ p m1, (region p (8 * (cnt + 1) + 1) ⋆ H) m1 → m1.inter ro.mem = ∅ → ∀ d : Cont ts,
      (∀ res m_out (H' : Mem 64 → Prop), (H' ⋆ region p (8 * (cnt + 1) + 1)) m_out →
        (∀ m', H' m' → wpRoInd ro Γ Ψ Q X (k res) m') → d res m_out) →
      wpRoInd ro Γ Ψ (fun r m_out => ∃ m', (Eq m' ⋆ region p (8 * (cnt + 1) + 1)) m_out ∧ Q r m')
        (fun g cs xs m_out => (X g cs xs ⋆ region p (8 * (cnt + 1) + 1)) m_out) (b p d) m1)
    (hsz : 8 * (cnt + 1) + 1 < 2 ^ 31 := by decide) :
    wpRoInd ro Γ Ψ Q X (.stackalloc (8 * (cnt + 1) + 1) 1 (fun p d =>
      .store (t := i64) (Arg.imm 0#64) (Arg.var p)
        (ecdsaZeroU64From p 8 cnt
          (.let_ { sig := [i64, i64], code := OpCode.add i64,
                   args := (Arg.var p, Arg.imm (BitVec.ofNat 64 (8 * (cnt + 1))), ()) } fun q =>
           .store (t := i8) (Arg.imm 0#8) (Arg.var q.fst) (b p d)))) k) m := by
  refine wpRoInd_sa_region hm ⟨by decide, ⟨16, rfl⟩, hsz⟩ hdisj fun p _ h0 hd0 d hd => ?_
  refine wpRoInd_zero_u64_0 h0 hd0 (by omega) (by omega) fun _ h1 hd1 => ?_
  refine wpRoInd_zeroU64From h1 hd1 (by omega) (by omega) fun _ h2 hd2 => ?_
  dsimp only [wpRoInd, op2, Op.wp, OpCode.wp, vals, Arg.val, lift2, i8, i64]
  have hst := store_region_off_u8 (off := 8 * (cnt + 1)) (by omega) (by omega) 0#8 h2
  exact ⟨hst.1, hb p _ hst.2 (storeMem_inter_eq_empty_of_disjoint hd2 hst.1) d hd⟩

public theorem region_to_wsMem : ∀ (n : Nat) (p : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64),
    32 * n ≤ 2 ^ 64 → (region p (32 * n) ⋆ R) m → (wsMem n p ⋆ R) m
  | 0, p, _, _, _, hm => by
    unfold wsMem
    exact sep_mono (fun m0 h0 => region_len0 p 0 rfl m0 h0) hm
  | n + 1, p, R, m, hle, hm => by
    unfold wsMem
    have hsp : region p (32 * (n + 1)) = (region p 32 ⋆ region (p + 32#64) (32 * n)) := by
      have h := region_split (a := p) (n1 := 32) (n2 := 32 * n) (by omega)
      rw [show 32 + 32 * n = 32 * (n + 1) by omega] at h; exact h
    rw [hsp] at hm
    obtain ⟨a0, a1, a2, a3, h1⟩ := region32_to_array64 (by fperm hm : (region p 32 ⋆ _) m)
    have hfe : (feAny p ⋆ (region (p + 32#64) (32 * n) ⋆ R)) m :=
      sep_mono (fun _ h => ⟨[a0, a1, a2, a3], rfl, h⟩) h1
    have hrec := region_to_wsMem n (p + 32#64) (feAny p ⋆ R) m (by omega) (by fperm hfe)
    fperm hrec

public theorem wsMem_to_region : ∀ (n : Nat) (p : BitVec 64) (R : Mem 64 → Prop) (m : Mem 64),
    32 * n ≤ 2 ^ 64 → (wsMem n p ⋆ R) m → (region p (32 * n) ⋆ R) m
  | 0, p, _, _, _, hm => by
    unfold wsMem at hm
    exact sep_mono (fun m0 h0 => region_zero_of_emp p 0 rfl m0 h0) hm
  | n + 1, p, R, m, hle, hm => by
    unfold wsMem at hm
    have hfeToR : ∀ mx, feAny p mx → region p 32 mx := by
      rintro mx ⟨xs, hxl, hxa⟩
      have h1 := array64_to_region_sep (p := p) (xs := xs) (R := emp) (by rw [hxl]) (by decide)
        (by simpa [sep_emp] using hxa)
      simpa [sep_emp] using h1
    have h1 : (region p 32 ⋆ (wsMem n (p + 32#64) ⋆ R)) m := sep_mono hfeToR (by fperm hm)
    have h2 := wsMem_to_region n (p + 32#64) (region p 32 ⋆ R) m (by omega) (by fperm h1)
    have hsp : region p (32 * (n + 1)) = (region p 32 ⋆ region (p + 32#64) (32 * n)) := by
      have h := region_split (a := p) (n1 := 32) (n2 := 32 * n) (by omega)
      rw [show 32 + 32 * n = 32 * (n + 1) by omega] at h; exact h
    rw [hsp]; fperm h2

public theorem ecdsa_be32_swap_step {ro : RoState} {Γ : Env} {X : XPost}
    {dst src : BitVec 64} {bs : List UInt8} {A : Mem 64 → Prop} {m m0 : Mem 64}
    (hSwap : Γ.Has "p256_be32_swap" p256Be32SwapSpec)
    (hbsL : bs.length = 32) (hread : EcdsaRamReadable m src bs)
    (hm0 : (region dst 32 ⋆ A ⋆ Eq m) m0) (hdisj : m0.inter ro.mem = ∅) :
    ∃ P E,
      Γ "p256_be32_swap" [i64, i64] [] (dst, src, ()) m0 P E ∧
      (∀ r m1, P r m1 → (Eq (bs.reverse.At dst) ⋆ A ⋆ Eq m) m1 ∧ m1.inter ro.mem = ∅) ∧
      (∀ g cs xs m1, E g cs xs m1 → X g cs xs m1) := by
  obtain ⟨R0, hR0⟩ := hread
  obtain ⟨ml, mr, hu, hd, hml, _⟩ := sep_iff.mp hR0
  obtain ⟨mF, hmFEq, hmFP⟩ := sep_exists_split (by fperm hm0 : ((A ⋆ Eq m) ⋆ region dst 32) m0)
  obtain ⟨oldBs, holdL, hmAt⟩ := sep_region_to_bytes (by fperm hmFEq : (region dst 32 ⋆ Eq mF) m0)
  have hmSp : (Eq (oldBs.At dst) ⋆ Eq (bs.At src) ⋆ (A ⋆ Eq mr)) m0 := by
    have hEqM : (Eq (bs.At src) ⋆ Eq mr) m := sep_iff.mpr ⟨ml, mr, hu, hd, hml, rfl⟩
    have h1 := sep_subst_eq_l (by fperm hmFEq : (Eq mF ⋆ region dst 32) m0) hmFP
    have h2 := sep_subst_eq_l (by fperm h1 : (Eq m ⋆ (A ⋆ region dst 32)) m0) hEqM
    have h3 : (Eq (oldBs.At dst) ⋆ (A ⋆ (Eq (bs.At src) ⋆ Eq mr))) m0 := by
      have h4 := sep_subst_eq_l (by fperm hmAt : (Eq mF ⋆ Eq (oldBs.At dst)) m0) hmFP
      have h5 := sep_subst_eq_l (by fperm h4 : (Eq m ⋆ (A ⋆ Eq (oldBs.At dst))) m0) hEqM
      fperm h5
    fperm h3
  have hRecM : ∀ mx, (Eq (bs.At src) ⋆ Eq mr) mx → Eq m mx := by
    intro mx hmx
    obtain ⟨a, b, hu', _, ha, hb⟩ := sep_iff.mp hmx
    exact show m = mx by rw [← hu, ← hu', ← ha, hml, ← hb]
  -- Wait: keep `mF` directly by splitting `mF = A ⋆ m = A ⋆ src ⋆ mr`!
  obtain ⟨mA, hmAEq, hmAP⟩ := sep_exists_split (by fperm hmFP : (A ⋆ Eq m) mF)
  have hmF_sp : (Eq (bs.At src) ⋆ (Eq mA ⋆ Eq mr)) mF := by
    have hEqM : (Eq (bs.At src) ⋆ Eq mr) m := sep_iff.mpr ⟨ml, mr, hu, hd, hml, rfl⟩
    have h := sep_subst_eq_l (by fperm hmAEq : (Eq m ⋆ Eq mA) mF) hEqM; fperm h
  have hmAtSp : (Eq (oldBs.At dst) ⋆ Eq (bs.At src) ⋆ (Eq mA ⋆ Eq mr)) m0 := by
    have h := sep_subst_eq_l (by fperm hmAt : (Eq mF ⋆ Eq (oldBs.At dst)) m0) hmF_sp; fperm h
  have hRecF : ∀ mx, (Eq (bs.At src) ⋆ (Eq mA ⋆ Eq mr)) mx → Eq mF mx := by
    intro mx hmx
    obtain ⟨a1, b1, hu1, _, ha1, hb1⟩ := sep_iff.mp hmF_sp
    obtain ⟨a2, b2, hu2, _, ha2, hb2⟩ := sep_iff.mp hmx
    obtain ⟨c1, d1, huc1, _, hc1, hd1⟩ := sep_iff.mp hb1
    obtain ⟨c2, d2, huc2, _, hc2, hd2⟩ := sep_iff.mp hb2
    exact show mF = mx by
      rw [← hu1, ← hu2, ← ha1, ← ha2, ← huc1, ← huc2, ← hc1, ← hc2, ← hd1, ← hd2]
  refine ⟨fun _ m1 => (Eq (bs.reverse.At dst) ⋆ Eq (bs.At src) ⋆ (Eq mA ⋆ Eq mr)) m1, X,
    hSwap _ _ _ _ (Or.inl ⟨oldBs, bs, Eq mA ⋆ Eq mr, holdL, hbsL, hmAtSp, fun _ h => h⟩),
    fun ⟨⟩ m1 hm1 => by
      dsimp only at hm1
      have hm1F : (Eq (bs.reverse.At dst) ⋆ Eq mF) m1 :=
        sep_mono_r hRecF (by fperm hm1)
      have hd1 := sep_inter_empty_replace (by rw [holdL, List.length_reverse, hbsL]) hdisj hmAt hm1F
      have hm1' := sep_subst_eq_l (by fperm hm1F : (Eq mF ⋆ Eq (bs.reverse.At dst)) m1) hmFP
      exact ⟨by fperm hm1', hd1⟩,
    fun _ _ _ _ hx => hx⟩

#assert_std3 sep_inter_empty_l
#assert_std3 sep_inter_empty_replace
#assert_std3 array64_det
#assert_std3 sep_array64_eq_det
#assert_std3 ecdsa_littleEndian_reverse_eq_beToNat
#assert_std3 ecdsa_bytes32_to_array64_val
#assert_std3 ecdsa_bytes64_eq_iff_limbsVal_eq
#assert_std3 ecdsa_bytes64_eq_zeros_iff
#assert_std3 ecdsa_stackalloc_nonnull
#assert_std3 wpRoInd_sa_z1_tail1
#assert_std3 region_to_wsMem
#assert_std3 wsMem_to_region
#assert_std3 ecdsa_be32_swap_step
#assert_std3 bssl_ecdsa_fns_doit
#assert_std3 bssl_ecdsa_specs_sigs
#assert_std3 bssl_ecdsa_specs_nodup
#assert_std3 bssl_ecdsa_specs_noExit
#assert_std3 sep_exists_split
#assert_std3 sep_subst_eq_l
#assert_std3 bytes_to_region_sep
#assert_std3 eq_At_to_region_sep
#assert_std3 region_split_sep
#assert_std3 bytes_append_sep
#assert_std3 ecdsaRamReadable_slice
#assert_std3 bytesReadable_slice
#assert_std3 ecdsaFrameReadable_to_bytesReadable
#assert_std3 load_byte_of_bytesReadable
#assert_std3 load_u64_of_bytesReadable
#assert_std3 feMem_eq_ecdsaFeMem
#assert_std3 jacMem_eq_ecdsaJacMem
#assert_std3 affMem_eq_ecdsaAffMem
#assert_std3 wpRoInd_call_has
#assert_std3 wpRoInd_loop_pure
#assert_std3 wpRoInd_loop_mem
#assert_std3 wpRoInd_sa_region
#assert_std3 littleEndian_append
#assert_std3 littleEndian_step
#assert_std3 bv64_or_byte_shl
#assert_std3 mul64_split32_spec
#assert_std3 bv64_sub_borrow_step
#assert_std3 bv64_add_carry_step
#assert_std3 bv64_mask_select
#assert_std3 sep_region_to_bytes
#assert_std3 region_to_cell64
#assert_std3 region_to_array64_n
#assert_std3 region32_to_array64
#assert_std3 region40_to_array64_5
#assert_std3 region48_to_array64_6
#assert_std3 ecdsa_littleEndian_bytes64
#assert_std3 array64_to_bytes_sep
#assert_std3 bytes_to_array64_sep
#assert_std3 array64_to_region_sep
#assert_std3 load_cell64_ro
#assert_std3 ecdsaFrameReadable_storeMem
#assert_std3 array64_split_idx
#assert_std3 array64_join_idx
#assert_std3 array64_load_idx
#assert_std3 array64_store_idx
#assert_std3 wpRoInd_sa_z1
#assert_std3 wpRoInd_sa_z8
#assert_std3 wpRoInd_sa_z8_zeros
#assert_std3 wpRoInd_zero_bytes_loop_reg

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Ecdsa
