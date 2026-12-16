/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
public import LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Cipher.EAes
public import LeanQbe.T.Examples.BoringSsl.Src.Crypto.Fipsmodule.Cipher.EAes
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
# Shared FrameCalc V2.9 Helpers for `EVP_AEAD` (`Proofs.Crypto.Fipsmodule.Cipher.EAes.Basic`)
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Cipher.EAes

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.Native
open LeanQbe.T.Examples.Crypto
open LeanQbe.T.Examples.BoringSsl.Spec
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Mem
open LeanQbe.T.Examples.BoringSsl.Spec.Crypto.Fipsmodule.Cipher.EAes
open LeanQbe.T.Examples.BoringSsl.Proofs.Lib.Base
open scoped LeanQbe.T.FC

public theorem wpRoInd_call_m {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {as bs rs : List Ty} {hint : InlineHint} {f : Sym} {S : Spec as bs} (hS : Γ.Has f S)
    {args : Tup (Arg Val) as} {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} {Q : Post rs}
    {X : XPost} (hpre : S (vals args) m (fun r m' => wpRoInd ro Γ Ψ Q X (k r) m') X) :
    wpRoInd ro Γ Ψ Q X (.call f (hint := hint) args k) m :=
  ⟨_, _, hS _ _ _ _ hpre, fun _ _ hr => hr, fun _ _ _ _ hx => hx⟩

public theorem bytes_eq_eq_At (p : BitVec 64) (bs : List UInt8) :
    bytes p bs = Eq (bs.At p) := ChaChaPoly.bytes_eq_eq_At p bs

public theorem sep_eq_m_elim {P : Mem 64 → Prop} {p : BitVec 64} {bs : List UInt8}
    {m ma : Mem 64} (hm : P m) (hall : (Eq m ⋆ bytes p bs) ma) : (P ⋆ Eq (bs.At p)) ma := by
  rw [bytes_eq_eq_At] at hall; rcases sep_iff.mp hall with ⟨_, m2, hu, hd, rfl, h2⟩
  exact sep_iff.mpr ⟨m, m2, hu, hd, hm, h2⟩

public theorem sep_region_reclaim_l {p : BitVec 64} {sz : Nat} {P : Mem 64 → Prop}
    {mo : Mem 64} (h : (region p sz ⋆ P) mo) : ∃ m', (Eq m' ⋆ region p sz) mo ∧ P m' := by
  have h' : (P ⋆ region p sz) mo := by fperm h
  rcases sep_iff.mp h' with ⟨m1, m2, hu, hd, hP, hR⟩
  exact ⟨m1, sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hR⟩, hP⟩

public theorem region_to_eq_At {p : BitVec 64} {n : Nat} {R : Mem 64 → Prop} {m : Mem 64}
    (hm : (region p n ⋆ R) m) : ∃ bs : List UInt8, bs.length = n ∧ (Eq (bs.At p) ⋆ R) m := by
  rcases sep_iff.mp hm with ⟨_, m2, hu, hd, ⟨bs, hl, rfl⟩, hR⟩
  exact ⟨bs, hl, sep_iff.mpr ⟨bs.At p, m2, hu, hd, rfl, hR⟩⟩

public theorem eq_At_to_region_sep {p : BitVec 64} {bs : List UInt8} {n : Nat}
    {R : Mem 64 → Prop} {m : Mem 64} (hl : bs.length = n) (hm : (Eq (bs.At p) ⋆ R) m) :
    (region p n ⋆ R) m := sep_mono (fun _ h => ⟨bs, hl, h.symm⟩) hm

public theorem cell64_to_bytes_eq (p : BitVec 64) (v : BitVec 64) :
    cell64 p v = Eq ((Int.toBytes 8 v.toInt).At p) := rfl

public theorem sep_rep_split (p : BitVec 64) (a b : Nat) (x : UInt8) (hab : a + b ≤ 2 ^ 64) :
    Eq ((List.replicate (a + b) x).At p) =
      (Eq ((List.replicate a x).At p) ⋆ Eq ((List.replicate b x).At (p + BitVec.ofNat 64 a))) := by
  rw [HmacHkdf.rep_add_u8, Mem.At_append_sep _ _ p (by simp [hab]), List.length_replicate]

public theorem sep_bytes_merge {p : BitVec 64} {xs ys : List UInt8} {R : Mem 64 → Prop}
    {m : Mem 64} (hfit : xs.length + ys.length ≤ 2 ^ 64)
    (hm : (Eq (xs.At p) ⋆ Eq (ys.At (p + BitVec.ofNat 64 xs.length)) ⋆ R) m) :
    (Eq ((xs ++ ys).At p) ⋆ R) m := by rw [Mem.At_append_sep xs ys p hfit]; fperm hm

public theorem bv64_add_ofNat {a b : Nat} (hlt : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [Nat.mod_eq_of_lt (by omega : a < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt hlt]

public theorem bv64_sub_ofNat {a b : Nat} (hle : b ≤ a) (hlt : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def]; simp [Nat.mod_eq_of_lt hlt,
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 64)]; exact hle)]
  simp [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]

public theorem bv64_sub16 {n : Nat} (hlt : n + 16 < 2 ^ 64) :
    BitVec.ofNat 64 (n + 16) - 16#64 = BitVec.ofNat 64 n := by
  simpa using bv64_sub_ofNat (a := n + 16) (b := 16) (by omega) hlt

/-! ## 1. Domain-Preserving `.rodata` Disjointness & Frame Readability Helpers -/

public theorem inter_empty_of_union {a b ro : Mem 64} (h : (a.union b).inter ro = ∅) :
    a.inter ro = ∅ ∧ b.inter ro = ∅ := by
  constructor <;>
  · rw [ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at hk
    have h0 := ExtHashMap.eq_empty_iff_forall_not_mem.mp h k
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
      ExtHashMap.mem_union_iff] at h0
    exact h0 ⟨by first | exact Or.inl hk.1 | exact Or.inr hk.1, hk.2⟩

public theorem union_inter_empty {a b ro : Mem 64} (ha : a.inter ro = ∅) (hb : b.inter ro = ∅) :
    (a.union b).inter ro = ∅ := by
  rw [ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, ExtHashMap.union_eq,
    ExtHashMap.mem_union_iff] at hk
  rcases hk.1 with h1 | h2
  · have h0 := ExtHashMap.eq_empty_iff_forall_not_mem.mp ha k
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at h0; exact h0 ⟨h1, hk.2⟩
  · have h0 := ExtHashMap.eq_empty_iff_forall_not_mem.mp hb k
    rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at h0; exact h0 ⟨h2, hk.2⟩

public theorem same_len_At_inter_empty {p : BitVec 64} {bs1 bs2 : List UInt8} {ro : Mem 64}
    (hlen : bs1.length = bs2.length) (h : (bs1.At p).inter ro = ∅) :
    (bs2.At p).inter ro = ∅ := by
  rw [ExtHashMap.eq_empty_iff_forall_not_mem]; intro k hk
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff, mem_At_iff] at hk
  rcases hk with ⟨⟨i, hi, rfl⟩, hro⟩
  have h1 : (p + BitVec.ofNat 64 i) ∈ bs1.At p := by
    rw [mem_At_iff]; exact ⟨i, hlen ▸ hi, rfl⟩
  have h0 := ExtHashMap.eq_empty_iff_forall_not_mem.mp h (p + BitVec.ofNat 64 i)
  rw [ExtHashMap.inter_eq, ExtHashMap.mem_inter_iff] at h0
  exact h0 ⟨h1, hro⟩

/-- Replacing a `region p n` by `newBs.At p` of the same length `n` preserves `m.inter ro = ∅`. -/
public theorem region_replace_preserves_ro_disj {p : BitVec 64} {n : Nat} {newBs : List UInt8}
    {m mR m' ro : Mem 64} (hlen : newBs.length = n)
    (hm : (region p n ⋆ Eq mR) m) (hm' : (Eq (newBs.At p) ⋆ Eq mR) m')
    (hdisj : m.inter ro = ∅) : m'.inter ro = ∅ := by
  rcases sep_iff.mp hm with ⟨_, _, hu, _, ⟨oldBs, holdL, rfl⟩, rfl⟩
  rcases sep_iff.mp hm' with ⟨_, _, hu', _, rfl, rfl⟩
  rw [← hu] at hdisj
  obtain ⟨hd1, hd2⟩ := inter_empty_of_union hdisj
  rw [← hu']
  exact union_inter_empty (same_len_At_inter_empty (holdL.trans hlen.symm) hd1) hd2

public theorem aeadFrameBytes_weaken_sep {ro : RoState} {m : Mem 64} {P R : Mem 64 → Prop}
    {p : BitVec 64} {bs : List UInt8} (h : AeadFrameBytesReadable ro m R p bs) :
    AeadFrameBytesReadable ro m (P ⋆ R) p bs := by
  rcases h with hram | hro
  · left; intro mr hmr
    rcases sep_iff.mp hmr with ⟨m1, m2, hu, hd, _, h2⟩
    rcases hram m2 h2 with ⟨R', hsub⟩
    have hj : (Eq m1 ⋆ (Eq (bs.At p) ⋆ R')) mr := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hsub⟩
    exact ⟨R' ⋆ Eq m1, by fperm hj⟩
  · exact Or.inr hro

public theorem aeadFrameBytes_of_eqM_stackalloc {ro : RoState} {m m_all : Mem 64}
    {cfgPtr p : BitVec 64} {pk bs : List UInt8}
    (hbr : BytesReadable ro m p bs)
    (hall : (Eq m ⋆ bytes cfgPtr pk) m_all) (hdisj : (pk.At cfgPtr).inter ro.mem = ∅) :
    AeadFrameBytesReadable ro m_all (Eq m) p bs := by
  rcases hbr with ⟨R', hsub⟩ | ⟨hmd, hro⟩
  · exact Or.inl fun mr hmr => hmr ▸ ⟨R', hsub⟩
  · exact Or.inr ⟨inter_ro_empty_of_sep_bytes hmd hall hdisj, hro⟩

public theorem aeadFrameBytes_from_R_to_eqM {ro : RoState} {m m_all : Mem 64}
    {P R : Mem 64 → Prop} {cfgPtr p : BitVec 64} {pk bs : List UInt8}
    (hm : (P ⋆ R) m) (hfr : AeadFrameBytesReadable ro m R p bs)
    (hall : (Eq m ⋆ bytes cfgPtr pk) m_all) (hdisj : (pk.At cfgPtr).inter ro.mem = ∅) :
    AeadFrameBytesReadable ro m_all (Eq m) p bs := by
  rcases hfr with hram | ⟨hmd, hro⟩
  · left; intro mr hmr; subst hmr
    rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, _, h2⟩
    rcases hram m2 h2 with ⟨R', hsub⟩
    have hj : (Eq m1 ⋆ (Eq (bs.At p) ⋆ R')) m := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hsub⟩
    exact ⟨R' ⋆ Eq m1, by fperm hj⟩
  · exact Or.inr ⟨inter_ro_empty_of_sep_bytes hmd hall hdisj, hro⟩

public theorem framePred_sep_exists {P R Q : Mem 64 → Prop} {m : Mem 64}
    (hm : (P ⋆ R) m) (hf : FramePred R Q) : ∃ R', (Q ⋆ R') m := by
  rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, _, h2⟩
  rcases hf m2 h2 with ⟨R', hq⟩
  have hj : (Eq m1 ⋆ (Q ⋆ R')) m := sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hq⟩
  exact ⟨R' ⋆ Eq m1, by fperm hj⟩

public theorem loadVal_of_sep_eqM {ro : RoState} {m m3 : Mem 64} {P : Mem 64 → Prop}
    {t : Ty} {a : BitVec 64} {v : Val t}
    (hm3 : (P ⋆ Eq m) m3) (hld : loadVal (roLoadMem ro.mem m) t a = some v)
    (hmem : loadVal m t a = some v) :
    loadVal (roLoadMem ro.mem m3) t a = some v := by
  have _ := hld
  rcases sep_iff.mp hm3 with ⟨m1, _, hu, _, _, rfl⟩
  refine loadVal_roLoadMem_of_mem ?_
  rw [← hu]
  refine loadVal_mono_submap (fun k b hk => ?_) hmem
  simp [ExtHashMap.union_eq, ExtHashMap.getElem?_union, hk]

public theorem iovec_loads_mem {iovs outPtr inPtr len : BitVec 64} {R0 : Mem 64 → Prop}
    {m : Mem 64} (h : (IovecMem iovs outPtr inPtr len ⋆ R0) m) :
    loadVal m i64 iovs = some outPtr ∧
    loadVal m i64 (iovs + 8#64) = some inPtr ∧
    loadVal m i64 (iovs + 16#64) = some len := by
  dsimp only [IovecMem] at h
  have h1 : loadVal m i64 iovs = some outPtr := loadVal_cell64 (by fperm h)
  have h2 : loadVal m i64 (iovs + 8#64) = some inPtr := loadVal_cell64 (by fperm h)
  have h3 : loadVal m i64 (iovs + 16#64) = some len := loadVal_cell64 (by fperm h)
  exact ⟨h1, h2, h3⟩

public theorem ivec_loads_mem {ad aadPtr aadLen : BitVec 64} {R1 : Mem 64 → Prop}
    {m : Mem 64} (h : (IvecMem ad aadPtr aadLen ⋆ R1) m) :
    loadVal m i64 ad = some aadPtr ∧
    loadVal m i64 (ad + 8#64) = some aadLen := by
  dsimp only [IvecMem] at h
  exact ⟨loadVal_cell64 (by fperm h), loadVal_cell64 (by fperm h)⟩

/-! ## 2. Config Serialization, Alias-Check, & AEAD Spec Equivalence Lemmas -/

public theorem int_toBytes8_eq_u64ToLE (n : Nat) (hn : n < 2 ^ 64) :
    Int.toBytes 8 (BitVec.ofNat 64 n).toInt = u64ToLEBytes n := by
  have hmod : Int.toBytes 8 (BitVec.ofNat 64 n).toInt = Int.toBytes 8 (n : Int) := by
    rw [← Int.toBytes_emod, ← Int.toBytes_emod (x := (n : Int))]
    congr 1; simp only [Int.take, BitVec.toInt_eq_toNat_cond, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt hn]; split <;> omega
  rw [hmod]
  have hb (k : Nat) : UInt8.ofNat ((n >>> k) % 256) = UInt8.ofNat ((n / 2 ^ k) % 256) := by
    rw [Nat.shiftRight_eq_div_pow]
  have hdiv (m : Nat) : ((m : Int) / 256 : Int) = ((m / 256 : Nat) : Int) := rfl
  simp only [u64ToLEBytes, hb, Int.toBytes, hdiv, Nat.div_div_eq_div_mul]; rfl

public theorem u64ToLEBytes_length (n : Nat) : (u64ToLEBytes n).length = 8 := rfl

public theorem aeadCfgBytes_eq_aesGcm (is256 : Bool) (key nonce : List UInt8) (maxOut : Nat) :
    aeadCfgBytes key nonce true maxOut =
      if is256 then AesGcm.aes256GcmBsslCfg key nonce 12 16 maxOut
      else AesGcm.aes128GcmBsslCfg key nonce 12 16 maxOut := by
  cases is256 <;> rfl

public theorem aeadCfgBytes_eq_chacha (key nonce : List UInt8) (maxOut : Nat) :
    aeadCfgBytes key nonce false maxOut = ChaChaPoly.chachaBsslCfg key nonce 12 maxOut := by
  have hu : ∀ n : Nat, u64ToLEBytes n = ChaChaPoly.natToLEBytes 8 n := fun n => by
    simp only [u64ToLEBytes, ChaChaPoly.natToLEBytes, Nat.shiftRight_eq_div_pow,
      Nat.div_div_eq_div_mul]
  simp only [aeadCfgBytes, ChaChaPoly.chachaBsslCfg, Bool.false_eq_true, ↓reduceIte, hu]

public theorem aeadCheckAliasB_eq_gcm (inPtr inLen outPtr outLen : BitVec 64) :
    aeadCheckAliasB inPtr inLen outPtr outLen =
      AesGcm.gcmCheckAliasB inPtr inLen outPtr outLen := rfl

public theorem aeadCheckAliasB_eq_chacha (inPtr inLen outPtr outLen : BitVec 64) :
    aeadCheckAliasB inPtr inLen outPtr outLen =
      ChaChaPoly.chachaCheckAliasB inPtr inLen outPtr outLen := rfl

public theorem aesGcmSealBytes_eq_varTag (is256 : Bool) (key iv12 aad pt : List UInt8) :
    aesGcmSealBytes is256 key iv12 aad pt = AesGcm.aesGcmSealVarTag is256 key iv12 aad pt 16 := by
  have htk : ∀ rks ct, (AesGcm.gcmTagWithRks rks iv12 aad ct).take 16 =
      AesGcm.gcmTagWithRks rks iv12 aad ct := fun rks ct =>
    List.take_of_length_le (by rw [AesGcm.gcmTagWithRks_length]; exact Nat.le_refl _)
  cases is256 <;>
  · simp only [aesGcmSealBytes, AesGcm.aes128GcmSealBytes, AesGcm.aes256GcmSealBytes,
      AesGcm.aesGcmSealVarTag, AesGcm.aes128GcmSeal, AesGcm.aes256GcmSeal,
      Bool.false_eq_true, ↓reduceIte, htk]

public theorem aesGcmOpenBytes_eq_varTag (is256 : Bool) (key iv12 aad ct tag16 : List UInt8) :
    aesGcmOpenBytes is256 key iv12 aad ct tag16 =
      AesGcm.aesGcmOpenVarTag is256 key iv12 aad ct tag16 16 := by
  have htk : ∀ rks, (AesGcm.gcmTagWithRks rks iv12 aad ct).take 16 =
      AesGcm.gcmTagWithRks rks iv12 aad ct := fun rks =>
    List.take_of_length_le (by rw [AesGcm.gcmTagWithRks_length]; exact Nat.le_refl _)
  cases is256 <;>
  · simp only [aesGcmOpenBytes, AesGcm.aes128GcmOpen, AesGcm.aes256GcmOpen,
      AesGcm.aesGcmOpenVarTag, AesGcm.aesGcmExpandKey, Bool.false_eq_true, ↓reduceIte, htk]
    by_cases hlen : tag16.length = 16
    · simp [hlen]
    · simp only [beq_eq_false_iff_ne.mpr hlen, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
      have hne : ∀ rks, tag16 ≠ AesGcm.gcmTagWithRks rks iv12 aad ct := fun rks heq =>
        hlen (heq ▸ AesGcm.gcmTagWithRks_length rks _ _ _)
      simp [hne]

public theorem aead_counts_ok {a b : BitVec 64} (h : ¬ (a ≠ 1#64 ∨ b ≠ 1#64)) :
    a = 1#64 ∧ b = 1#64 :=
  ⟨Classical.byContradiction fun h1 => h (Or.inl h1),
   Classical.byContradiction fun h2 => h (Or.inr h2)⟩

public theorem aead_open_ret {α : Type} {op : Option α} {Q : Post [i32]} {m : Mem 64} {P : Prop}
    (hQ : P → Q (if op.isSome then 1#32 else 0#32, ()) m) (hp : P) :
    Q (BitVec.setWidth 32 (if op.isSome then 1#64 else 0#64), ()) m := by
  cases op <;> exact hQ hp

public theorem aead_init_aux {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    (hKey : Γ.Has "aead_key_init" (aeadKeyInitSpec ro))
    {ctx keyPtr keyLen wlen tagLen : BitVec 64} {m : Mem 64} {Q : Post [i32]} {X : XPost}
    (hspec :
      aeadKeyInitSpec ro (ctx, keyPtr, keyLen, wlen, tagLen, ()) m Q (fun _ _ _ _ => False)) :
    wpRoInd ro Γ Ψ Q X (.call "aead_key_init" (as := [i64, i64, i64, i64, i64]) (bs := [i32])
      (Arg.var ctx, Arg.var keyPtr, Arg.var keyLen, Arg.imm wlen, Arg.var tagLen, ())
      fun r => .ret (Arg.var r.1, ())) m := by
  refine wpRoInd_call_m hKey ?_
  dsimp only [vals, Arg.val, aeadKeyInitSpec] at hspec ⊢
  by_cases hb : keyLen ≠ wlen ∨ tagLen ≠ 16#64
  · rw [ite_eq_left hb] at hspec ⊢; sym => fsteps_nogrp
  · rw [ite_eq_right hb] at hspec ⊢; rcases hspec with ⟨k, R, hkl, hle, hm, hread, hQ⟩
    exact ⟨k, R, hkl, hle, hm, hread, fun m' hm' => by sym => fsteps_nogrp; tactic => exact hm'⟩

public theorem aead_zero_reclaim_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {hint : InlineHint}
    (hZero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    {cfgPtr : BitVec 64} {cfgBs : List UInt8} {cfgN : Nat} {P : Mem 64 → Prop} {m4 : Mem 64}
    {k : Tup Val [] → Expr Val Cont rs} (hcl : cfgBs.length = cfgN) (hfit : cfgN < 2 ^ 64)
    (hm4 : (Eq (cfgBs.At cfgPtr) ⋆ P) m4)
    (hk : ∀ m5 m6, (Eq m6 ⋆ region cfgPtr cfgN) m5 → P m6 → wpRoInd ro Γ Ψ Q X (k ()) m5) :
    wpRoInd ro Γ Ψ Q X (.call (as := [i64, i64]) (bs := []) "bssl_memzero_u8" (hint := hint)
      (Arg.var cfgPtr, Arg.imm (BitVec.ofNat 64 cfgN), ()) k) m4 := by
  have hm4r := eq_At_to_region_sep hcl hm4
  refine wpRoInd_call_m hZero ⟨P, by
    dsimp only [Arg.val]; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit]; exact hm4r,
    fun m5 hm5 => ?_⟩
  dsimp only [Arg.val] at hm5; rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hfit] at hm5
  obtain ⟨m6, hm6s, hm6p⟩ := sep_region_reclaim_l (eq_At_to_region_sep (bs := List.replicate cfgN 0)
    (n := cfgN) (List.length_replicate ..) (by fperm hm5))
  exact hk m5 m6 hm6s hm6p

#assert_std3 wpRoInd_call_m
#assert_std3 bytes_eq_eq_At
#assert_std3 sep_eq_m_elim
#assert_std3 sep_region_reclaim_l
#assert_std3 region_to_eq_At
#assert_std3 eq_At_to_region_sep
#assert_std3 cell64_to_bytes_eq
#assert_std3 sep_rep_split
#assert_std3 sep_bytes_merge
#assert_std3 bv64_add_ofNat
#assert_std3 bv64_sub_ofNat
#assert_std3 bv64_sub16
#assert_std3 inter_empty_of_union
#assert_std3 union_inter_empty
#assert_std3 same_len_At_inter_empty
#assert_std3 region_replace_preserves_ro_disj
#assert_std3 aeadFrameBytes_weaken_sep
#assert_std3 aeadFrameBytes_of_eqM_stackalloc
#assert_std3 aeadFrameBytes_from_R_to_eqM
#assert_std3 framePred_sep_exists
#assert_std3 loadVal_of_sep_eqM
#assert_std3 iovec_loads_mem
#assert_std3 ivec_loads_mem
#assert_std3 int_toBytes8_eq_u64ToLE
#assert_std3 u64ToLEBytes_length
#assert_std3 aeadCfgBytes_eq_aesGcm
#assert_std3 aeadCfgBytes_eq_chacha
#assert_std3 aeadCheckAliasB_eq_gcm
#assert_std3 aeadCheckAliasB_eq_chacha
#assert_std3 aesGcmSealBytes_eq_varTag
#assert_std3 aesGcmOpenBytes_eq_varTag
#assert_std3 aead_counts_ok
#assert_std3 aead_open_ret
#assert_std3 aead_init_aux
#assert_std3 aead_zero_reclaim_wp

end LeanQbe.T.Examples.BoringSsl.Proofs.Crypto.Fipsmodule.Cipher.EAes
