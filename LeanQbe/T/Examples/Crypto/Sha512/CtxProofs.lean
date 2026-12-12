/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Crypto.Sha512.Ctx
public import LeanQbe.T.Examples.Crypto.Sha512.ProofsExt
public import LeanQbe.T.Examples.Crypto.CtKit
public import LeanQbe.T.SemExt.CT
import LeanQbe.T.WfLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.ControlComb
import LeanQbe.T.Logic.TailrecLoop
import LeanQbe.T.Logic.Rules
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.OpsLemmas
import LeanQbe.T.FlatLemmas
import Kraken.Mem

/-!
# WP, `ModuleOk`, & DOIT Safety Proofs for 208B `SHA512_CTX` (`Sha512.CtxProofs`)

Proves (`<= std3`, `0` sorry):
1. Spatial predicate `Sha512Ctx208Mem` modeling exact 208-byte LP64 `SHA512_CTX` layout.
2. Functional `Func.wp` contracts for `OPENSSL_cleanse`, `SHA512_Init`, `SHA384_Init`,
   `SHA512_Update` (with fail-closed `num < 128`, `len == 0`, and 96-bit overflow guards),
   `sha512_ctx_store_be_n`, `SHA512_Final` (with `num < 128` and `md_len ∈ {48, 64}` guards),
   `SHA384_Final` (with `num < 128` and `md_len == 48` guards), and BoringSSL 6-arg
   `HKDF_extract_sha512` (with optional `out_len == NULL` guard), plus closed
   `sha512CtxMod_ok : ModuleOk sha512CtxEnv sha512CtxMod`.
3. DOIT safety (`sha512CtxMod_doitSafe`); `ModuleOkG ObsSem.ct` lives in `Sha512.CtxProofsCt`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.Sha512.Ctx

open LeanQbe.T LeanQbe.T.SemExt LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Crypto.CtKit
open LeanQbe.T.Examples.Crypto.Sha512
open LeanQbe.T.Examples.Crypto.Sha512.Spec
open Std.ExtHashMap

/-! ## 1. Scalar Load/Store Helpers & `Sha512Ctx208Mem` -/

private theorem loadVal_scalar {t : Ty} {w : Nat} (ht : t = Ty.bits w) {b : Nat}
    (hb : t.bytes = b) (hb8 : 8 * b = w) (hfit : b ≤ 2 ^ 64) {a : BitVec 64} (v : BitVec w)
    {R : Mem 64 → Prop} {m : Mem 64} (hm : (bytes a (Int.toBytes b v.toInt) ⋆ R) m) :
    loadVal m t a = some (ht ▸ v) := by
  subst ht; subst hb
  have hlen : (Int.toBytes (Ty.bits w).bytes v.toInt).length = (Ty.bits w).bytes :=
    Int.toBytes_length _ _
  have hld := Mem.loadInt_sep (Int.toBytes (Ty.bits w).bytes v.toInt) a (Ty.bits w).bytes R m
    hm hlen hfit
  simp only [loadVal, hld, Option.bind_some, ofBits]; congr 1
  exact BitVec.ofInt_ofBytes_toBytes w (Ty.bits w).bytes hb8.symm v

private theorem bv_toNat_bmod_eq_toInt {w : Nat} (v : BitVec w) :
    (v.toNat : Int).bmod (2 ^ w) = v.toInt := by
  rw [BitVec.toInt_eq_toNat_bmod]

private theorem store_scalar {t : Ty} {w : Nat} (ht : t = Ty.bits w) {b : Nat}
    (hb : t.bytes = b) (hb8 : 8 * b = w) {a : BitVec 64} {bs : List UInt8} (v : BitVec w)
    {R : Mem 64 → Prop} {m : Mem 64} (hlen : bs.length = b) (hfit : b ≤ 2 ^ 64)
    (hm : (bytes a bs ⋆ R) m) :
    storeOk m t a ∧ (bytes a (Int.toBytes b v.toInt) ⋆ R) (storeMem m t a (ht ▸ v)) := by
  subst ht
  have hlen' : bs.length = (Ty.bits w).bytes := hlen.trans hb.symm
  have hfit' : (Ty.bits w).bytes ≤ 2 ^ 64 := hb.symm ▸ hfit
  have hld := Mem.loadInt_sep bs a (Ty.bits w).bytes R m hm hlen' hfit'
  refine ⟨⟨_, hld⟩, ?_⟩
  have hst := Mem.storeInt_sep a (Ty.bits w).bytes bs R m ⟨hm, hlen'⟩ v.toInt
  dsimp only [storeMem, toBits, bytes]
  rw [hb, show ((v.setWidth (8 * b)).toInt) = v.toInt by rw [hb8, BitVec.setWidth_eq]]
  simpa [hb] using hst

private theorem sep_emp_intro {P : Mem 64 → Prop} {m : Mem 64} (h : P m) : (P ⋆ emp) m := by
  rw [sep_emp]; exact h

private theorem sep_c512_a1 {A B C D E F G H I J : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C) ⋆ D ⋆ E ⋆ (F ⋆ G ⋆ (H ⋆ I) ⋆ J)) m) :
    (H ⋆ C ⋆ (I ⋆ A ⋆ B ⋆ D ⋆ E ⋆ F ⋆ G ⋆ J)) m := sep_ac h

private theorem sep_c512_a2 {A B C D E F G H : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ (E ⋆ F ⋆ G ⋆ H)) m) :
    (D ⋆ (A ⋆ B ⋆ C ⋆ E ⋆ F ⋆ G ⋆ H)) m := sep_ac h

private theorem sep_c512_a3 {D A B C E F G H : Mem 64 → Prop} {m : Mem 64}
    (h : (D ⋆ (A ⋆ B ⋆ C ⋆ E ⋆ F ⋆ G ⋆ H)) m) :
    (A ⋆ B ⋆ C ⋆ D ⋆ (E ⋆ F ⋆ G ⋆ H)) m := sep_ac h

private theorem sep_c512_a4 {A B C D E F G1 G2 H I J K : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ (G1 ⋆ G2) ⋆ H ⋆ I ⋆ J ⋆ K)) m) :
    (G1 ⋆ H ⋆ (G2 ⋆ B ⋆ C ⋆ (D ⋆ A ⋆ E) ⋆ F ⋆ I ⋆ J ⋆ K)) m := sep_ac h

private theorem sep_c512_a5 {N B1 D R2 H M1 M2 M3 P K W R : Mem 64 → Prop} {m : Mem 64}
    (h : (N ⋆ (B1 ⋆ D ⋆ R2 ⋆ H ⋆ (M1 ⋆ M2 ⋆ M3) ⋆ P ⋆ K ⋆ W ⋆ R)) m) :
    ((H ⋆ N ⋆ M1 ⋆ M2 ⋆ M3 ⋆ (P ⋆ B1) ⋆ R2) ⋆ D ⋆ K ⋆ W ⋆ R) m := sep_ac h

private theorem sep_c512_f0 {A B C D E F G H I J : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J) m) :
    (A ⋆ (B ⋆ C ⋆ D ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J)) m := sep_ac h

private theorem sep_c512_f0_out {B H N M Hi Lo O K W R : Mem 64 → Prop} {m : Mem 64}
    (h : (B ⋆ (H ⋆ N ⋆ M ⋆ Hi ⋆ Lo ⋆ O ⋆ K ⋆ W ⋆ R)) m) :
    (H ⋆ B ⋆ K ⋆ W ⋆ (N ⋆ M ⋆ Hi ⋆ Lo ⋆ O ⋆ R)) m := sep_ac h

private theorem sep_c512_f6 {Z R16 B80 O H N M Hi Lo P K W R : Mem 64 → Prop} {m : Mem 64}
    (h : (Z ⋆ (R16 ⋆ B80 ⋆ O ⋆ H ⋆ N ⋆ M ⋆ Hi ⋆ Lo ⋆ P ⋆ K ⋆ W ⋆ R)) m) :
    (R16 ⋆ (Z ⋆ B80 ⋆ O ⋆ H ⋆ N ⋆ M ⋆ Hi ⋆ Lo ⋆ P ⋆ K ⋆ W ⋆ R)) m := sep_ac h

private theorem sep_c512_f1 {A B C D E F G H I J : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ C ⋆ D ⋆ (E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J)) m) :
    (D ⋆ (A ⋆ B ⋆ C ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J)) m := sep_ac h

private theorem sep_c512_f2 {D A B C E F G H I J : Mem 64 → Prop} {m : Mem 64}
    (h : (D ⋆ (A ⋆ B ⋆ C ⋆ E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J)) m) :
    (A ⋆ B ⋆ C ⋆ D ⋆ (E ⋆ F ⋆ G ⋆ H ⋆ I ⋆ J)) m := sep_ac h

private theorem sep_c512_f3 {Z B80 O H N M Hi Lo P K W R : Mem 64 → Prop} {m : Mem 64}
    (h : (Z ⋆ (B80 ⋆ O ⋆ H ⋆ N ⋆ M ⋆ Hi ⋆ Lo ⋆ P ⋆ K ⋆ W ⋆ R)) m) :
    (H ⋆ (P ⋆ B80 ⋆ Z) ⋆ K ⋆ W ⋆ (N ⋆ M ⋆ Hi ⋆ Lo ⋆ O ⋆ R)) m := sep_ac h

private theorem sep_c512_f4 {H B K W N M Hi Lo O R : Mem 64 → Prop} {m : Mem 64}
    (h : (H ⋆ B ⋆ K ⋆ W ⋆ (N ⋆ M ⋆ Hi ⋆ Lo ⋆ O ⋆ R)) m) :
    (B ⋆ (H ⋆ K ⋆ W ⋆ N ⋆ M ⋆ Hi ⋆ Lo ⋆ O ⋆ R)) m := sep_ac h

private theorem sep_c512_f5 {A B R : Mem 64 → Prop} {m : Mem 64}
    (h : (A ⋆ B ⋆ R) m) : (A ⋆ (B ⋆ R)) m := sep_ac h

private theorem store_region_scalar {t : Ty} {w : Nat} (ht : t = Ty.bits w) {b : Nat}
    (hb : t.bytes = b) (hb8 : 8 * b = w) {a : BitVec 64} (v : BitVec w) {R : Mem 64 → Prop}
    {m : Mem 64} (hfit : b ≤ 2 ^ 64) (hm : (region a b ⋆ R) m) :
    storeOk m t a ∧ (bytes a (Int.toBytes b v.toInt) ⋆ R) (storeMem m t a (ht ▸ v)) := by
  obtain ⟨bs, hbs, hm'⟩ := sep_region_to_bytes (a := a) (n := b) (R := R) hm
  exact store_scalar ht hb hb8 v hbs hfit hm'

private theorem store_region1_u8_ctx {a : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64} (v : BitVec 8)
    (hm : (region a 1 ⋆ R) m) :
    storeOk m i8 a ∧ (bytes a [⟨v⟩] ⋆ R) (storeMem m i8 a v) := by
  obtain ⟨bs, hbs, hm'⟩ := sep_region_to_bytes (a := a) (n := 1) (R := R) hm
  rcases bs with _ | ⟨b0, _ | _⟩ <;> try (simp at hbs; done)
  simpa using store_bytes_u8 (base := a) (bs := [b0]) (i := 0) v (R := R) (by simp) (by simp) hm'

private theorem bv64_add_nat_ctx (a b : Nat) (hab : a + b < 2 ^ 64) :
    BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : a < 2 ^ 64), Nat.mod_eq_of_lt (by omega : b < 2 ^ 64),
    Nat.mod_eq_of_lt hab]

private theorem bv64_sub_nat_ctx (a b : Nat) (h : b ≤ a) (ha : a < 2 ^ 64) :
    BitVec.ofNat 64 a - BitVec.ofNat 64 b = BitVec.ofNat 64 (a - b) := by
  apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt (by omega : b < 2 ^ 64), Nat.mod_eq_of_lt (by omega : a - b < 2 ^ 64)]; omega

/-- Exact 208-byte LP64 `SHA512_CTX` spatial predicate matching `include/openssl/sha2.h:146-152`. -/
@[expose] public def Sha512Ctx208Mem (c : Sha512CtxState) (sha : BitVec 64) : Mem 64 → Prop :=
  array64 sha c.h.toList ⋆
  bytes (sha + 64) (Int.toBytes 2 c.num.toBitVec.toInt) ⋆
  bytes (sha + 66) (Int.toBytes 2 c.mdLen.toBitVec.toInt) ⋆
  bytes (sha + 68) (Int.toBytes 4 c.bytesHigh.toBitVec.toInt) ⋆
  bytes (sha + 72) (Int.toBytes 8 c.bytesLow.toBitVec.toInt) ⋆
  bytes (sha + 80) c.p ⋆
  region (sha + 80 + BitVec.ofNat 64 c.p.length) (128 - c.p.length)

public theorem split_region208 (sha : BitVec 64) :
    region sha 208 =
      (region sha 64 ⋆ region (sha + 64) 2 ⋆ region (sha + 66) 2 ⋆
        region (sha + 68) 4 ⋆ region (sha + 72) 8 ⋆ region (sha + 80) 128) := by
  rw [show (208 : Nat) = 64 + (2 + (2 + (4 + (8 + 128)))) from rfl,
    region_split (by decide), region_split (by decide), region_split (by decide),
    region_split (by decide), region_split (by decide)]
  simp only [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.reduceAdd]
  funext m; exact propext ⟨fun h => sep_ac h, fun h => sep_ac h⟩

public theorem sha512Ctx208Mem_to_region {c : Sha512CtxState} {sha : BitVec 64}
    {R : Mem 64 → Prop} {m : Mem 64} (hp : c.p.length ≤ 128)
    (hm : (Sha512Ctx208Mem c sha ⋆ R) m) : (region sha 208 ⋆ R) m := by
  dsimp only [Sha512Ctx208Mem] at hm
  have r0 := sep_array64_to_region (a := sha) (n := 8) (state512_toList_length c.h) (by decide)
    (R := bytes (sha + 64) (Int.toBytes 2 c.num.toBitVec.toInt) ⋆
      bytes (sha + 66) (Int.toBytes 2 c.mdLen.toBitVec.toInt) ⋆
      bytes (sha + 68) (Int.toBytes 4 c.bytesHigh.toBitVec.toInt) ⋆
      bytes (sha + 72) (Int.toBytes 8 c.bytesLow.toBitVec.toInt) ⋆
      bytes (sha + 80) c.p ⋆
      region (sha + 80 + BitVec.ofNat 64 c.p.length) (128 - c.p.length) ⋆ R) (sep_ac hm)
  have r1 := sep_bytes_to_region (a := sha + 64) (n := 2) (Int.toBytes_length 2 _)
    (R := region sha 64 ⋆ bytes (sha + 66) (Int.toBytes 2 c.mdLen.toBitVec.toInt) ⋆
      bytes (sha + 68) (Int.toBytes 4 c.bytesHigh.toBitVec.toInt) ⋆
      bytes (sha + 72) (Int.toBytes 8 c.bytesLow.toBitVec.toInt) ⋆
      bytes (sha + 80) c.p ⋆
      region (sha + 80 + BitVec.ofNat 64 c.p.length) (128 - c.p.length) ⋆ R) (sep_ac r0)
  have r2 := sep_bytes_to_region (a := sha + 66) (n := 2) (Int.toBytes_length 2 _)
    (R := region sha 64 ⋆ region (sha + 64) 2 ⋆
      bytes (sha + 68) (Int.toBytes 4 c.bytesHigh.toBitVec.toInt) ⋆
      bytes (sha + 72) (Int.toBytes 8 c.bytesLow.toBitVec.toInt) ⋆
      bytes (sha + 80) c.p ⋆
      region (sha + 80 + BitVec.ofNat 64 c.p.length) (128 - c.p.length) ⋆ R) (sep_ac r1)
  have r3 := sep_bytes_to_region (a := sha + 68) (n := 4) (Int.toBytes_length 4 _)
    (R := region sha 64 ⋆ region (sha + 64) 2 ⋆ region (sha + 66) 2 ⋆
      bytes (sha + 72) (Int.toBytes 8 c.bytesLow.toBitVec.toInt) ⋆
      bytes (sha + 80) c.p ⋆
      region (sha + 80 + BitVec.ofNat 64 c.p.length) (128 - c.p.length) ⋆ R) (sep_ac r2)
  have r4 := sep_bytes_to_region (a := sha + 72) (n := 8) (Int.toBytes_length 8 _)
    (R := region sha 64 ⋆ region (sha + 64) 2 ⋆ region (sha + 66) 2 ⋆ region (sha + 68) 4 ⋆
      bytes (sha + 80) c.p ⋆
      region (sha + 80 + BitVec.ofNat 64 c.p.length) (128 - c.p.length) ⋆ R) (sep_ac r3)
  have r5 := sep_bytes_to_region (a := sha + 80) (n := c.p.length) rfl
    (R := region sha 64 ⋆ region (sha + 64) 2 ⋆ region (sha + 66) 2 ⋆ region (sha + 68) 4 ⋆
      region (sha + 72) 8 ⋆
      region (sha + 80 + BitVec.ofNat 64 c.p.length) (128 - c.p.length) ⋆ R) (sep_ac r4)
  have r6 := sep_region_merge (a := sha + 80) (n1 := c.p.length) (n2 := 128 - c.p.length)
    (R := region sha 64 ⋆ region (sha + 64) 2 ⋆ region (sha + 66) 2 ⋆ region (sha + 68) 4 ⋆
      region (sha + 72) 8 ⋆ R) (by omega) (sep_ac r5)
  rw [show c.p.length + (128 - c.p.length) = 128 by omega] at r6
  rw [split_region208 sha]; exact sep_ac r6

/-! ## 2. Functional WP Specifications & Proofs for 208B `SHA512_CTX` API -/

@[expose] public def opensslCleanseSpec : Spec [i64, i64] [] := sha512MemzeroSpec

public theorem opensslCleanse_wp {Γ : Env}
    (hZero : Γ.Has "sha512_memzero" sha512MemzeroSpec) :
    ∀ xs m Q X, opensslCleanseSpec xs m Q X → Func.wp Γ opensslCleanseFn.body xs m Q X := by
  rintro ⟨buf, len, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wp, opensslCleanseFn]
  exact stepMemzero512_wp hZero rfl hm fun m' hm' => by t_wp_unfold; exact hQ m' hm'

@[expose] public def sha512CtxInitSpec : Spec [i64] [i32] :=
  fun (sha, ()) m Q _ =>
    ∃ R, (region sha 208 ⋆ R) m ∧
      ∀ m', (Sha512Ctx208Mem Sha512CtxState.init512 sha ⋆ R) m' → Q (1#32, ()) m'

public theorem sha512CtxInit_wp {Γ : Env}
    (hIv : Γ.Has "sha512_init_iv" sha512InitIvSpec) :
    ∀ xs m Q X, sha512CtxInitSpec xs m Q X → Func.wp Γ sha512CtxInitFn.body xs m Q X := by
  rintro ⟨sha, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wp, sha512CtxInitFn]; rw [split_region208 sha] at hm
  refine wp_call_has hIv (fun () m1 => (array64 sha initState512.toList ⋆
      (region (sha + 64) 2 ⋆ region (sha + 66) 2 ⋆ region (sha + 68) 4 ⋆
        region (sha + 72) 8 ⋆ region (sha + 80) 128 ⋆ R)) m1)
    ⟨_, sep_ac hm, fun _ h => h⟩ fun () m1 hm1 => ?_
  t_wp_unfold
  obtain ⟨ok1, hm2⟩ := store_region_scalar (t := i16) rfl rfl (by decide) 0#16
    (R := array64 sha initState512.toList ⋆ region (sha + 66) 2 ⋆ region (sha + 68) 4 ⋆
      region (sha + 72) 8 ⋆ region (sha + 80) 128 ⋆ R) (by decide) (sep_ac hm1)
  obtain ⟨ok2, hm3⟩ := store_region_scalar (t := i16) rfl rfl (by decide) 64#16
    (R := array64 sha initState512.toList ⋆ bytes (sha + 64) (Int.toBytes 2 (0#16).toInt) ⋆
      region (sha + 68) 4 ⋆ region (sha + 72) 8 ⋆ region (sha + 80) 128 ⋆ R)
    (by decide) (sep_ac hm2)
  obtain ⟨ok3, hm4⟩ := store_region_scalar (t := i32) rfl rfl (by decide) 0#32
    (R := array64 sha initState512.toList ⋆ bytes (sha + 64) (Int.toBytes 2 (0#16).toInt) ⋆
      bytes (sha + 66) (Int.toBytes 2 (64#16).toInt) ⋆
      region (sha + 72) 8 ⋆ region (sha + 80) 128 ⋆ R) (by decide) (sep_ac hm3)
  obtain ⟨ok4, hm5⟩ := store_region_scalar (t := i64) rfl rfl (by decide) 0#64
    (R := array64 sha initState512.toList ⋆ bytes (sha + 64) (Int.toBytes 2 (0#16).toInt) ⋆
      bytes (sha + 66) (Int.toBytes 2 (64#16).toInt) ⋆
      bytes (sha + 68) (Int.toBytes 4 (0#32).toInt) ⋆ region (sha + 80) 128 ⋆ R)
    (by decide) (sep_ac hm4)
  refine ⟨ok1, ok2, ok3, ok4, hQ _ ?_⟩
  dsimp only [Sha512Ctx208Mem, Sha512CtxState.init512, List.length_nil]
  have hnil : bytes (sha + 80) ([] : List UInt8) = emp := by unfold bytes; rw [← eq_nil_At]
  rw [hnil, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero]
  exact sep_ac (sep_emp_intro hm5)

@[expose] public def sha384CtxInitSpec : Spec [i64] [i32] :=
  fun (sha, ()) m Q _ =>
    ∃ R, (region sha 208 ⋆ R) m ∧
      ∀ m', (Sha512Ctx208Mem Sha512CtxState.init384 sha ⋆ R) m' → Q (1#32, ()) m'

public theorem sha384CtxInit_wp (Γ : Env) :
    ∀ xs m Q X, sha384CtxInitSpec xs m Q X → Func.wp Γ sha384CtxInitFn.body xs m Q X := by
  rintro ⟨sha, ⟨⟩⟩ m Q X ⟨R, hm, hQ⟩
  dsimp only [Func.wp, sha384CtxInitFn]; rw [split_region208 sha] at hm
  let Rrest := region (sha + 64) 2 ⋆ region (sha + 66) 2 ⋆ region (sha + 68) 4 ⋆
    region (sha + 72) 8 ⋆ region (sha + 80) 128 ⋆ R
  have h64 : region sha 64 = region sha (8 * 8) := rfl
  obtain ⟨ws, hws, hmA⟩ := sep_region_to_array64 (a := sha) (k := 8) (R := Rrest)
    (by decide) (by dsimp only [Rrest]; rw [h64] at hm; exact sep_ac hm)
  t_wp_unfold
  rcases ws with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, _ | ⟨x3, _ | ⟨x4, _ | ⟨x5, _ | ⟨x6, _ |
      ⟨x7, _ | _⟩⟩⟩⟩⟩⟩⟩⟩ <;> try (simp at hws; done)
  have s0 := store_array64 (i := 0) initState384Ctx.h0 (by simp) hmA
  simp only [Nat.mul_zero, BitVec.add_zero] at s0
  have s1 := store_array64 (i := 1) initState384Ctx.h1 (by simp) s0.2
  have s2 := store_array64 (i := 2) initState384Ctx.h2 (by simp) s1.2
  have s3 := store_array64 (i := 3) initState384Ctx.h3 (by simp) s2.2
  have s4 := store_array64 (i := 4) initState384Ctx.h4 (by simp) s3.2
  have s5 := store_array64 (i := 5) initState384Ctx.h5 (by simp) s4.2
  have s6 := store_array64 (i := 6) initState384Ctx.h6 (by simp) s5.2
  have s7 := store_array64 (i := 7) initState384Ctx.h7 (by simp) s6.2
  have hlist :
      (((((((([x0, x1, x2, x3, x4, x5, x6, x7].set 0 initState384Ctx.h0).set 1
        initState384Ctx.h1).set 2 initState384Ctx.h2).set 3 initState384Ctx.h3).set 4
        initState384Ctx.h4).set 5 initState384Ctx.h5).set 6 initState384Ctx.h6).set 7
        initState384Ctx.h7) = initState384Ctx.toList := rfl
  have hstArr := s7.2
  rw [hlist] at hstArr
  dsimp only [Rrest] at hstArr
  obtain ⟨ok1, hm2⟩ := store_region_scalar (t := i16) rfl rfl (by decide) 0#16
    (R := array64 sha initState384Ctx.toList ⋆ region (sha + 66) 2 ⋆ region (sha + 68) 4 ⋆
      region (sha + 72) 8 ⋆ region (sha + 80) 128 ⋆ R) (by decide) (sep_ac hstArr)
  obtain ⟨ok2, hm3⟩ := store_region_scalar (t := i16) rfl rfl (by decide) 48#16
    (R := array64 sha initState384Ctx.toList ⋆ bytes (sha + 64) (Int.toBytes 2 (0#16).toInt) ⋆
      region (sha + 68) 4 ⋆ region (sha + 72) 8 ⋆ region (sha + 80) 128 ⋆ R)
    (by decide) (sep_ac hm2)
  obtain ⟨ok3, hm4⟩ := store_region_scalar (t := i32) rfl rfl (by decide) 0#32
    (R := array64 sha initState384Ctx.toList ⋆ bytes (sha + 64) (Int.toBytes 2 (0#16).toInt) ⋆
      bytes (sha + 66) (Int.toBytes 2 (48#16).toInt) ⋆
      region (sha + 72) 8 ⋆ region (sha + 80) 128 ⋆ R) (by decide) (sep_ac hm3)
  obtain ⟨ok4, hm5⟩ := store_region_scalar (t := i64) rfl rfl (by decide) 0#64
    (R := array64 sha initState384Ctx.toList ⋆ bytes (sha + 64) (Int.toBytes 2 (0#16).toInt) ⋆
      bytes (sha + 66) (Int.toBytes 2 (48#16).toInt) ⋆
      bytes (sha + 68) (Int.toBytes 4 (0#32).toInt) ⋆ region (sha + 80) 128 ⋆ R)
    (by decide) (sep_ac hm4)
  refine ⟨s0.1, s1.1, s2.1, s3.1, s4.1, s5.1, s6.1, s7.1, ok1, ok2, ok3, ok4, hQ _ ?_⟩
  dsimp only [Sha512Ctx208Mem, Sha512CtxState.init384, List.length_nil]
  have hnil : bytes (sha + 80) ([] : List UInt8) = emp := by unfold bytes; rw [← eq_nil_At]
  rw [hnil, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero, Nat.sub_zero]
  exact sep_ac (sep_emp_intro hm5)

@[expose] public def sha512CtxStoreBeNSpec : Spec [i64, i64, i64] [] :=
  fun (out, st, nwords, ()) m Q _ =>
    ∃ (s : State512) (R : Mem 64 → Prop), nwords.toNat ≤ 8 ∧
      (region out (8 * nwords.toNat) ⋆ array64 st s.toList ⋆ R) m ∧
      ∀ m', (bytes out (s.toBytesBE.take (8 * nwords.toNat)) ⋆ array64 st s.toList ⋆ R) m' →
        Q () m'

public theorem sha512CtxStoreBeN_wp (Γ : Env) :
    ∀ xs m Q X, sha512CtxStoreBeNSpec xs m Q X →
      Func.wp Γ sha512CtxStoreBeNFn.body xs m Q X := by
  rintro ⟨out, st, nw, ⟨⟩⟩ m Q X ⟨s, R, hnw, hm, hQ⟩
  obtain ⟨outBs, ho_len, hm0⟩ := sep_region_to_bytes (a := out) (n := 8 * nw.toNat)
    (R := array64 st s.toList ⋆ R) (sep_ac hm)
  have hsl : s.toList.length = 8 := state512_toList_length s
  dsimp only [Func.wp, sha512CtxStoreBeNFn]
  refine wp_join0 (fun ml => (bytes out (s.toBytesBE.take (8 * nw.toNat)) ⋆
      array64 st s.toList ⋆ R) ml) (fun _ ml hml => hQ ml hml) fun B hB => ?_
  refine wp_while_state1 (t := i64) (BitVec.ofNat 64) (fun i => nw.toNat - i)
    (fun i ml => i ≤ nw.toNat ∧ (bytes out ((s.toList.take i).flatMap u64ToBytesBE ++
      outBs.drop (8 * i)) ⋆ array64 st s.toList ⋆ R) ml)
    (fun J hJ => by t_wp_unfold; exact hJ 0 m ⟨Nat.zero_le _, by simpa using sep_ac hm0⟩)
    fun J i ml ⟨hi, hml⟩ ih => ?_
  t_wp_unfold; have hlt264 : i < 2 ^ 64 := Nat.lt_of_le_of_lt hi nw.isLt
  have hult := bv64_ult_iff (c := nw) hlt264; refine ⟨fun hc => ?_, fun hc => ?_⟩
  · have hlt : i < nw.toNat := hult.1 hc
    have hcur_len : ((s.toList.take i).flatMap u64ToBytesBE ++ outBs.drop (8 * i)).length =
        8 * nw.toNat := by
      rw [List.length_append, flatMap_u64ToBytesBE_length, List.length_take, List.length_drop,
        hsl, ho_len]; omega
    rw [bv64_toNat_ofNat_lt hlt264]
    refine ⟨s.toList[i]'(by omega),
      loadVal_array64 (R := bytes out ((s.toList.take i).flatMap u64ToBytesBE ++
        outBs.drop (8 * i)) ⋆ R) (by omega) (sep_ac hml), ?_⟩
    have hst := store_bytes_u64_be (base := out) (off := 8 * i) (s.toList[i]'(by omega))
      (bs := (s.toList.take i).flatMap u64ToBytesBE ++ outBs.drop (8 * i))
      (R := array64 st s.toList ⋆ R) (by rw [hcur_len]; omega) (by rw [hcur_len]; omega)
      (sep_ac hml)
    have hstep := list_storeBe_step outBs s i (by omega)
    let m1 := storeMem ml i64 (out + BitVec.ofNat 64 (8 * i)) (bswapBits (s.toList[i]'(by omega)))
    have hmNext : (bytes out ((s.toList.take (i + 1)).flatMap u64ToBytesBE ++
        outBs.drop (8 * (i + 1))) ⋆ (array64 st s.toList ⋆ R)) m1 := by
      rw [← hstep]; exact hst.2
    rw [bv64_add1_eq hlt264]
    exact ⟨hst.1, ih (i + 1) _ (by omega) ⟨by omega, sep_ac hmNext⟩⟩
  · have heq : i = nw.toNat := by have := hult.2 hc; omega
    have hflatTake : (s.toList.take nw.toNat).flatMap u64ToBytesBE =
        s.toBytesBE.take (8 * nw.toNat) := by
      rw [state512_toBytesBE_eq_flatMap]
      conv => rhs; rw [← List.take_append_drop nw.toNat s.toList, List.flatMap_append]
      rw [List.take_left' (by rw [flatMap_u64ToBytesBE_length, List.length_take, hsl]; omega)]
    rw [heq, List.drop_of_length_le (by omega), List.append_nil, hflatTake] at hml
    exact hB ml hml

private theorem sha512Ctx_ovf_iff (hi : BitVec 32) (lo len : BitVec 64) :
    (0x100000000#64).ule (BitVec.setWidth 64 hi +
      if (lo + len).ult len = true then (1 : Val i64) else (0 : Val i64)) =
      decide (2 ^ 96 ≤ hi.toNat * 2 ^ 64 + lo.toNat + len.toNat) := by
  have hhi : (BitVec.setWidth 64 hi).toNat = hi.toNat := by
    rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans hi.isLt (by decide))]
  have hlo : (lo + len).toNat = (lo.toNat + len.toNat) % 2 ^ 64 := BitVec.toNat_add lo len
  have hhiLt : hi.toNat < 2 ^ 32 := hi.isLt
  have hloLt : lo.toNat < 2 ^ 64 := lo.isLt
  have hlenLt : len.toNat < 2 ^ 64 := len.isLt
  by_cases hc : lo.toNat + len.toNat < 2 ^ 64
  · have hult : (lo + len).ult len = false := by
      simp [BitVec.ult, hlo, Nat.mod_eq_of_lt hc]
    have hzero : (BitVec.setWidth 64 hi + (0 : Val i64)).toNat = hi.toNat := by
      change (BitVec.setWidth 64 hi + 0#64).toNat = hi.toNat
      rw [BitVec.add_zero, hhi]
    simp only [hult, Bool.false_eq_true, ↓reduceIte, BitVec.ule, hzero]
    rw [show (0x100000000#64).toNat = 2 ^ 32 from rfl,
      decide_eq_false (by omega), decide_eq_false (by omega)]
  · have hult : (lo + len).ult len = true := by
      simp [BitVec.ult, hlo]; omega
    have hsum : (BitVec.setWidth 64 hi + (1 : Val i64)).toNat = hi.toNat + 1 := by
      change (BitVec.setWidth 64 hi + 1#64).toNat = hi.toNat + 1
      rw [BitVec.toNat_add, hhi, show (1#64 : BitVec 64).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by omega)]
    simp only [hult, ↓reduceIte, BitVec.ule, hsum]
    rw [show (0x100000000#64).toNat = 2 ^ 32 from rfl]
    by_cases hhi1 : 2 ^ 32 ≤ hi.toNat + 1
    · rw [decide_eq_true hhi1, decide_eq_true (by omega)]
    · rw [decide_eq_false hhi1, decide_eq_false (by omega)]

private theorem sha512Ctx_trunc_nhi (hi : BitVec 32) (c : Bool) :
    BitVec.setWidth 32 (BitVec.setWidth 64 hi +
      if c = true then (1 : BitVec 64) else (0 : BitVec 64)) =
      if c = true then hi + 1#32 else hi := by
  cases c
  · simp only [Bool.false_eq_true, ↓reduceIte]
    change BitVec.setWidth 32 (BitVec.setWidth 64 hi + 0#64) = hi
    rw [BitVec.add_zero]
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_setWidth, BitVec.toNat_setWidth,
      Nat.mod_eq_of_lt (Nat.lt_trans hi.isLt (by decide)), Nat.mod_eq_of_lt hi.isLt]
  · simp only [↓reduceIte]
    change BitVec.setWidth 32 (BitVec.setWidth 64 hi + 1#64) = hi + 1#32
    apply BitVec.eq_of_toNat_eq
    have hhi : (BitVec.setWidth 64 hi).toNat = hi.toNat := by
      rw [BitVec.toNat_setWidth, Nat.mod_eq_of_lt (Nat.lt_trans hi.isLt (by decide))]
    have hhiLt : hi.toNat < 2 ^ 32 := hi.isLt
    rw [BitVec.toNat_setWidth, BitVec.toNat_add, hhi, show (1#64 : BitVec 64).toNat = 1 from rfl,
      Nat.mod_eq_of_lt (by omega : hi.toNat + 1 < 2 ^ 64), BitVec.toNat_add,
      show (1#32 : BitVec 32).toNat = 1 from rfl]

@[expose] public def sha512CtxUpdate208Spec : Spec [i64, i64, i64, i64, i64] [i32] :=
  fun (cPtr, data, len, kptr, wptr, ()) m Q _ =>
    ∃ (c : Sha512CtxState) (R : Mem 64 → Prop),
      if 128 ≤ c.num.toNat then
        (bytes (cPtr + 64) (Int.toBytes 2 c.num.toBitVec.toInt) ⋆ R) m ∧ Q (0#32, ()) m
      else
        c.num.toNat = c.p.length ∧
        if len = 0#64 then
          (Sha512Ctx208Mem c cPtr ⋆ R) m ∧ Q (1#32, ()) m
        else if c.totalBytes + len.toNat < 2 ^ 96 then
          ∃ (bs : List UInt8), bs.length = len.toNat ∧
            (Sha512Ctx208Mem c cPtr ⋆ bytes data bs ⋆ array64 kptr k512Words ⋆
              region wptr 128 ⋆ R) m ∧
            ∀ m', (Sha512Ctx208Mem (c.update bs) cPtr ⋆ bytes data bs ⋆ array64 kptr k512Words ⋆
              region wptr 128 ⋆ R) m' → Q (1#32, ()) m'
        else
          (Sha512Ctx208Mem c cPtr ⋆ R) m ∧ Q (0#32, ()) m

public theorem sha512CtxUpdate208_wp {Γ : Env}
    (hCopy : Γ.Has "sha512_copy_bytes" sha512CopyBytesSpec)
    (hCompW : Γ.Has "sha512_compress_w" sha512CompressWSpec)
    (hCompB : Γ.Has "sha512_compress_blocks" sha512CompressBlocksSpec) :
    ∀ xs m Q X, sha512CtxUpdate208Spec xs m Q X →
      Func.wp Γ sha512CtxUpdate208Fn.body xs m Q X := by
  rintro ⟨cPtr, data, len, kptr, wptr, ⟨⟩⟩ m Q X ⟨c, R, hspec⟩
  dsimp only [Func.wp, sha512CtxUpdate208Fn]; t_wp_unfold
  have hnumSet : (BitVec.setWidth 64 c.num.toBitVec).toNat = c.num.toNat := by
    rw [BitVec.toNat_setWidth, UInt16.toNat_toBitVec,
      Nat.mod_eq_of_lt (by have := c.num.toBitVec.isLt; simp only [UInt16.toNat_toBitVec] at this
                           omega)]
  have hbadEq : (128 : BitVec 64).ule (BitVec.setWidth 64 c.num.toBitVec) =
      decide (128 ≤ c.num.toNat) := by
    simp [BitVec.ule, hnumSet, BitVec.toNat_ofNat]
  by_cases hbad : 128 ≤ c.num.toNat
  · rw [ite_eq_left hbad] at hspec; rcases hspec with ⟨hm, hQ⟩
    have hldNum := loadVal_scalar (t := i16) rfl rfl (by decide) (by decide) (a := cPtr + 64)
      c.num.toBitVec (R := R) hm
    refine ⟨c.num.toBitVec, hldNum, ?_⟩
    rw [hbadEq, decide_eq_true hbad]
    exact ⟨fun _ => hQ, fun hf => Bool.noConfusion hf⟩
  · rw [ite_eq_right hbad] at hspec; rcases hspec with ⟨hnumEq, hspec⟩
    have hpLt : c.p.length < 128 := by omega
    have hzext : BitVec.setWidth 64 c.num.toBitVec = BitVec.ofNat 64 c.p.length := by
      apply BitVec.eq_of_toNat_eq
      rw [hnumSet, hnumEq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    by_cases hlen0 : len = 0#64
    · rw [ite_eq_left hlen0] at hspec; rcases hspec with ⟨hm, hQ⟩
      dsimp only [Sha512Ctx208Mem] at hm
      have hldNum := loadVal_scalar (t := i16) rfl rfl (by decide) (by decide) (a := cPtr + 64)
        c.num.toBitVec
        (R := array64 cPtr c.h.toList ⋆ bytes (cPtr + 66) (Int.toBytes 2 c.mdLen.toBitVec.toInt) ⋆
          bytes (cPtr + 68) (Int.toBytes 4 c.bytesHigh.toBitVec.toInt) ⋆
          bytes (cPtr + 72) (Int.toBytes 8 c.bytesLow.toBitVec.toInt) ⋆ bytes (cPtr + 80) c.p ⋆
          region (cPtr + 80 + BitVec.ofNat 64 c.p.length) (128 - c.p.length) ⋆ R) (sep_ac hm)
      refine ⟨c.num.toBitVec, hldNum, ?_⟩
      rw [hbadEq, decide_eq_false hbad]
      refine ⟨fun ht => Bool.noConfusion ht, fun _ => ?_⟩
      exact ⟨fun _ => hQ, fun hne => absurd hlen0 hne⟩
    · rw [ite_eq_right hlen0] at hspec
      by_cases h96 : c.totalBytes + len.toNat < 2 ^ 96
      · rw [ite_eq_left h96] at hspec; rcases hspec with ⟨bs, hbsLen, hm, hQ⟩
        have hpos : 0 < bs.length := by
          rw [hbsLen]
          have : len.toNat ≠ 0 := fun hz => hlen0 (BitVec.eq_of_toNat_eq (by simpa using hz))
          omega
        have hneEmpty : bs.isEmpty = false := by
          cases bs with | nil => simp at hpos | cons _ _ => rfl
        dsimp only [Sha512Ctx208Mem] at hm
        have hldNum := loadVal_scalar (t := i16) rfl rfl (by decide) (by decide) (a := cPtr + 64)
          c.num.toBitVec
          (R := array64 cPtr c.h.toList ⋆
            bytes (cPtr + 66) (Int.toBytes 2 c.mdLen.toBitVec.toInt) ⋆
            bytes (cPtr + 68) (Int.toBytes 4 c.bytesHigh.toBitVec.toInt) ⋆
            bytes (cPtr + 72) (Int.toBytes 8 c.bytesLow.toBitVec.toInt) ⋆ bytes (cPtr + 80) c.p ⋆
            region (cPtr + 80 + BitVec.ofNat 64 c.p.length) (128 - c.p.length) ⋆ bytes data bs ⋆
            array64 kptr k512Words ⋆ region wptr 128 ⋆ R) (sep_ac hm)
        let Rlo := array64 cPtr c.h.toList ⋆
          bytes (cPtr + 64) (Int.toBytes 2 c.num.toBitVec.toInt) ⋆
          bytes (cPtr + 66) (Int.toBytes 2 c.mdLen.toBitVec.toInt) ⋆
          bytes (cPtr + 68) (Int.toBytes 4 c.bytesHigh.toBitVec.toInt) ⋆ bytes (cPtr + 80) c.p ⋆
          region (cPtr + 80 + BitVec.ofNat 64 c.p.length) (128 - c.p.length) ⋆ bytes data bs ⋆
          array64 kptr k512Words ⋆ region wptr 128 ⋆ R
        have hldLo := loadVal_scalar (t := i64) rfl rfl (by decide) (by decide)
          (a := cPtr + 72) c.bytesLow.toBitVec (R := Rlo) (by dsimp only [Rlo]; exact sep_ac hm)
        have hldHi0 := loadVal_scalar (t := i32) rfl rfl (by decide) (by decide)
          (a := cPtr + 68) c.bytesHigh.toBitVec
          (R := array64 cPtr c.h.toList ⋆
            bytes (cPtr + 64) (Int.toBytes 2 c.num.toBitVec.toInt) ⋆
            bytes (cPtr + 66) (Int.toBytes 2 c.mdLen.toBitVec.toInt) ⋆
            bytes (cPtr + 72) (Int.toBytes 8 c.bytesLow.toBitVec.toInt) ⋆ bytes (cPtr + 80) c.p ⋆
            region (cPtr + 80 + BitVec.ofNat 64 c.p.length) (128 - c.p.length) ⋆ bytes data bs ⋆
            array64 kptr k512Words ⋆ region wptr 128 ⋆ R) (sep_ac hm)
        let lo1 : BitVec 64 := c.bytesLow.toBitVec + len
        have hstLo := store_scalar (t := i64) rfl rfl (by decide) (a := cPtr + 72) lo1 (R := Rlo)
          (Int.toBytes_length 8 _) (by decide) (by dsimp only [Rlo]; exact sep_ac hm)
        let Rhi := array64 cPtr c.h.toList ⋆
          bytes (cPtr + 64) (Int.toBytes 2 c.num.toBitVec.toInt) ⋆
          bytes (cPtr + 66) (Int.toBytes 2 c.mdLen.toBitVec.toInt) ⋆
          bytes (cPtr + 72) (Int.toBytes 8 lo1.toInt) ⋆ bytes (cPtr + 80) c.p ⋆
          region (cPtr + 80 + BitVec.ofNat 64 c.p.length) (128 - c.p.length) ⋆ bytes data bs ⋆
          array64 kptr k512Words ⋆ region wptr 128 ⋆ R
        let carry : Bool := lo1.ult len
        let hi1 : BitVec 32 :=
          if carry = true then c.bytesHigh.toBitVec + 1#32 else c.bytesHigh.toBitVec
        have hstHi := store_scalar (t := i32) rfl rfl (by decide) (a := cPtr + 68) hi1 (R := Rhi)
          (Int.toBytes_length 4 _) (by decide)
          (by dsimp only [Rlo, Rhi] at hstLo ⊢; exact sep_ac hstLo.2)
        have haddPair : c.addLen (UInt64.ofNat bs.length) =
            (UInt32.ofBitVec hi1, UInt64.ofBitVec lo1) := by
          have hlenU64 : UInt64.ofNat bs.length = UInt64.ofBitVec len := by
            apply UInt64.toBitVec_inj.mp; apply BitVec.eq_of_toNat_eq; simp [hbsLen]
          dsimp only [Sha512CtxState.addLen, hi1, lo1, carry]; rw [hlenU64]
          have hloEq : (c.bytesLow + UInt64.ofBitVec len).toBitVec =
              c.bytesLow.toBitVec + len := rfl
          have hltIff : (c.bytesLow + UInt64.ofBitVec len < UInt64.ofBitVec len) ↔
              (c.bytesLow.toBitVec + len).ult len = true := by
            simp [UInt64.lt_iff_toBitVec_lt, BitVec.lt_def, BitVec.ult, hloEq]
          by_cases hc : (c.bytesLow.toBitVec + len).ult len = true
          · rw [ite_eq_left hc, ite_eq_left (hltIff.mpr hc)]; rfl
          · rw [ite_eq_right hc, ite_eq_right (fun h => hc (hltIff.mp h))]; rfl
        have hovfF := sha512Ctx_ovf_iff c.bytesHigh.toBitVec c.bytesLow.toBitVec len
        rw [decide_eq_false (by dsimp only [Sha512CtxState.totalBytes] at h96; simp only
          [UInt32.toNat_toBitVec, UInt64.toNat_toBitVec]; omega)] at hovfF
        refine ⟨c.num.toBitVec, hldNum, ?_⟩
        rw [hbadEq, decide_eq_false hbad]
        refine ⟨fun ht => Bool.noConfusion ht, fun _ => ?_⟩
        refine ⟨fun heq => absurd heq hlen0, fun _ => ⟨c.bytesLow.toBitVec, hldLo,
          c.bytesHigh.toBitVec, hldHi0, ?_⟩⟩
        refine ⟨fun ht => Bool.noConfusion (ht.symm.trans hovfF), fun _ => ?_⟩
        have htruncHi : BitVec.setWidth 32 (BitVec.setWidth 64 c.bytesHigh.toBitVec +
            if (c.bytesLow.toBitVec + len).ult len = true then
              (1 : BitVec 64) else (0 : BitVec 64)) = hi1 :=
          sha512Ctx_trunc_nhi c.bytesHigh.toBitVec carry
        refine ⟨hstLo.1, hstHi.1, ?_⟩
        refine (congrArg (wp Γ Q X _)
          (congrArg (storeMem (storeMem m i64 (cPtr + 72) lo1) i32 (cPtr + 68)) htruncHi)).mpr ?_
        let Rmeta := bytes (cPtr + 66) (Int.toBytes 2 c.mdLen.toBitVec.toInt) ⋆
          bytes (cPtr + 68) (Int.toBytes 4 hi1.toInt) ⋆
          bytes (cPtr + 72) (Int.toBytes 8 lo1.toInt)
        refine wp_join_group (fun (datA, lenA, ()) mA =>
            ∃ (hA : State512) (bsA : List UInt8) (RA : Mem 64 → Prop),
              bsA.length = lenA.toNat ∧
              sha512CompressBlocks (bsA.length / 128) hA bsA 0 =
                sha512CompressBlocks ((c.p ++ bs).length / 128) c.h (c.p ++ bs) 0 ∧
              bsA.drop (128 * (bsA.length / 128)) =
                (c.p ++ bs).drop (128 * ((c.p ++ bs).length / 128)) ∧
              (array64 cPtr hA.toList ⋆ bytes (cPtr + 64) (Int.toBytes 2 (0#16).toInt) ⋆ Rmeta ⋆
                region (cPtr + 80) 128 ⋆ bytes datA bsA ⋆ array64 kptr k512Words ⋆
                region wptr 128 ⋆ RA) mA ∧
              (∀ m' (hF : State512) (remF : List UInt8), remF.length < 128 →
                (array64 cPtr hF.toList ⋆
                  bytes (cPtr + 64) (Int.toBytes 2 (BitVec.ofNat 16 remF.length).toInt) ⋆ Rmeta ⋆
                  bytes (cPtr + 80) remF ⋆
                  region (cPtr + 80 + BitVec.ofNat 64 remF.length) (128 - remF.length) ⋆
                  bytes datA bsA ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆ RA) m' →
                (array64 cPtr hF.toList ⋆
                  bytes (cPtr + 64) (Int.toBytes 2 (BitVec.ofNat 16 remF.length).toInt) ⋆ Rmeta ⋆
                  bytes (cPtr + 80) remF ⋆
                  region (cPtr + 80 + BitVec.ofNat 64 remF.length) (128 - remF.length) ⋆
                  bytes data bs ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆ R) m')) ?_ ?_
        · rintro _ ⟨datA, lenA, ⟨⟩⟩ mA ⟨hA, bsA, RA, hbsALen, hChainEq, hTailEq, hmA, hReA⟩
          dsimp only [Blocks.get_here]; t_wp_unfold
          have ⟨hq, hrem, _⟩ := bv64_stream_split lenA
          let q := bsA.length / 128; let rA := bsA.length % 128
          have hqbv : (lenA >>> (7 : Nat)).toNat = q := by rw [hq, ← hbsALen]
          have hrbv : (lenA &&& 127).toNat = rA := by rw [hrem, ← hbsALen]
          have hbsAFit : bsA.length ≤ 2 ^ 64 := hbsALen ▸ Nat.le_of_lt lenA.isLt
          refine wp_call_has hCompB (fun () m1 =>
              (array64 cPtr (sha512CompressBlocks q hA bsA 0).toList ⋆ bytes datA bsA ⋆
                array64 kptr k512Words ⋆ region wptr 128 ⋆
                (bytes (cPtr + 64) (Int.toBytes 2 (0#16).toInt) ⋆ Rmeta ⋆
                  region (cPtr + 80) 128 ⋆ RA)) m1)
            ⟨hA, bsA, bytes (cPtr + 64) (Int.toBytes 2 (0#16).toInt) ⋆ Rmeta ⋆
                region (cPtr + 80) 128 ⋆ RA,
              by dsimp only [Arg.val]; rw [hqbv]; exact Nat.mul_div_le _ 128, hbsAFit,
              by dsimp only [Arg.val]; exact sep_ac hmA,
              fun _ h => by dsimp only [Arg.val] at h; rwa [hqbv] at h⟩ fun () m1 hm1 => ?_
          t_wp_unfold
          have hoff : ((lenA >>> (7 : Nat)) <<< (7 : Nat)) = BitVec.ofNat 64 (128 * q) := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_shiftLeft, hqbv, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
              show (2 ^ 7 : Nat) = 128 from rfl, Nat.mul_comm]
          rw [hoff]
          let fullA := bsA.take (128 * q); let tailA := bsA.drop (128 * q)
          have hfullLen : fullA.length = 128 * q := List.length_take_of_le (Nat.mul_div_le _ 128)
          have htailLen : tailA.length = rA := by dsimp [tailA, rA]; rw [List.length_drop]; omega
          have hEqBsA : bytes datA bsA =
              (bytes datA fullA ⋆ bytes (datA + BitVec.ofNat 64 (128 * q)) tailA) := by
            conv => lhs; rw [← List.take_append_drop (128 * q) bsA]
            rw [bytes_append_sep datA fullA tailA
                (by rw [hfullLen, htailLen]; dsimp [q, rA]; omega),
              hfullLen]
          have hspB := region_split (a := cPtr + 80) (n1 := rA) (n2 := 128 - rA) (by omega)
          rw [show rA + (128 - rA) = 128 by omega] at hspB
          rw [hEqBsA, hspB] at hm1
          refine wp_call_has hCopy (fun () m2 => (bytes (cPtr + 80) (tailA.take rA) ⋆
              bytes (datA + BitVec.ofNat 64 (128 * q)) tailA ⋆
              (region (cPtr + 80 + BitVec.ofNat 64 rA) (128 - rA) ⋆
                array64 cPtr (sha512CompressBlocks q hA bsA 0).toList ⋆ bytes datA fullA ⋆
                array64 kptr k512Words ⋆ region wptr 128 ⋆
                bytes (cPtr + 64) (Int.toBytes 2 (0#16).toInt) ⋆ Rmeta ⋆ RA)) m2)
            ⟨tailA, region (cPtr + 80 + BitVec.ofNat 64 rA) (128 - rA) ⋆
                array64 cPtr (sha512CompressBlocks q hA bsA 0).toList ⋆ bytes datA fullA ⋆
                array64 kptr k512Words ⋆ region wptr 128 ⋆
                bytes (cPtr + 64) (Int.toBytes 2 (0#16).toInt) ⋆ Rmeta ⋆ RA,
              by dsimp only [Arg.val]; rw [hrbv, htailLen]; exact Nat.le_refl _, by omega,
              by dsimp only [Arg.val]; rw [hrbv]; exact sep_c512_a1 hm1,
              fun _ h => by dsimp only [Arg.val] at h; rwa [hrbv] at h⟩ fun () m2 hm2 => ?_
          t_wp_unfold; rw [List.take_of_length_le (by rw [htailLen]; exact Nat.le_refl _)] at hm2
          have htrunc : BitVec.setWidth 16 (lenA &&& 127) = BitVec.ofNat 16 rA := by
            apply BitVec.eq_of_toNat_eq
            rw [BitVec.toNat_setWidth, hrbv, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
          have hstN := store_scalar (t := i16) rfl rfl (by decide) (a := cPtr + 64)
            (BitVec.ofNat 16 rA)
            (R := bytes (cPtr + 80) tailA ⋆ bytes (datA + BitVec.ofNat 64 (128 * q)) tailA ⋆
              region (cPtr + 80 + BitVec.ofNat 64 rA) (128 - rA) ⋆
              array64 cPtr (sha512CompressBlocks q hA bsA 0).toList ⋆ bytes datA fullA ⋆
              array64 kptr k512Words ⋆ region wptr 128 ⋆ Rmeta ⋆ RA)
            (Int.toBytes_length 2 _) (by decide) (sep_ac hm2)
          refine ⟨hstN.1, ?_⟩
          rw [htrunc]
          let mN := storeMem m2 i16 (cPtr + 64) (BitVec.ofNat 16 rA)
          have hmFin : (array64 cPtr (sha512CompressBlocks q hA bsA 0).toList ⋆
              bytes (cPtr + 64) (Int.toBytes 2 (BitVec.ofNat 16 tailA.length).toInt) ⋆ Rmeta ⋆
              bytes (cPtr + 80) tailA ⋆
              region (cPtr + 80 + BitVec.ofNat 64 tailA.length) (128 - tailA.length) ⋆
              bytes datA bsA ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆ RA) mN := by
            rw [hEqBsA, htailLen]; exact sep_ac hstN.2
          have hmOut := hReA _ _ tailA (by rw [htailLen]; exact Nat.mod_lt _ (by decide)) hmFin
          refine hQ _ ?_
          dsimp only [Sha512CtxState.update]
          rw [hneEmpty, ite_eq_right Bool.false_ne_true, haddPair]
          dsimp only [Sha512Ctx208Mem, Rmeta] at hmOut ⊢
          rw [← hChainEq, ← hTailEq]
          have hrem16 : (UInt16.ofNat tailA.length).toBitVec = BitVec.ofNat 16 tailA.length := rfl
          rw [hrem16]; exact sep_ac hmOut
        · intro J hJ; t_wp_unfold
          rw [hzext]
          by_cases hp0 : c.p.length = 0
          · have hpnil : c.p = [] := List.eq_nil_of_length_eq_zero hp0
            refine ⟨fun _ => ?_, fun hne => absurd (by rw [hp0]; rfl) hne⟩
            have hnum0 : c.num.toBitVec = 0#16 := by
              apply BitVec.eq_of_toNat_eq; rw [UInt16.toNat_toBitVec, hnumEq, hp0]; rfl
            have hnilAt : bytes (cPtr + 80) c.p = emp := by
              rw [hpnil]; unfold bytes; rw [← eq_nil_At]
            refine hJ (data, len, ()) _ ⟨c.h, bs, R, hbsLen, by rw [hpnil, List.nil_append],
              by rw [hpnil, List.nil_append], ?_, fun _ _ _ _ h => h⟩
            dsimp only [Rhi, Rmeta] at hstHi ⊢
            rw [hnum0, hnilAt, hp0, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
              Nat.sub_zero] at hstHi
            let mHi := storeMem (storeMem m i64 (cPtr + 72) lo1) i32 (cPtr + 68) hi1
            have h1 : (emp ⋆ (array64 cPtr c.h.toList ⋆
                bytes (cPtr + 64) (Int.toBytes 2 (0#16).toInt) ⋆
                bytes (cPtr + 66) (Int.toBytes 2 c.mdLen.toBitVec.toInt) ⋆
                bytes (cPtr + 68) (Int.toBytes 4 hi1.toInt) ⋆
                bytes (cPtr + 72) (Int.toBytes 8 lo1.toInt) ⋆
                region (cPtr + 80) 128 ⋆ bytes data bs ⋆ array64 kptr k512Words ⋆
                region wptr 128 ⋆ R)) mHi := sep_ac hstHi.2
            rw [sep_comm emp _, sep_emp] at h1; exact sep_ac h1
          · have hpNe : BitVec.ofNat 64 c.p.length ≠ 0#64 := fun h => hp0 (by
              have := congrArg BitVec.toNat h
              rwa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this)
            refine ⟨fun heq => absurd heq hpNe, fun _ => ?_⟩
            let need := 128 - c.p.length
            rw [show (128 : BitVec 64) - BitVec.ofNat 64 c.p.length = BitVec.ofNat 64 need from
              bv64_sub_nat_ctx 128 c.p.length (by omega) (by decide)]
            have huleEq : (BitVec.ofNat 64 need).ule len = decide (need ≤ bs.length) := by
              simp [BitVec.ule, BitVec.toNat_ofNat,
                Nat.mod_eq_of_lt (by omega : need < 2 ^ 64), hbsLen]
            rw [huleEq]
            by_cases hcan : need ≤ bs.length
            · rw [decide_eq_true hcan]; refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
              have hneedBv : (BitVec.ofNat 64 need).toNat = need := by
                rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
              refine wp_call_has hCopy (fun () m1 =>
                  (bytes (cPtr + 80 + BitVec.ofNat 64 c.p.length) (bs.take need) ⋆
                    bytes data bs ⋆ (array64 cPtr c.h.toList ⋆
                    bytes (cPtr + 64) (Int.toBytes 2 c.num.toBitVec.toInt) ⋆ Rmeta ⋆
                    bytes (cPtr + 80) c.p ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆ R)) m1)
                ⟨bs, array64 cPtr c.h.toList ⋆
                    bytes (cPtr + 64) (Int.toBytes 2 c.num.toBitVec.toInt) ⋆ Rmeta ⋆
                    bytes (cPtr + 80) c.p ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆ R,
                  by dsimp only [Arg.val]; rw [hneedBv]; exact hcan,
                  hbsLen ▸ Nat.le_of_lt len.isLt,
                  by dsimp only [Arg.val, Rhi, Rmeta] at hstHi ⊢
                     rw [hneedBv]; exact sep_ac hstHi.2,
                  fun _ h => by dsimp only [Arg.val] at h; rwa [hneedBv] at h⟩
                fun () m1 hm1 => ?_
              t_wp_unfold
              have hst0 := store_scalar (t := i16) rfl rfl (by decide) 0#16
                (R := bytes (cPtr + 80 + BitVec.ofNat 64 c.p.length) (bs.take need) ⋆
                  bytes data bs ⋆ array64 cPtr c.h.toList ⋆ Rmeta ⋆ bytes (cPtr + 80) c.p ⋆
                  array64 kptr k512Words ⋆ region wptr 128 ⋆ R)
                (Int.toBytes_length 2 _) (by decide) (sep_ac hm1)
              let fullBlk := c.p ++ bs.take need
              have hfullBlkLen : fullBlk.length = 128 := by
                simp [fullBlk, List.length_take_of_le hcan]; omega
              have hEqBlk : bytes (cPtr + 80) fullBlk =
                  (bytes (cPtr + 80) c.p ⋆
                    bytes (cPtr + 80 + BitVec.ofNat 64 c.p.length) (bs.take need)) :=
                bytes_append_sep (cPtr + 80) c.p (bs.take need)
                  (by simp [List.length_take_of_le hcan]; omega)
              refine ⟨hst0.1, wp_call_has hCompW (fun () m2 => (array64 cPtr
                  (sha512Compress c.h (Block512.ofBytesBE fullBlk)).toList ⋆
                  bytes (cPtr + 80) fullBlk ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆
                  (bytes (cPtr + 64) (Int.toBytes 2 (0#16).toInt) ⋆ Rmeta ⋆ bytes data bs ⋆ R)) m2)
                ⟨c.h, fullBlk, bytes (cPtr + 64) (Int.toBytes 2 (0#16).toInt) ⋆ Rmeta ⋆
                    bytes data bs ⋆ R, hfullBlkLen,
                  by dsimp only [Arg.val]; rw [hEqBlk]; exact sep_ac hst0.2,
                  fun wws hw m2 hm2 => by
                    dsimp only [Arg.val] at hm2
                    have hr := sep_array64_to_region (a := wptr) (n := 16) hw (by decide)
                      (R := array64 cPtr (sha512Compress c.h (Block512.ofBytesBE fullBlk)).toList ⋆
                        bytes (cPtr + 80) fullBlk ⋆ array64 kptr k512Words ⋆
                        bytes (cPtr + 64) (Int.toBytes 2 (0#16).toInt) ⋆ Rmeta ⋆
                        bytes data bs ⋆ R) (sep_c512_a2 hm2)
                    rw [show 8 * 16 = 128 from rfl] at hr
                    dsimp only; exact sep_c512_a3 hr⟩ fun () m2 hm2 => ?_⟩
              t_wp_unfold
              let bs1 := bs.drop need
              have hbs1Len : bs1.length = (len - BitVec.ofNat 64 need).toNat := by
                rw [BitVec.toNat_sub_of_le (by
                    simp only [BitVec.le_def, BitVec.toNat_ofNat,
                      Nat.mod_eq_of_lt (by omega : need < 2 ^ 64)]; omega),
                  BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : need < 2 ^ 64), ← hbsLen]
                simp [bs1]
              have hEqBs : bytes data bs =
                  (bytes data (bs.take need) ⋆ bytes (data + BitVec.ofNat 64 need) bs1) := by
                conv => lhs; rw [← List.take_append_drop need bs]
                rw [bytes_append_sep data (bs.take need) bs1
                    (by simp [bs1, List.length_take_of_le hcan]; have := len.isLt; omega),
                  List.length_take_of_le hcan]
              have hcat : c.p ++ bs = fullBlk ++ bs1 := by
                dsimp [fullBlk, bs1]; rw [List.append_assoc, List.take_append_drop]
              have hdivCat : (c.p ++ bs).length / 128 = 1 + bs1.length / 128 := by
                rw [hcat, List.length_append, hfullBlkLen]; omega
              have hChain1 : sha512CompressBlocks (bs1.length / 128)
                  (sha512Compress c.h (Block512.ofBytesBE fullBlk)) bs1 0 =
                  sha512CompressBlocks ((c.p ++ bs).length / 128) c.h (c.p ++ bs) 0 := by
                rw [hdivCat, hcat, sha512CompressBlocks_append_exact 1 (bs1.length / 128) c.h
                  fullBlk bs1 hfullBlkLen]; rfl
              have hTail1 : bs1.drop (128 * (bs1.length / 128)) =
                  (c.p ++ bs).drop (128 * ((c.p ++ bs).length / 128)) := by
                rw [hdivCat, hcat,
                  show 128 * (1 + bs1.length / 128) = fullBlk.length + 128 * (bs1.length / 128)
                  by rw [hfullBlkLen]; omega, List.drop_append,
                  List.drop_of_length_le (Nat.le_add_right _ _),
                  List.nil_append, Nat.add_sub_cancel_left]
              have hmReg := sep_bytes_to_region (a := cPtr + 80) (n := 128) hfullBlkLen
                (R := array64 cPtr (sha512Compress c.h (Block512.ofBytesBE fullBlk)).toList ⋆
                  array64 kptr k512Words ⋆ region wptr 128 ⋆
                  bytes (cPtr + 64) (Int.toBytes 2 (0#16).toInt) ⋆ Rmeta ⋆ bytes data bs ⋆ R)
                (sep_ac hm2)
              rw [hEqBs] at hmReg
              exact hJ (data + BitVec.ofNat 64 need, len - BitVec.ofNat 64 need, ()) m2
                ⟨sha512Compress c.h (Block512.ofBytesBE fullBlk), bs1,
                  bytes data (bs.take need) ⋆ R, hbs1Len, hChain1, hTail1, sep_ac hmReg,
                  fun _ _ _ _ hm' => by rw [hEqBs]; exact sep_ac hm'⟩
            · rw [decide_eq_false hcan]; refine ⟨fun ht => Bool.noConfusion ht, fun _ => ?_⟩
              have hbsLt : bs.length < need := by omega
              have hspR := region_split (a := cPtr + 80 + BitVec.ofNat 64 c.p.length)
                (n1 := bs.length) (n2 := need - bs.length) (by omega)
              rw [show bs.length + (need - bs.length) = need by omega,
                BitVec.add_assoc (cPtr + 80), ← BitVec.ofNat_add] at hspR
              have hmS := hstHi.2; dsimp only [Rhi] at hmS; rw [hspR] at hmS
              refine wp_call_has hCopy (fun () m1 =>
                  (bytes (cPtr + 80 + BitVec.ofNat 64 c.p.length) (bs.take bs.length) ⋆
                    bytes data bs ⋆
                    (region (cPtr + 80 + BitVec.ofNat 64 (c.p.length + bs.length))
                      (need - bs.length) ⋆ array64 cPtr c.h.toList ⋆
                      bytes (cPtr + 64) (Int.toBytes 2 c.num.toBitVec.toInt) ⋆
                      Rmeta ⋆ bytes (cPtr + 80) c.p ⋆ array64 kptr k512Words ⋆
                      region wptr 128 ⋆ R)) m1)
                ⟨bs, region (cPtr + 80 + BitVec.ofNat 64 (c.p.length + bs.length))
                    (need - bs.length) ⋆ array64 cPtr c.h.toList ⋆
                    bytes (cPtr + 64) (Int.toBytes 2 c.num.toBitVec.toInt) ⋆
                    Rmeta ⋆ bytes (cPtr + 80) c.p ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆ R,
                  by dsimp only [Arg.val]; rw [hbsLen]; exact Nat.le_refl _,
                  hbsLen ▸ Nat.le_of_lt len.isLt,
                  by dsimp only [Arg.val, Rmeta]; rw [← hbsLen]; exact sep_c512_a4 hmS,
                  fun _ h => by dsimp only [Arg.val] at h; rwa [← hbsLen] at h⟩
                fun () m1 hm1 => ?_
              t_wp_unfold; rw [List.take_length] at hm1
              have hsumLen : c.p.length + bs.length < 128 := by omega
              have htrunc : BitVec.setWidth 16 (BitVec.ofNat 64 c.p.length + len) =
                  BitVec.ofNat 16 (c.p.length + bs.length) := by
                apply BitVec.eq_of_toNat_eq
                rw [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat, ← hbsLen,
                  Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega),
                  BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
              have hstN := store_scalar (t := i16) rfl rfl (by decide) (a := cPtr + 64)
                (BitVec.ofNat 16 (c.p.length + bs.length))
                (R := bytes (cPtr + 80 + BitVec.ofNat 64 c.p.length) bs ⋆ bytes data bs ⋆
                  region (cPtr + 80 + BitVec.ofNat 64 (c.p.length + bs.length)) (need - bs.length) ⋆
                  array64 cPtr c.h.toList ⋆ Rmeta ⋆ bytes (cPtr + 80) c.p ⋆ array64 kptr k512Words ⋆
                  region wptr 128 ⋆ R)
                (Int.toBytes_length 2 _) (by decide) (sep_ac hm1)
              refine ⟨hstN.1, ?_⟩
              rw [htrunc]; refine hQ _ ?_
              dsimp only [Sha512CtxState.update]
              rw [hneEmpty, ite_eq_right Bool.false_ne_true, haddPair]
              have hdiv0 : (c.p ++ bs).length / 128 = 0 := Nat.div_eq_of_lt (by simp; omega)
              rw [hdiv0, Nat.mul_zero, List.drop_zero]
              dsimp only [sha512CompressBlocks, Sha512Ctx208Mem, Rmeta]
              rw [bytes_append_sep (cPtr + 80) c.p bs (by omega), List.length_append]
              have hnum16 : (UInt16.ofNat (c.p.length + bs.length)).toBitVec =
                  BitVec.ofNat 16 (c.p.length + bs.length) := rfl
              rw [hnum16, show 128 - (c.p.length + bs.length) = need - bs.length by omega]
              exact sep_c512_a5 hstN.2
      · rw [ite_eq_right h96] at hspec; rcases hspec with ⟨hm, hQ⟩
        dsimp only [Sha512Ctx208Mem] at hm
        have hldNum := loadVal_scalar (t := i16) rfl rfl (by decide) (by decide) (a := cPtr + 64)
          c.num.toBitVec
          (R := array64 cPtr c.h.toList ⋆
            bytes (cPtr + 66) (Int.toBytes 2 c.mdLen.toBitVec.toInt) ⋆
            bytes (cPtr + 68) (Int.toBytes 4 c.bytesHigh.toBitVec.toInt) ⋆
            bytes (cPtr + 72) (Int.toBytes 8 c.bytesLow.toBitVec.toInt) ⋆ bytes (cPtr + 80) c.p ⋆
            region (cPtr + 80 + BitVec.ofNat 64 c.p.length) (128 - c.p.length) ⋆ R) (sep_ac hm)
        have hldLo := loadVal_scalar (t := i64) rfl rfl (by decide) (by decide) (a := cPtr + 72)
          c.bytesLow.toBitVec
          (R := array64 cPtr c.h.toList ⋆
            bytes (cPtr + 64) (Int.toBytes 2 c.num.toBitVec.toInt) ⋆
            bytes (cPtr + 66) (Int.toBytes 2 c.mdLen.toBitVec.toInt) ⋆
            bytes (cPtr + 68) (Int.toBytes 4 c.bytesHigh.toBitVec.toInt) ⋆ bytes (cPtr + 80) c.p ⋆
            region (cPtr + 80 + BitVec.ofNat 64 c.p.length) (128 - c.p.length) ⋆ R) (sep_ac hm)
        have hldHi := loadVal_scalar (t := i32) rfl rfl (by decide) (by decide) (a := cPtr + 68)
          c.bytesHigh.toBitVec
          (R := array64 cPtr c.h.toList ⋆
            bytes (cPtr + 64) (Int.toBytes 2 c.num.toBitVec.toInt) ⋆
            bytes (cPtr + 66) (Int.toBytes 2 c.mdLen.toBitVec.toInt) ⋆
            bytes (cPtr + 72) (Int.toBytes 8 c.bytesLow.toBitVec.toInt) ⋆ bytes (cPtr + 80) c.p ⋆
            region (cPtr + 80 + BitVec.ofNat 64 c.p.length) (128 - c.p.length) ⋆ R) (sep_ac hm)
        have hovfT := sha512Ctx_ovf_iff c.bytesHigh.toBitVec c.bytesLow.toBitVec len
        rw [decide_eq_true (by dsimp only [Sha512CtxState.totalBytes] at h96; simp only
          [UInt32.toNat_toBitVec, UInt64.toNat_toBitVec]; omega)] at hovfT
        refine ⟨c.num.toBitVec, hldNum, ?_⟩
        rw [hbadEq, decide_eq_false hbad]
        refine ⟨fun ht => Bool.noConfusion ht, fun _ => ?_⟩
        refine ⟨fun heq => absurd heq hlen0, fun _ => ⟨c.bytesLow.toBitVec, hldLo,
          c.bytesHigh.toBitVec, hldHi, ?_⟩⟩
        exact ⟨fun _ => hQ, fun hf => Bool.noConfusion (hf.symm.trans hovfT)⟩

private theorem store_u64_be_112_120_ctx {buf : BitVec 64} {pfx sfx : List UInt8}
    (hp : pfx.length = 112) (hs : sfx.length = 16) (hi lo : BitVec 64) {R : Mem 64 → Prop}
    {m : Mem 64} (hm : (bytes buf (pfx ++ sfx) ⋆ R) m) :
    let m1 := storeMem m i64 (buf + 112#64) (bswapBits hi)
    storeOk m i64 (buf + 112#64) ∧ storeOk m1 i64 (buf + 120#64) ∧
      (bytes buf (pfx ++ u64ToBytesBE hi ++ u64ToBytesBE lo) ⋆ R)
        (storeMem m1 i64 (buf + 120#64) (bswapBits lo)) := by
  have h128 : (pfx ++ sfx).length = 128 := by simp [hp, hs]
  have s1 := store_bytes_u64_be (base := buf) (bs := pfx ++ sfx) (off := 112) hi
    (by rw [h128]; decide) (by rw [h128]; decide) hm
  have h128_1 : ((pfx ++ sfx).take 112 ++ u64ToBytesBE hi ++ (pfx ++ sfx).drop 120).length = 128 :=
    by simp [u64ToBytesBE_length, h128]
  have s2 := store_bytes_u64_be (base := buf) (off := 120) lo
    (by rw [h128_1]; decide) (by rw [h128_1]; decide) s1.2
  rw [store112_120_step pfx sfx hp hs hi lo] at s2
  exact ⟨s1.1, s2.1, s2.2⟩

private theorem ctxFinal208_finish_wp {Γ : Env} {Q : Post [i32]} {X : XPost}
    (hCompW : Γ.Has "sha512_compress_w" sha512CompressWSpec)
    (hStoreN : Γ.Has "sha512_ctx_store_be_n" sha512CtxStoreBeNSpec)
    (hCleanse : Γ.Has "OPENSSL_cleanse" opensslCleanseSpec)
    {out sha kptr wptr : BitVec 64} {c : Sha512CtxState} {s1 : State512} {pfx sfx : List UInt8}
    {hi lo : BitVec 64} {nw : BitVec 64} {R : Mem 64 → Prop} {m : Mem 64}
    (hp : pfx.length = 112) (hs : sfx.length = 16)
    (hnw : nw.toNat = c.mdLen.toNat / 8) (hmd : c.mdLen.toNat = 64 ∨ c.mdLen.toNat = 48)
    (hfin : sha512Compress s1 (Block512.ofBytesBE (pfx ++ u64ToBytesBE hi ++ u64ToBytesBE lo)) =
      sha512FinalizeTail c.h c.p c.totalBytes)
    (hm : (bytes (sha + 80) (pfx ++ sfx) ⋆ array64 sha s1.toList ⋆
      bytes (sha + 64) (Int.toBytes 2 c.num.toBitVec.toInt) ⋆
      bytes (sha + 66) (Int.toBytes 2 c.mdLen.toBitVec.toInt) ⋆
      bytes (sha + 68) (Int.toBytes 4 c.bytesHigh.toBitVec.toInt) ⋆
      bytes (sha + 72) (Int.toBytes 8 c.bytesLow.toBitVec.toInt) ⋆
      region out c.mdLen.toNat ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆ R) m)
    (hQ : ∀ m', (bytes out c.final ⋆ bytes sha (List.replicate 208 0) ⋆
      array64 kptr k512Words ⋆ region wptr 128 ⋆ R) m' → Q (1#32, ()) m') :
    let m1 := storeMem m i64 (sha + 80#64 + 112#64) (bswapBits hi)
    storeOk m i64 (sha + 80#64 + 112#64) ∧ storeOk m1 i64 (sha + 80#64 + 120#64) ∧
      wp Γ Q X (.call (as := [i64, i64, i64, i64]) (bs := []) "sha512_compress_w"
        (.var sha, .var (sha + 80#64), .var kptr, .var wptr, ()) fun _ =>
        .call (as := [i64, i64, i64]) (bs := []) "sha512_ctx_store_be_n"
          (.var out, .var sha, .var nw, ()) fun _ =>
        .call (as := [i64, i64]) (bs := []) "OPENSSL_cleanse"
          (.var sha, .imm 208#64, ()) fun _ => .ret (.imm 1#32, ()))
      (storeMem m1 i64 (sha + 80#64 + 120#64) (bswapBits lo)) := by
  let Rfin := array64 sha s1.toList ⋆ bytes (sha + 64) (Int.toBytes 2 c.num.toBitVec.toInt) ⋆
    bytes (sha + 66) (Int.toBytes 2 c.mdLen.toBitVec.toInt) ⋆
    bytes (sha + 68) (Int.toBytes 4 c.bytesHigh.toBitVec.toInt) ⋆
    bytes (sha + 72) (Int.toBytes 8 c.bytesLow.toBitVec.toInt) ⋆
    region out c.mdLen.toNat ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆ R
  obtain ⟨hok1, hok2, hm3⟩ := store_u64_be_112_120_ctx (buf := sha + 80) hp hs hi lo
    (R := Rfin) (sep_c512_f0 hm)
  let blk := pfx ++ u64ToBytesBE hi ++ u64ToBytesBE lo
  have hblkLen : blk.length = 128 := by simp [blk, hp, u64ToBytesBE_length]
  have h8nw : 8 * nw.toNat = c.mdLen.toNat := by rcases hmd with h | h <;> omega
  have hnwLe : nw.toNat ≤ 8 := by rcases hmd with h | h <;> omega
  refine ⟨hok1, hok2, wp_call_has hCompW (fun () m4 => (array64 sha
      (sha512FinalizeTail c.h c.p c.totalBytes).toList ⋆ bytes (sha + 80) blk ⋆
      array64 kptr k512Words ⋆ region wptr 128 ⋆
      (bytes (sha + 64) (Int.toBytes 2 c.num.toBitVec.toInt) ⋆
       bytes (sha + 66) (Int.toBytes 2 c.mdLen.toBitVec.toInt) ⋆
       bytes (sha + 68) (Int.toBytes 4 c.bytesHigh.toBitVec.toInt) ⋆
       bytes (sha + 72) (Int.toBytes 8 c.bytesLow.toBitVec.toInt) ⋆
       region out c.mdLen.toNat ⋆ R)) m4)
    ⟨s1, blk, bytes (sha + 64) (Int.toBytes 2 c.num.toBitVec.toInt) ⋆
       bytes (sha + 66) (Int.toBytes 2 c.mdLen.toBitVec.toInt) ⋆
       bytes (sha + 68) (Int.toBytes 4 c.bytesHigh.toBitVec.toInt) ⋆
       bytes (sha + 72) (Int.toBytes 8 c.bytesLow.toBitVec.toInt) ⋆
       region out c.mdLen.toNat ⋆ R, hblkLen,
      by dsimp only [Arg.val, blk, Rfin] at hm3 ⊢; exact sep_c512_f0_out hm3,
      fun wws hw m4 hm4 => by
      dsimp only [Arg.val] at hm4; rw [hfin] at hm4
      have hr := sep_array64_to_region (a := wptr) (n := 16) hw (by decide)
        (R := array64 sha (sha512FinalizeTail c.h c.p c.totalBytes).toList ⋆ bytes (sha + 80) blk ⋆
          array64 kptr k512Words ⋆ bytes (sha + 64) (Int.toBytes 2 c.num.toBitVec.toInt) ⋆
          bytes (sha + 66) (Int.toBytes 2 c.mdLen.toBitVec.toInt) ⋆
          bytes (sha + 68) (Int.toBytes 4 c.bytesHigh.toBitVec.toInt) ⋆
          bytes (sha + 72) (Int.toBytes 8 c.bytesLow.toBitVec.toInt) ⋆
          region out c.mdLen.toNat ⋆ R) (sep_c512_f1 hm4)
      rw [show 8 * 16 = 128 from rfl] at hr
      exact sep_c512_f2 hr⟩ fun () m4 hm4 => ?_⟩
  let stFin := sha512FinalizeTail c.h c.p c.totalBytes
  refine wp_call_has hStoreN (fun () m5 => (bytes out (stFin.toBytesBE.take c.mdLen.toNat) ⋆
      array64 sha stFin.toList ⋆ (bytes (sha + 80) blk ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆
      bytes (sha + 64) (Int.toBytes 2 c.num.toBitVec.toInt) ⋆
      bytes (sha + 66) (Int.toBytes 2 c.mdLen.toBitVec.toInt) ⋆
      bytes (sha + 68) (Int.toBytes 4 c.bytesHigh.toBitVec.toInt) ⋆
      bytes (sha + 72) (Int.toBytes 8 c.bytesLow.toBitVec.toInt) ⋆ R)) m5)
    ⟨stFin, bytes (sha + 80) blk ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆
      bytes (sha + 64) (Int.toBytes 2 c.num.toBitVec.toInt) ⋆
      bytes (sha + 66) (Int.toBytes 2 c.mdLen.toBitVec.toInt) ⋆
      bytes (sha + 68) (Int.toBytes 4 c.bytesHigh.toBitVec.toInt) ⋆
      bytes (sha + 72) (Int.toBytes 8 c.bytesLow.toBitVec.toInt) ⋆ R, hnwLe,
      by dsimp only [Arg.val]; rw [h8nw]; exact sep_ac hm4,
      fun _ h => by dsimp only [Arg.val] at h; rwa [h8nw] at h⟩
    fun () m5 hm5 => ?_
  have r0 := sep_array64_to_region (a := sha) (n := 8) (state512_toList_length stFin) (by decide)
    (R := bytes out c.final ⋆ bytes (sha + 80) blk ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆
      bytes (sha + 64) (Int.toBytes 2 c.num.toBitVec.toInt) ⋆
      bytes (sha + 66) (Int.toBytes 2 c.mdLen.toBitVec.toInt) ⋆
      bytes (sha + 68) (Int.toBytes 4 c.bytesHigh.toBitVec.toInt) ⋆
      bytes (sha + 72) (Int.toBytes 8 c.bytesLow.toBitVec.toInt) ⋆ R) (sep_ac hm5)
  have r1 := sep_bytes_to_region (a := sha + 64) (n := 2) (Int.toBytes_length 2 _)
    (R := region sha 64 ⋆ bytes out c.final ⋆ bytes (sha + 80) blk ⋆ array64 kptr k512Words ⋆
      region wptr 128 ⋆ bytes (sha + 66) (Int.toBytes 2 c.mdLen.toBitVec.toInt) ⋆
      bytes (sha + 68) (Int.toBytes 4 c.bytesHigh.toBitVec.toInt) ⋆
      bytes (sha + 72) (Int.toBytes 8 c.bytesLow.toBitVec.toInt) ⋆ R) (sep_ac r0)
  have r2 := sep_bytes_to_region (a := sha + 66) (n := 2) (Int.toBytes_length 2 _)
    (R := region sha 64 ⋆ region (sha + 64) 2 ⋆ bytes out c.final ⋆ bytes (sha + 80) blk ⋆
      array64 kptr k512Words ⋆ region wptr 128 ⋆
      bytes (sha + 68) (Int.toBytes 4 c.bytesHigh.toBitVec.toInt) ⋆
      bytes (sha + 72) (Int.toBytes 8 c.bytesLow.toBitVec.toInt) ⋆ R) (sep_ac r1)
  have r3 := sep_bytes_to_region (a := sha + 68) (n := 4) (Int.toBytes_length 4 _)
    (R := region sha 64 ⋆ region (sha + 64) 2 ⋆ region (sha + 66) 2 ⋆ bytes out c.final ⋆
      bytes (sha + 80) blk ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆
      bytes (sha + 72) (Int.toBytes 8 c.bytesLow.toBitVec.toInt) ⋆ R) (sep_ac r2)
  have r4 := sep_bytes_to_region (a := sha + 72) (n := 8) (Int.toBytes_length 8 _)
    (R := region sha 64 ⋆ region (sha + 64) 2 ⋆ region (sha + 66) 2 ⋆ region (sha + 68) 4 ⋆
      bytes out c.final ⋆ bytes (sha + 80) blk ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆ R)
    (sep_ac r3)
  have r5 := sep_bytes_to_region (a := sha + 80) (n := 128) hblkLen
    (R := region sha 64 ⋆ region (sha + 64) 2 ⋆ region (sha + 66) 2 ⋆ region (sha + 68) 4 ⋆
      region (sha + 72) 8 ⋆ bytes out c.final ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆ R)
    (sep_ac r4)
  have hm5r : (region sha 208 ⋆ (bytes out c.final ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆ R))
      m5 := by rw [split_region208 sha]; exact sep_ac r5
  refine wp_call_has hCleanse (fun () m6 => (bytes sha (List.replicate 208 0) ⋆
      (bytes out c.final ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆ R)) m6)
    ⟨_, hm5r, fun _ h => h⟩ fun () m6 hm6 => by t_wp_unfold; exact hQ m6 (sep_ac hm6)

@[expose] public def sha512CtxFinal208Spec : Spec [i64, i64, i64, i64] [i32] :=
  fun (out, sha, kptr, wptr, ()) m Q _ =>
    ∃ (c : Sha512CtxState) (R : Mem 64 → Prop),
      if 128 ≤ c.num.toNat then
        (bytes (sha + 64) (Int.toBytes 2 c.num.toBitVec.toInt) ⋆ R) m ∧ Q (0#32, ()) m
      else if c.mdLen.toNat ≠ 48 ∧ c.mdLen.toNat ≠ 64 then
        (bytes (sha + 64) (Int.toBytes 2 c.num.toBitVec.toInt) ⋆
          bytes (sha + 66) (Int.toBytes 2 c.mdLen.toBitVec.toInt) ⋆ R) m ∧ Q (0#32, ()) m
      else
        c.num.toNat = c.p.length ∧ c.p.length < 128 ∧
        (region out c.mdLen.toNat ⋆ Sha512Ctx208Mem c sha ⋆ array64 kptr k512Words ⋆
          region wptr 128 ⋆ R) m ∧
        ∀ m', (bytes out c.final ⋆ bytes sha (List.replicate 208 0) ⋆
          array64 kptr k512Words ⋆ region wptr 128 ⋆ R) m' → Q (1#32, ()) m'

public theorem sha512CtxFinal208_wp {Γ : Env}
    (hZero : Γ.Has "sha512_memzero" sha512MemzeroSpec)
    (hCompW : Γ.Has "sha512_compress_w" sha512CompressWSpec)
    (hStoreN : Γ.Has "sha512_ctx_store_be_n" sha512CtxStoreBeNSpec)
    (hCleanse : Γ.Has "OPENSSL_cleanse" opensslCleanseSpec) :
    ∀ xs m Q X, sha512CtxFinal208Spec xs m Q X →
      Func.wp Γ sha512CtxFinal208Fn.body xs m Q X := by
  rintro ⟨out, sha, kptr, wptr, ⟨⟩⟩ m Q X ⟨c, R, hspec⟩
  dsimp only [Func.wp, sha512CtxFinal208Fn]; t_wp_unfold
  have hnumSet : (BitVec.setWidth 64 c.num.toBitVec).toNat = c.num.toNat := by
    rw [BitVec.toNat_setWidth, UInt16.toNat_toBitVec,
      Nat.mod_eq_of_lt (by have := c.num.toBitVec.isLt; simp only [UInt16.toNat_toBitVec] at this
                           omega)]
  have hbadNumEq : (128 : BitVec 64).ule (BitVec.setWidth 64 c.num.toBitVec) =
      decide (128 ≤ c.num.toNat) := by
    simp [BitVec.ule, hnumSet, BitVec.toNat_ofNat]
  by_cases hbadNum : 128 ≤ c.num.toNat
  · rw [ite_eq_left hbadNum] at hspec; rcases hspec with ⟨hm, hQ⟩
    have hldNum := loadVal_scalar (t := i16) rfl rfl (by decide) (by decide) (a := sha + 64)
      c.num.toBitVec (R := R) hm
    refine ⟨c.num.toBitVec, hldNum, ?_⟩
    rw [hbadNumEq, decide_eq_true hbadNum]
    exact ⟨fun _ => hQ, fun hf => Bool.noConfusion hf⟩
  · rw [ite_eq_right hbadNum] at hspec
    have hmdSet : (BitVec.setWidth 64 c.mdLen.toBitVec).toNat = c.mdLen.toNat := by
      rw [BitVec.toNat_setWidth, UInt16.toNat_toBitVec,
        Nat.mod_eq_of_lt (by have := c.mdLen.toBitVec.isLt
                             simp only [UInt16.toNat_toBitVec] at this; omega)]
    by_cases hbadMd : c.mdLen.toNat ≠ 48 ∧ c.mdLen.toNat ≠ 64
    · rw [ite_eq_left hbadMd] at hspec; rcases hspec with ⟨hm, hQ⟩
      have hldNum := loadVal_scalar (t := i16) rfl rfl (by decide) (by decide) (a := sha + 64)
        c.num.toBitVec (R := bytes (sha + 66) (Int.toBytes 2 c.mdLen.toBitVec.toInt) ⋆ R)
        (sep_ac hm)
      have hldMd := loadVal_scalar (t := i16) rfl rfl (by decide) (by decide) (a := sha + 66)
        c.mdLen.toBitVec (R := bytes (sha + 64) (Int.toBytes 2 c.num.toBitVec.toInt) ⋆ R)
        (sep_ac hm)
      refine ⟨c.num.toBitVec, hldNum, ?_⟩
      rw [hbadNumEq, decide_eq_false hbadNum]
      refine ⟨fun ht => Bool.noConfusion ht, fun _ => ⟨c.mdLen.toBitVec, hldMd, ?_⟩⟩
      have hne64 : BitVec.setWidth 64 c.mdLen.toBitVec ≠ (64 : BitVec 64) := fun h => hbadMd.2 (by
        have := congrArg BitVec.toNat h; rwa [hmdSet] at this)
      have hne48 : BitVec.setWidth 64 c.mdLen.toBitVec ≠ (48 : BitVec 64) := fun h => hbadMd.1 (by
        have := congrArg BitVec.toNat h; rwa [hmdSet] at this)
      have hchkNe : (if BitVec.setWidth 64 c.mdLen.toBitVec = (64 : BitVec 64)
          then (48 : Val i64) else BitVec.setWidth 64 c.mdLen.toBitVec) ≠ (48 : BitVec 64) := by
        rw [ite_eq_right hne64]; exact hne48
      exact ⟨fun heq => absurd heq hchkNe, fun _ => hQ⟩
    · rw [ite_eq_right hbadMd] at hspec; rcases hspec with ⟨hnumEq, hpLt, hm, hQ⟩
      have hmd : c.mdLen.toNat = 64 ∨ c.mdLen.toNat = 48 := by
        by_cases h48 : c.mdLen.toNat = 48
        · exact Or.inr h48
        · exact Or.inl (Classical.byContradiction fun h64 => hbadMd ⟨h48, h64⟩)
      dsimp only [Sha512Ctx208Mem] at hm
      have hldNum := loadVal_scalar (t := i16) rfl rfl (by decide) (by decide) (a := sha + 64)
        c.num.toBitVec
        (R := region out c.mdLen.toNat ⋆ array64 sha c.h.toList ⋆
          bytes (sha + 66) (Int.toBytes 2 c.mdLen.toBitVec.toInt) ⋆
          bytes (sha + 68) (Int.toBytes 4 c.bytesHigh.toBitVec.toInt) ⋆
          bytes (sha + 72) (Int.toBytes 8 c.bytesLow.toBitVec.toInt) ⋆
          bytes (sha + 80) c.p ⋆
          region (sha + 80 + BitVec.ofNat 64 c.p.length) (128 - c.p.length) ⋆
          array64 kptr k512Words ⋆ region wptr 128 ⋆ R) (sep_ac hm)
      have hldMd := loadVal_scalar (t := i16) rfl rfl (by decide) (by decide) (a := sha + 66)
        c.mdLen.toBitVec
        (R := region out c.mdLen.toNat ⋆ array64 sha c.h.toList ⋆
          bytes (sha + 64) (Int.toBytes 2 c.num.toBitVec.toInt) ⋆
          bytes (sha + 68) (Int.toBytes 4 c.bytesHigh.toBitVec.toInt) ⋆
          bytes (sha + 72) (Int.toBytes 8 c.bytesLow.toBitVec.toInt) ⋆
          bytes (sha + 80) c.p ⋆
          region (sha + 80 + BitVec.ofNat 64 c.p.length) (128 - c.p.length) ⋆
          array64 kptr k512Words ⋆ region wptr 128 ⋆ R) (sep_ac hm)
      have hldHi := loadVal_scalar (t := i32) rfl rfl (by decide) (by decide) (a := sha + 68)
        c.bytesHigh.toBitVec
        (R := region out c.mdLen.toNat ⋆ array64 sha c.h.toList ⋆
          bytes (sha + 64) (Int.toBytes 2 c.num.toBitVec.toInt) ⋆
          bytes (sha + 66) (Int.toBytes 2 c.mdLen.toBitVec.toInt) ⋆
          bytes (sha + 72) (Int.toBytes 8 c.bytesLow.toBitVec.toInt) ⋆
          bytes (sha + 80) c.p ⋆
          region (sha + 80 + BitVec.ofNat 64 c.p.length) (128 - c.p.length) ⋆
          array64 kptr k512Words ⋆ region wptr 128 ⋆ R) (sep_ac hm)
      have hldLo := loadVal_scalar (t := i64) rfl rfl (by decide) (by decide) (a := sha + 72)
        c.bytesLow.toBitVec
        (R := region out c.mdLen.toNat ⋆ array64 sha c.h.toList ⋆
          bytes (sha + 64) (Int.toBytes 2 c.num.toBitVec.toInt) ⋆
          bytes (sha + 66) (Int.toBytes 2 c.mdLen.toBitVec.toInt) ⋆
          bytes (sha + 68) (Int.toBytes 4 c.bytesHigh.toBitVec.toInt) ⋆
          bytes (sha + 80) c.p ⋆
          region (sha + 80 + BitVec.ofNat 64 c.p.length) (128 - c.p.length) ⋆
          array64 kptr k512Words ⋆ region wptr 128 ⋆ R) (sep_ac hm)
      have hchkEq : (if BitVec.setWidth 64 c.mdLen.toBitVec = (64 : BitVec 64)
          then (48 : Val i64) else BitVec.setWidth 64 c.mdLen.toBitVec) = (48 : BitVec 64) := by
        rcases hmd with h64 | h48
        · have heq64 : BitVec.setWidth 64 c.mdLen.toBitVec = (64 : BitVec 64) :=
            BitVec.eq_of_toNat_eq (by rw [hmdSet, h64]; rfl)
          rw [ite_eq_left heq64]
        · have heq48 : BitVec.setWidth 64 c.mdLen.toBitVec = (48 : BitVec 64) :=
            BitVec.eq_of_toNat_eq (by rw [hmdSet, h48]; rfl)
          rw [heq48]; decide
      refine ⟨c.num.toBitVec, hldNum, ?_⟩
      rw [hbadNumEq, decide_eq_false hbadNum]
      refine ⟨fun ht => Bool.noConfusion ht, fun _ => ⟨c.mdLen.toBitVec, hldMd, ?_⟩⟩
      refine ⟨fun _ => ⟨c.bytesHigh.toBitVec, hldHi, c.bytesLow.toBitVec, hldLo, ?_⟩,
        fun hne => absurd hchkEq hne⟩
      have hnEq : BitVec.setWidth 64 c.num.toBitVec = BitVec.ofNat 64 c.p.length := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt16.toNat_toBitVec, hnumEq]
      have hnwNat : ((BitVec.setWidth 64 c.mdLen.toBitVec) >>> (3 : Nat)).toNat =
          c.mdLen.toNat / 8 := by
        rw [BitVec.toNat_ushiftRight, BitVec.toNat_setWidth, UInt16.toNat_toBitVec,
          Nat.mod_eq_of_lt (by rcases hmd with h | h <;> omega), Nat.shiftRight_eq_div_pow]
      have hnhEq : ((BitVec.setWidth 64 c.bytesHigh.toBitVec <<< (3 : Nat)) |||
          (c.bytesLow.toBitVec >>> (61 : Nat))) = c.nh := by
        dsimp only [Sha512CtxState.nh]
        have hhi64 : BitVec.setWidth 64 c.bytesHigh.toBitVec =
            BitVec.ofNat 64 c.bytesHigh.toNat := by
          apply BitVec.eq_of_toNat_eq
          rw [BitVec.toNat_setWidth, BitVec.toNat_ofNat, UInt32.toNat_toBitVec]
        rw [hhi64]
      have hnlEq : (c.bytesLow.toBitVec <<< (3 : Nat)) = c.nl := rfl
      obtain ⟨hnhSpec, hnlSpec⟩ := c.nh_nl_eq
      rw [hnEq]
      let r := c.p.length
      have hreg1 : region (sha + 80 + BitVec.ofNat 64 r) (128 - r) =
          (region (sha + 80 + BitVec.ofNat 64 r) 1 ⋆
            region (sha + 80 + BitVec.ofNat 64 r + 1) (127 - r)) := by
        have hs := region_split (a := sha + 80 + BitVec.ofNat 64 r) (n1 := 1) (n2 := 127 - r)
          (by omega)
        rwa [show 1 + (127 - r) = 128 - r by omega] at hs
      rw [hreg1] at hm
      obtain ⟨hok80, hm1⟩ := store_region1_u8_ctx (a := sha + 80 + BitVec.ofNat 64 r) 0x80
        (R := region (sha + 80 + BitVec.ofNat 64 r + 1) (127 - r) ⋆ region out c.mdLen.toNat ⋆
          array64 sha c.h.toList ⋆ bytes (sha + 64) (Int.toBytes 2 c.num.toBitVec.toInt) ⋆
          bytes (sha + 66) (Int.toBytes 2 c.mdLen.toBitVec.toInt) ⋆
          bytes (sha + 68) (Int.toBytes 4 c.bytesHigh.toBitVec.toInt) ⋆
          bytes (sha + 72) (Int.toBytes 8 c.bytesLow.toBitVec.toInt) ⋆ bytes (sha + 80) c.p ⋆
          array64 kptr k512Words ⋆ region wptr 128 ⋆ R) (sep_ac hm)
      refine ⟨hok80, ?_⟩
      rw [show (BitVec.ofNat 64 r).ult 112 = decide (r < 112) by
        simp [BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : r < 2 ^ 64)]]
      have hpad80 : ∀ k, r + 1 + k ≤ 128 →
          bytes (sha + 80) (c.p ++ [0x80] ++ List.replicate k 0) =
          (bytes (sha + 80) c.p ⋆ bytes (sha + 80 + BitVec.ofNat 64 r) [0x80] ⋆
            bytes (sha + 80 + BitVec.ofNat 64 r + 1) (List.replicate k 0)) := fun k hk => by
        have hlen1 : (c.p ++ [0x80]).length = r + 1 := by simp [r]
        have haddr1 : sha + 80 + BitVec.ofNat 64 (r + 1) = sha + 80 + BitVec.ofNat 64 r + 1 := by
          rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.add_assoc (sha + 80),
            bv64_add_nat_ctx r 1 (by omega)]
        rw [bytes_append_sep (sha + 80) (c.p ++ [0x80]) (List.replicate k 0) (by simp; omega),
          hlen1, haddr1, bytes_append_sep (sha + 80) c.p [0x80] (by simp; omega)]
      by_cases hr112 : r < 112
      · rw [decide_eq_true hr112]; refine ⟨fun _ => ?_, fun hf => Bool.noConfusion hf⟩
        rw [show (111 : BitVec 64) = BitVec.ofNat 64 111 from rfl, bv64_sub_nat_ctx 111 r (by omega)
          (by decide)]
        have hz1Bv : (BitVec.ofNat 64 (111 - r)).toNat = 111 - r := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        have hreg111 : region (sha + 80 + BitVec.ofNat 64 r + 1) (127 - r) =
            (region (sha + 80 + BitVec.ofNat 64 r + 1) (111 - r) ⋆ region (sha + 80 + 112) 16) := by
          have hs := region_split (a := sha + 80 + BitVec.ofNat 64 r + 1) (n1 := 111 - r) (n2 := 16)
            (by omega)
          have hp112 : sha + 80 + BitVec.ofNat 64 r + 1 + BitVec.ofNat 64 (111 - r) =
              sha + 80 + 112 := by
            rw [show (1 : BitVec 64) = BitVec.ofNat 64 1 from rfl, BitVec.add_assoc (sha + 80),
              bv64_add_nat_ctx r 1 (by omega), BitVec.add_assoc (sha + 80),
              bv64_add_nat_ctx (r + 1) (111 - r) (by omega),
              show r + 1 + (111 - r) = 112 by omega]; rfl
          rw [show (111 - r) + 16 = 127 - r by omega, hp112] at hs; exact hs
        rw [hreg111] at hm1
        refine stepMemzero512_wp hZero hz1Bv
          (R := region (sha + 80 + 112) 16 ⋆ bytes (sha + 80 + BitVec.ofNat 64 r) [0x80] ⋆
            region out c.mdLen.toNat ⋆ array64 sha c.h.toList ⋆
            bytes (sha + 64) (Int.toBytes 2 c.num.toBitVec.toInt) ⋆
            bytes (sha + 66) (Int.toBytes 2 c.mdLen.toBitVec.toInt) ⋆
            bytes (sha + 68) (Int.toBytes 4 c.bytesHigh.toBitVec.toInt) ⋆
            bytes (sha + 72) (Int.toBytes 8 c.bytesLow.toBitVec.toInt) ⋆ bytes (sha + 80) c.p ⋆
            array64 kptr k512Words ⋆ region wptr 128 ⋆ R) (sep_ac hm1) fun m2 hm2 => ?_
        t_wp_unfold
        have hshl3 : ∀ x : BitVec 64, BitVec.ofNat 64 (8 * x.toNat) = x <<< (3 : Nat) := fun x => by
          apply BitVec.eq_of_toNat_eq; simp
        rw [hshl3, hshl3, hnhEq, hnlEq]
        obtain ⟨sfx, hsfxLen, hm2s⟩ := sep_region_to_bytes (a := sha + 80 + 112) (n := 16)
          (R := bytes (sha + 80 + BitVec.ofNat 64 r + 1) (List.replicate (111 - r) 0) ⋆
            bytes (sha + 80 + BitVec.ofNat 64 r) [0x80] ⋆ region out c.mdLen.toNat ⋆
            array64 sha c.h.toList ⋆ bytes (sha + 64) (Int.toBytes 2 c.num.toBitVec.toInt) ⋆
            bytes (sha + 66) (Int.toBytes 2 c.mdLen.toBitVec.toInt) ⋆
            bytes (sha + 68) (Int.toBytes 4 c.bytesHigh.toBitVec.toInt) ⋆
            bytes (sha + 72) (Int.toBytes 8 c.bytesLow.toBitVec.toInt) ⋆ bytes (sha + 80) c.p ⋆
            array64 kptr k512Words ⋆ region wptr 128 ⋆ R) (sep_c512_f6 hm2)
        let pfx := c.p ++ [0x80] ++ List.replicate (111 - r) 0
        have hpfxLen : pfx.length = 112 := by simp [pfx, r]; omega
        have hEqBlk : bytes (sha + 80) (pfx ++ sfx) =
            (bytes (sha + 80) pfx ⋆ bytes (sha + 80 + 112) sfx) := by
          rw [bytes_append_sep (sha + 80) pfx sfx (by omega), hpfxLen]; rfl
        have hfinEq : sha512Compress c.h (Block512.ofBytesBE (pfx ++ u64ToBytesBE c.nh ++
            u64ToBytesBE c.nl)) = sha512FinalizeTail c.h c.p c.totalBytes := by
          dsimp only [sha512FinalizeTail]; rw [ite_eq_left hr112, ← hnhSpec, ← hnlSpec]
          rw [finalizeTail_bytes_short c.p hr112 c.nh c.nl]
        exact ctxFinal208_finish_wp hCompW hStoreN hCleanse hpfxLen hsfxLen hnwNat hmd hfinEq
          (by rw [hEqBlk, hpad80 (111 - r) (by omega)]; exact sep_ac hm2s) hQ
      · rw [decide_eq_false hr112]; refine ⟨fun ht => Bool.noConfusion ht, fun _ => ?_⟩
        rw [show (127 : BitVec 64) = BitVec.ofNat 64 127 from rfl, bv64_sub_nat_ctx 127 r (by omega)
          (by decide)]
        have hz2Bv : (BitVec.ofNat 64 (127 - r)).toNat = 127 - r := by
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
        refine stepMemzero512_wp hZero hz2Bv
          (R := bytes (sha + 80 + BitVec.ofNat 64 r) [0x80] ⋆ region out c.mdLen.toNat ⋆
            array64 sha c.h.toList ⋆ bytes (sha + 64) (Int.toBytes 2 c.num.toBitVec.toInt) ⋆
            bytes (sha + 66) (Int.toBytes 2 c.mdLen.toBitVec.toInt) ⋆
            bytes (sha + 68) (Int.toBytes 4 c.bytesHigh.toBitVec.toInt) ⋆
            bytes (sha + 72) (Int.toBytes 8 c.bytesLow.toBitVec.toInt) ⋆ bytes (sha + 80) c.p ⋆
            array64 kptr k512Words ⋆ region wptr 128 ⋆ R) (sep_ac hm1) fun m2 hm2 => ?_
        let blk1 := c.p ++ [0x80] ++ List.replicate (127 - r) 0
        have hblk1Len : blk1.length = 128 := by simp [blk1, r]; omega
        have hm2b : (array64 sha c.h.toList ⋆ bytes (sha + 80) blk1 ⋆ array64 kptr k512Words ⋆
            region wptr 128 ⋆ (bytes (sha + 64) (Int.toBytes 2 c.num.toBitVec.toInt) ⋆
            bytes (sha + 66) (Int.toBytes 2 c.mdLen.toBitVec.toInt) ⋆
            bytes (sha + 68) (Int.toBytes 4 c.bytesHigh.toBitVec.toInt) ⋆
            bytes (sha + 72) (Int.toBytes 8 c.bytesLow.toBitVec.toInt) ⋆
            region out c.mdLen.toNat ⋆ R)) m2 := by
          dsimp only [blk1]; rw [hpad80 (127 - r) (by omega)]; exact sep_c512_f3 hm2
        refine wp_call_has hCompW (fun () m3 => (array64 sha (sha512Compress c.h (Block512.ofBytesBE
            blk1)).toList ⋆ bytes (sha + 80) blk1 ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆
            (bytes (sha + 64) (Int.toBytes 2 c.num.toBitVec.toInt) ⋆
             bytes (sha + 66) (Int.toBytes 2 c.mdLen.toBitVec.toInt) ⋆
             bytes (sha + 68) (Int.toBytes 4 c.bytesHigh.toBitVec.toInt) ⋆
             bytes (sha + 72) (Int.toBytes 8 c.bytesLow.toBitVec.toInt) ⋆
             region out c.mdLen.toNat ⋆ R)) m3)
          ⟨c.h, blk1, bytes (sha + 64) (Int.toBytes 2 c.num.toBitVec.toInt) ⋆
             bytes (sha + 66) (Int.toBytes 2 c.mdLen.toBitVec.toInt) ⋆
             bytes (sha + 68) (Int.toBytes 4 c.bytesHigh.toBitVec.toInt) ⋆
             bytes (sha + 72) (Int.toBytes 8 c.bytesLow.toBitVec.toInt) ⋆
             region out c.mdLen.toNat ⋆ R, hblk1Len, hm2b, fun wws hw m3 hm3 => by
            dsimp only [Arg.val] at hm3
            have hr := sep_array64_to_region (a := wptr) (n := 16) hw (by decide)
              (R := array64 sha (sha512Compress c.h (Block512.ofBytesBE blk1)).toList ⋆
                bytes (sha + 80) blk1 ⋆ array64 kptr k512Words ⋆
                bytes (sha + 64) (Int.toBytes 2 c.num.toBitVec.toInt) ⋆
                bytes (sha + 66) (Int.toBytes 2 c.mdLen.toBitVec.toInt) ⋆
                bytes (sha + 68) (Int.toBytes 4 c.bytesHigh.toBitVec.toInt) ⋆
                bytes (sha + 72) (Int.toBytes 8 c.bytesLow.toBitVec.toInt) ⋆
                region out c.mdLen.toNat ⋆ R) (sep_c512_f1 hm3)
            rw [show 8 * 16 = 128 from rfl] at hr
            dsimp only; exact sep_c512_f2 hr⟩ fun () m3 hm3 => ?_
        have hblk1Eq : Block512.ofBytesBE blk1 = packPaddedBlock c.p 0x80 :=
          finalizeTail_bytes_long c.p hpLt
        rw [hblk1Eq] at hm3
        let stMid := sha512Compress c.h (packPaddedBlock c.p 0x80)
        let Rmid := array64 sha stMid.toList ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆
          bytes (sha + 64) (Int.toBytes 2 c.num.toBitVec.toInt) ⋆
          bytes (sha + 66) (Int.toBytes 2 c.mdLen.toBitVec.toInt) ⋆
          bytes (sha + 68) (Int.toBytes 4 c.bytesHigh.toBitVec.toInt) ⋆
          bytes (sha + 72) (Int.toBytes 8 c.bytesLow.toBitVec.toInt) ⋆ region out c.mdLen.toNat ⋆ R
        have hr128 := sep_bytes_to_region (a := sha + 80) (n := 128) hblk1Len (R := Rmid)
          (sep_c512_f4 hm3)
        have hsp112 := sep_region_split (a := sha + 80) (n1 := 112) (n2 := 16) (by decide) hr128
        refine stepMemzero512_wp hZero (n := 112) (R := region (sha + 80 + 112#64) 16 ⋆ Rmid) rfl
          (sep_c512_f5 hsp112) fun m4 hm4 => ?_
        t_wp_unfold
        have hshl3 : ∀ x : BitVec 64, BitVec.ofNat 64 (8 * x.toNat) = x <<< (3 : Nat) := fun x => by
          apply BitVec.eq_of_toNat_eq; simp
        rw [hshl3, hshl3, hnhEq, hnlEq]
        obtain ⟨sfx2, hsfx2Len, hm4s⟩ :=
          sep_region_to_bytes (a := sha + 80 + 112) (n := 16)
            (R := bytes (sha + 80) (List.replicate 112 0) ⋆ Rmid) (sep_ac hm4)
        have hEqBlk2 : bytes (sha + 80) (List.replicate 112 0 ++ sfx2) =
            (bytes (sha + 80) (List.replicate 112 0) ⋆ bytes (sha + 80 + 112) sfx2) := by
          rw [bytes_append_sep (sha + 80) (List.replicate 112 0) sfx2 (by simp [hsfx2Len]),
            List.length_replicate]; rfl
        have hfinEq2 : sha512Compress stMid (Block512.ofBytesBE (List.replicate 112 0 ++
            u64ToBytesBE c.nh ++ u64ToBytesBE c.nl)) = sha512FinalizeTail c.h c.p c.totalBytes := by
          dsimp only [sha512FinalizeTail, stMid]; rw [ite_eq_right hr112, ← hnhSpec, ← hnlSpec]
          rw [lenOnlyBlock_ofBytesBE c.nh c.nl]
        exact ctxFinal208_finish_wp hCompW hStoreN hCleanse List.length_replicate hsfx2Len hnwNat
          hmd hfinEq2 (by rw [hEqBlk2]; dsimp only [Rmid] at hm4s; exact sep_ac hm4s) hQ

@[expose] public def sha384CtxFinal208Spec : Spec [i64, i64, i64, i64] [i32] :=
  fun (out, sha, kptr, wptr, ()) m Q _ =>
    ∃ (c : Sha512CtxState) (R : Mem 64 → Prop),
      if 128 ≤ c.num.toNat then
        (bytes (sha + 64) (Int.toBytes 2 c.num.toBitVec.toInt) ⋆ R) m ∧ Q (0#32, ()) m
      else if c.mdLen.toNat ≠ 48 then
        (bytes (sha + 64) (Int.toBytes 2 c.num.toBitVec.toInt) ⋆
          bytes (sha + 66) (Int.toBytes 2 c.mdLen.toBitVec.toInt) ⋆ R) m ∧ Q (0#32, ()) m
      else
        c.num.toNat = c.p.length ∧ c.p.length < 128 ∧
        (region out 48 ⋆ Sha512Ctx208Mem c sha ⋆ array64 kptr k512Words ⋆ region wptr 128 ⋆ R) m ∧
        ∀ m', (bytes out c.final ⋆ bytes sha (List.replicate 208 0) ⋆
          array64 kptr k512Words ⋆ region wptr 128 ⋆ R) m' → Q (1#32, ()) m'

public theorem sha384CtxFinal208_wp {Γ : Env}
    (hFin : Γ.Has "SHA512_Final" sha512CtxFinal208Spec) :
    ∀ xs m Q X, sha384CtxFinal208Spec xs m Q X →
      Func.wp Γ sha384CtxFinal208Fn.body xs m Q X := by
  rintro ⟨out, sha, kptr, wptr, ⟨⟩⟩ m Q X ⟨c, R, hspec⟩
  dsimp only [Func.wp, sha384CtxFinal208Fn]; t_wp_unfold
  have hnumSet : (BitVec.setWidth 64 c.num.toBitVec).toNat = c.num.toNat := by
    rw [BitVec.toNat_setWidth, UInt16.toNat_toBitVec,
      Nat.mod_eq_of_lt (by have := c.num.toBitVec.isLt; simp only [UInt16.toNat_toBitVec] at this
                           omega)]
  have hbadNumEq : (128 : BitVec 64).ule (BitVec.setWidth 64 c.num.toBitVec) =
      decide (128 ≤ c.num.toNat) := by
    simp [BitVec.ule, hnumSet, BitVec.toNat_ofNat]
  by_cases hbadNum : 128 ≤ c.num.toNat
  · rw [ite_eq_left hbadNum] at hspec; rcases hspec with ⟨hm, hQ⟩
    have hldNum := loadVal_scalar (t := i16) rfl rfl (by decide) (by decide) (a := sha + 64)
      c.num.toBitVec (R := R) hm
    refine ⟨c.num.toBitVec, hldNum, ?_⟩
    rw [hbadNumEq, decide_eq_true hbadNum]
    exact ⟨fun _ => hQ, fun hf => Bool.noConfusion hf⟩
  · rw [ite_eq_right hbadNum] at hspec
    by_cases hbadMd : c.mdLen.toNat ≠ 48
    · rw [ite_eq_left hbadMd] at hspec; rcases hspec with ⟨hm, hQ⟩
      have hldNum := loadVal_scalar (t := i16) rfl rfl (by decide) (by decide) (a := sha + 64)
        c.num.toBitVec (R := bytes (sha + 66) (Int.toBytes 2 c.mdLen.toBitVec.toInt) ⋆ R)
        (sep_ac hm)
      have hldMd := loadVal_scalar (t := i16) rfl rfl (by decide) (by decide) (a := sha + 66)
        c.mdLen.toBitVec (R := bytes (sha + 64) (Int.toBytes 2 c.num.toBitVec.toInt) ⋆ R)
        (sep_ac hm)
      refine ⟨c.num.toBitVec, hldNum, ?_⟩
      rw [hbadNumEq, decide_eq_false hbadNum]
      refine ⟨fun ht => Bool.noConfusion ht, fun _ => ⟨c.mdLen.toBitVec, hldMd, ?_⟩⟩
      have hne48 : BitVec.setWidth 64 c.mdLen.toBitVec ≠ 48#64 := fun h => hbadMd (by
        have := congrArg BitVec.toNat h
        rw [BitVec.toNat_setWidth, UInt16.toNat_toBitVec,
          Nat.mod_eq_of_lt (by have := c.mdLen.toBitVec.isLt
                               simp only [UInt16.toNat_toBitVec] at this; omega)] at this
        exact this)
      exact ⟨fun heq => absurd heq hne48, fun _ => hQ⟩
    · rw [ite_eq_right hbadMd] at hspec; rcases hspec with ⟨hnumEq, hpLt, hm, hQ⟩
      have hmd48 : c.mdLen.toNat = 48 := Classical.not_not.mp hbadMd
      have hldNum := loadVal_scalar (t := i16) rfl rfl (by decide) (by decide) (a := sha + 64)
        c.num.toBitVec
        (R := region out 48 ⋆ array64 sha c.h.toList ⋆
          bytes (sha + 66) (Int.toBytes 2 c.mdLen.toBitVec.toInt) ⋆
          bytes (sha + 68) (Int.toBytes 4 c.bytesHigh.toBitVec.toInt) ⋆
          bytes (sha + 72) (Int.toBytes 8 c.bytesLow.toBitVec.toInt) ⋆
          bytes (sha + 80) c.p ⋆
          region (sha + 80 + BitVec.ofNat 64 c.p.length) (128 - c.p.length) ⋆
          array64 kptr k512Words ⋆ region wptr 128 ⋆ R)
        (by dsimp only [Sha512Ctx208Mem] at hm; exact sep_ac hm)
      have hldMd := loadVal_scalar (t := i16) rfl rfl (by decide) (by decide) (a := sha + 66)
        c.mdLen.toBitVec
        (R := region out 48 ⋆ array64 sha c.h.toList ⋆
          bytes (sha + 64) (Int.toBytes 2 c.num.toBitVec.toInt) ⋆
          bytes (sha + 68) (Int.toBytes 4 c.bytesHigh.toBitVec.toInt) ⋆
          bytes (sha + 72) (Int.toBytes 8 c.bytesLow.toBitVec.toInt) ⋆
          bytes (sha + 80) c.p ⋆
          region (sha + 80 + BitVec.ofNat 64 c.p.length) (128 - c.p.length) ⋆
          array64 kptr k512Words ⋆ region wptr 128 ⋆ R)
        (by dsimp only [Sha512Ctx208Mem] at hm; exact sep_ac hm)
      have h48 : BitVec.setWidth 64 c.mdLen.toBitVec = 48#64 := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_setWidth, UInt16.toNat_toBitVec, hmd48]; rfl
      refine ⟨c.num.toBitVec, hldNum, ?_⟩
      rw [hbadNumEq, decide_eq_false hbadNum]
      refine ⟨fun ht => Bool.noConfusion ht, fun _ =>
        ⟨c.mdLen.toBitVec, hldMd, fun _ => ?_, fun hne => absurd h48 hne⟩⟩
      refine wp_call_has hFin Q ?_ (fun ⟨r, ⟨⟩⟩ m' hr => by t_wp_unfold; exact hr)
      refine ⟨c, R, ?_⟩
      rw [ite_eq_right hbadNum, ite_eq_right (fun h => h.1 hmd48)]
      exact ⟨hnumEq, hpLt, by rwa [hmd48], hQ⟩

@[expose] public def hkdfExtractSha512CtxSpec : Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (outKey, outLen, secret, seclen, salt, slen, ()) m Q _ =>
    if slen.toNat < maxMsgBytes ∧ seclen.toNat < maxMsgBytes then
      ∃ secBs saltBs R, secBs.length = seclen.toNat ∧ saltBs.length = slen.toNat ∧
        (region outKey 1216 ⋆ (if outLen = 0#64 then emp else region outLen 8) ⋆
          bytes secret secBs ⋆ bytes salt saltBs ⋆ R) m ∧
        ∀ m', (bytes outKey (hkdfExtractSha512Bssl secBs saltBs) ⋆
          region (outKey + 64) hmacWorkBytes ⋆
          (if outLen = 0#64 then emp else bytes outLen (Int.toBytes 8 (64#64).toInt)) ⋆
          bytes secret secBs ⋆ bytes salt saltBs ⋆ R) m' → Q (1#32, ()) m'
    else Q (0#32, ()) m

public theorem hkdfExtractSha512Ctx_wp {Γ : Env}
    (hHmac : Γ.Has "hmac_sha512" hmacSha512Spec) :
    ∀ xs m Q X, hkdfExtractSha512CtxSpec xs m Q X →
      Func.wp Γ hkdfExtractSha512CtxFn.body xs m Q X := by
  rintro ⟨outKey, outLen, secret, seclen, salt, slen, ⟨⟩⟩ m Q X hspec
  dsimp only [Func.wp, hkdfExtractSha512CtxFn]; t_wp_unfold
  dsimp only [hkdfExtractSha512CtxSpec] at hspec
  by_cases hok : slen.toNat < maxMsgBytes ∧ seclen.toNat < maxMsgBytes
  · rw [ite_eq_left hok] at hspec; rcases hspec with ⟨secBs, saltBs, R, hsec, hsalt, hm, hQ⟩
    let Rlen := (if outLen = 0#64 then emp else region outLen 8) ⋆ R
    have hsp := region_split (a := outKey) (n1 := 64) (n2 := hmacWorkBytes) (by decide)
    rw [show (64 + hmacWorkBytes : Nat) = 1216 from rfl] at hsp; rw [hsp] at hm
    refine wp_call_has hHmac (fun r m1 => r = (1#64, ()) ∧ (bytes outKey
        (hmacSha512 saltBs secBs) ⋆ bytes salt saltBs ⋆ bytes secret secBs ⋆
        region (outKey + 64) hmacWorkBytes ⋆ Rlen) m1)
      (by dsimp [hmacSha512Spec, vals, Arg.val]; rw [ite_eq_left hok]
          exact ⟨saltBs, secBs, Rlen, hsalt, hsec, by dsimp only [Rlen]; exact sep_ac hm,
            fun _ h => ⟨rfl, h⟩⟩) ?_
    rintro _ m1 ⟨rfl, hm1⟩; dsimp only [Rlen] at hm1; t_wp_unfold
    refine ⟨fun h10 => absurd h10 (by decide), fun _ => ?_⟩
    by_cases hnull : outLen = 0#64
    · subst hnull; simp only [↓reduceIte] at hm1 hQ ⊢
      exact ⟨fun hne => absurd rfl hne, fun _ => hQ m1 (sep_ac hm1)⟩
    · simp only [hnull, ↓reduceIte] at hm1 hQ ⊢
      refine ⟨fun _ => ?_, fun heq => absurd heq hnull⟩
      obtain ⟨hokSt, hm2⟩ := store_region_scalar (t := i64) rfl rfl (by decide) 64#64
        (R := bytes outKey (hmacSha512 saltBs secBs) ⋆ bytes salt saltBs ⋆ bytes secret secBs ⋆
          region (outKey + 64) hmacWorkBytes ⋆ R) (by decide) (sep_ac hm1)
      exact ⟨hokSt, hQ _ (sep_ac hm2)⟩
  · rw [ite_eq_right hok] at hspec
    refine wp_call_has hHmac (fun r m1 => r = (0#64, ()) ∧ m1 = m)
      (by dsimp [hmacSha512Spec, vals, Arg.val]; rw [ite_eq_right hok]; exact ⟨rfl, rfl⟩) ?_
    rintro _ m1 ⟨rfl, rfl⟩; t_wp_unfold
    exact ⟨fun _ => hspec, fun hne => absurd rfl hne⟩

/-! ## 3. Closed `sha512CtxMod_ok` & DOIT Safety -/

@[expose] public def sha512CtxEnv : Env :=
  fun f as bs => match f, as, bs with
    | "OPENSSL_cleanse", [Ty.bits 64, Ty.bits 64], [] => opensslCleanseSpec
    | "SHA512_Init", [Ty.bits 64], [Ty.bits 32] => sha512CtxInitSpec
    | "SHA384_Init", [Ty.bits 64], [Ty.bits 32] => sha384CtxInitSpec
    | "SHA512_Update", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 32] =>
        sha512CtxUpdate208Spec
    | "sha512_ctx_store_be_n", [Ty.bits 64, Ty.bits 64, Ty.bits 64], [] => sha512CtxStoreBeNSpec
    | "SHA512_Final", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 32] =>
        sha512CtxFinal208Spec
    | "SHA384_Final", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 32] =>
        sha384CtxFinal208Spec
    | "HKDF_extract_sha512",
        [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [Ty.bits 32] =>
        hkdfExtractSha512CtxSpec
    | "sha512_init_k", [Ty.bits 64], [] => sha512InitKSpec
    | "sha512_init_iv", [Ty.bits 64], [] => sha512InitIvSpec
    | "sha512_store_be", [Ty.bits 64, Ty.bits 64], [] => sha512StoreBeSpec
    | "sha512_memzero", [Ty.bits 64, Ty.bits 64], [] => sha512MemzeroSpec
    | "sha512_copy_bytes", [Ty.bits 64, Ty.bits 64, Ty.bits 64], [] => sha512CopyBytesSpec
    | "sha512_compress_w", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [] =>
        sha512CompressWSpec
    | "sha512_compress_blocks",
        [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [] =>
        sha512CompressBlocksSpec
    | "sha512_finalize_tail",
        [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64], [] =>
        sha512FinalizeTailSpec
    | "sha512_hash_k", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64],
        [Ty.bits 64] => sha512HashKSpec
    | "hmac_sha512", [Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64, Ty.bits 64],
        [Ty.bits 64] => hmacSha512Spec
    | _, _, _ => fun _ _ _ _ => False

public theorem sha512CtxMod_allWf : ∀ fn ∈ sha512CtxMod.fns, fn.Wf := by
  intro fn h
  simp only [sha512CtxMod, sha512CtxFns, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl
  all_goals t_wf_reify

public theorem sha512CtxMod_acyclic : sha512CtxMod.checkAcyclic = true := by t_kernel_rfl

public theorem sha512CtxMod_doitSafe : sha512CtxMod.fns.all fnIsDoitSafe = true := by t_kernel_rfl

/-- Closed 18-function `ModuleOk` certificate for 208B `SHA512_CTX` + `HKDF_extract_sha512`. -/
public theorem sha512CtxMod_ok : ModuleOk sha512CtxEnv sha512CtxMod :=
  Module.moduleOk_of_checkAcyclic sha512CtxMod_acyclic sha512CtxMod_allWf fun fn h xs m Q X hc => by
    simp only [sha512CtxMod, sha512CtxFns, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl
    · exact sha512InitK_wp sha512CtxEnv xs m Q X hc
    · exact sha512InitIv_wp sha512CtxEnv xs m Q X hc
    · exact sha512StoreBe_wp sha512CtxEnv xs m Q X hc
    · exact sha512Memzero_wp sha512CtxEnv xs m Q X hc
    · exact sha512CopyBytes_wp sha512CtxEnv xs m Q X hc
    · exact sha512CompressW_wp sha512CtxEnv xs m Q X hc
    · exact sha512CompressBlocks_wp (Γ := sha512CtxEnv) (fun _ _ _ _ h => h) xs m Q X hc
    · exact sha512FinalizeTail_wp (Γ := sha512CtxEnv) (fun _ _ _ _ h => h) xs m Q X hc
    · exact sha512HashK_wp (Γ := sha512CtxEnv) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hc
    · exact hmacSha512_wp (Γ := sha512CtxEnv) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hc
    · exact opensslCleanse_wp (Γ := sha512CtxEnv) (fun _ _ _ _ h => h) xs m Q X hc
    · exact sha512CtxInit_wp (Γ := sha512CtxEnv) (fun _ _ _ _ h => h) xs m Q X hc
    · exact sha384CtxInit_wp sha512CtxEnv xs m Q X hc
    · exact sha512CtxUpdate208_wp (Γ := sha512CtxEnv) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) xs m Q X hc
    · exact sha512CtxStoreBeN_wp sha512CtxEnv xs m Q X hc
    · exact sha512CtxFinal208_wp (Γ := sha512CtxEnv) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
        (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) xs m Q X hc
    · exact sha384CtxFinal208_wp (Γ := sha512CtxEnv) (fun _ _ _ _ h => h) xs m Q X hc
    · exact hkdfExtractSha512Ctx_wp (Γ := sha512CtxEnv) (fun _ _ _ _ h => h) xs m Q X hc

end LeanQbe.T.Examples.Crypto.Sha512.Ctx
