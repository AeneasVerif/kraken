/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.IL
public import LeanQbe.T.Flat
public import LeanQbe.T.Module
public import LeanQbe.T.Rodata
public import LeanQbe.T.WP
public import LeanQbe.T.WPLemmas
public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.Logic.SpecTable
public import LeanQbe.T.Examples.BoringSsl.Spec
public import LeanQbe.T.Examples.BoringSsl.Types
public import LeanQbe.T.Examples.BoringSsl.KeySchedule
public import LeanQbe.T.Examples.BoringSsl.FullMod
public import LeanQbe.T.Examples.BoringSsl.Proofs.Base
public import LeanQbe.T.Examples.BoringSsl.Proofs.LibCrypto
public import LeanQbe.T.Examples.BoringSsl.Proofs.KeySchedule
import LeanQbe.T.Logic.Rules
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.BytesUnaligned
import LeanQbe.T.Logic.C0StepRules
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
meta import LeanQbe.T.Logic.FrameCalc.Registry
meta import LeanQbe.T.Native.Std3Guard

/-!
# FrameCalc V2.9 Verification of BoringSSL TLS 1.3 Key Schedule Operations (`Proofs.KeyScheduleOps`)

Architecture-free (`0` ISA imports, `<= std3`, `framecalc.check true`, zero legacy sep-AC tactics)
`Func.wpRoInd` refinement proofs for `BoringSsl.KeySchedule` (`bssl_hs_enc` operations), explicitly
refining `BoringSsl.Spec` and `Crypto.Tls13`:
1. Secret derivations (`bssl_tls13_derive_handshake_secrets`,
   `bssl_tls13_derive_application_secrets`, `bssl_tls13_derive_resumption_secret`), proving stack
   `thash[48]` is zeroed on all exit paths.
2. Inbound-capped traffic key rotation (`bssl_tls13_rotate_traffic_key`), enforcing
   `key_update_count < 32` and incrementing ONLY for `is_read ≠ 0`, dispatching `.callInd` through
   `SSL_PROTOCOL_METHOD.set_{read,write}_state`, and wiping stack `next_sec[48]`.
3. Finished MAC (`bssl_tls13_finished_mac`), refining `Spec.ksFinishedMac` /
   `Tls13.tls13FinishedVerifyData` and wiping stack `fkey[48]`, `thash[48]`, and `ws[1200]`.
4. Critical fail-closed zeroization (`bssl_tls13_fail_closed`), proving absorbing dead state,
   AEAD cleanup, conditional `transcript.buffer` wipe, and zeroization of all 19 secret/key/hash
   buffers in `SSL_HANDSHAKE`.
5. Concrete non-vacuous witnesses (`*_nonvacuous`) and `#assert_std3` on every exported theorem.
-/

set_option autoImplicit false
set_option framecalc.check true
set_option framecalc.foldPk true
set_option framecalc.compactSteps true

namespace LeanQbe.T.Examples.BoringSsl.Proofs.KeyScheduleOps

open Std Std.ExtHashMap
open LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.RegionBytes
open LeanQbe.T.Examples.Crypto LeanQbe.T.Examples.Crypto.Tls13
open LeanQbe.T.Examples.BoringSsl.Spec LeanQbe.T.Examples.BoringSsl.Types
open LeanQbe.T.Examples.BoringSsl.LibCrypto LeanQbe.T.Examples.BoringSsl.KeySchedule
open LeanQbe.T.Examples.BoringSsl.FullMod
open LeanQbe.T.Examples.BoringSsl.Proofs.Base LeanQbe.T.Examples.BoringSsl.Proofs.LibCrypto
open LeanQbe.T.Examples.BoringSsl.Proofs.KeySchedule
open scoped LeanQbe.T.FC

public section

/-! ## 0. Pure Spec Bridges, Heap/Stack Helpers, & Zeroization Model -/

/-- Project `SSL_HANDSHAKE` secret buffers (first `c.hash.digestLen` bytes) to `Spec.Tls13KsState`.
-/
@[expose] public def hsToKsState (c : Tls13Cipher) (hs : SSL_HANDSHAKE) : Tls13KsState :=
  let n := c.hash.digestLen
  { cipher := c
    secret := (c0ArrBytes hs.secret).take n
    earlyTrafficSecret := (c0ArrBytes hs.early_traffic_secret).take n
    clientHsSecret := (c0ArrBytes hs.client_handshake_secret).take n
    serverHsSecret := (c0ArrBytes hs.server_handshake_secret).take n
    clientTrafficSecret0 := (c0ArrBytes hs.client_traffic_secret_0).take n
    serverTrafficSecret0 := (c0ArrBytes hs.server_traffic_secret_0).take n
    exporterSecret := (c0ArrBytes hs.exporter_secret).take n
    resumptionMasterSecret := (c0ArrBytes hs.resumption_master_secret).take n
    readTrafficSecret := (c0ArrBytes hs.read_traffic_secret).take n
    writeTrafficSecret := (c0ArrBytes hs.write_traffic_secret).take n }

/-- Exact post-state of `bssl_tls13_fail_closed(hs, alert)`: absorbing dead state, alert,
all 19 secret/ECDHE/cookie/P-256/transcript-hash buffers zeroed, transcript reset, and both
AEAD contexts cleaned up to `aeadCtxZero`. -/
@[expose] public def hsFailClosed (hs : SSL_HANDSHAKE) (alert : BitVec 32) : SSL_HANDSHAKE :=
  { hs with
    state := 255#32
    wait := 0#32
    dead := 1#8
    last_alert := alert
    secret := c0ArrZero 48
    early_traffic_secret := c0ArrZero 48
    client_handshake_secret := c0ArrZero 48
    server_handshake_secret := c0ArrZero 48
    client_traffic_secret_0 := c0ArrZero 48
    server_traffic_secret_0 := c0ArrZero 48
    exporter_secret := c0ArrZero 48
    resumption_master_secret := c0ArrZero 48
    read_traffic_secret := c0ArrZero 48
    write_traffic_secret := c0ArrZero 48
    expected_verify_data := c0ArrZero 48
    ecdhe_private := c0ArrZero 32
    ecdhe_public := c0ArrZero 32
    ecdhe_shared := c0ArrZero 32
    peer_pubkey := c0ArrZero 32
    hrr_cookie := c0ArrZero 126
    hrr_cookie_len := 0#16
    ecdhe_public_p256 := c0ArrZero 65
    peer_ecdhe_p256 := c0ArrZero 65
    transcript := { hs.transcript with
      hash := hashCtxZero, buffer_len := 0#64, md := 0#64, error := 1#32 }
    read_aead := aeadCtxZero
    write_aead := aeadCtxZero }

/-- `hsFailClosed` zeroes all 19 secret/key/cookie/P-256/transcript-hash buffers, cleans up both
AEAD contexts, and sets absorbing dead-state / alert / transcript-error fields. -/
public theorem hsFailClosed_all_secrets_zero (hs : SSL_HANDSHAKE) (alert : BitVec 32) :
    let hs' := hsFailClosed hs alert
    hs'.state = 255#32 ∧ hs'.wait = 0#32 ∧ hs'.dead = 1#8 ∧ hs'.last_alert = alert ∧
    hs'.hrr_cookie_len = 0#16 ∧ hs'.transcript.buffer_len = 0#64 ∧
    hs'.transcript.md = 0#64 ∧ hs'.transcript.error = 1#32 ∧
    hs'.read_aead = aeadCtxZero ∧ hs'.write_aead = aeadCtxZero ∧
    c0ArrBytes hs'.secret = List.replicate 48 0 ∧
    c0ArrBytes hs'.early_traffic_secret = List.replicate 48 0 ∧
    c0ArrBytes hs'.client_handshake_secret = List.replicate 48 0 ∧
    c0ArrBytes hs'.server_handshake_secret = List.replicate 48 0 ∧
    c0ArrBytes hs'.client_traffic_secret_0 = List.replicate 48 0 ∧
    c0ArrBytes hs'.server_traffic_secret_0 = List.replicate 48 0 ∧
    c0ArrBytes hs'.exporter_secret = List.replicate 48 0 ∧
    c0ArrBytes hs'.resumption_master_secret = List.replicate 48 0 ∧
    c0ArrBytes hs'.read_traffic_secret = List.replicate 48 0 ∧
    c0ArrBytes hs'.write_traffic_secret = List.replicate 48 0 ∧
    c0ArrBytes hs'.expected_verify_data = List.replicate 48 0 ∧
    c0ArrBytes hs'.ecdhe_private = List.replicate 32 0 ∧
    c0ArrBytes hs'.ecdhe_public = List.replicate 32 0 ∧
    c0ArrBytes hs'.ecdhe_shared = List.replicate 32 0 ∧
    c0ArrBytes hs'.peer_pubkey = List.replicate 32 0 ∧
    c0ArrBytes hs'.hrr_cookie = List.replicate 126 0 ∧
    c0ArrBytes hs'.ecdhe_public_p256 = List.replicate 65 0 ∧
    c0ArrBytes hs'.peer_ecdhe_p256 = List.replicate 65 0 ∧
    hs'.transcript.hash.toBytes = List.replicate 208 0 := by
  dsimp only [hsFailClosed]
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    c0ArrBytes_zero 48, c0ArrBytes_zero 48, c0ArrBytes_zero 48, c0ArrBytes_zero 48,
    c0ArrBytes_zero 48, c0ArrBytes_zero 48, c0ArrBytes_zero 48, c0ArrBytes_zero 48,
    c0ArrBytes_zero 48, c0ArrBytes_zero 48, c0ArrBytes_zero 48, c0ArrBytes_zero 32,
    c0ArrBytes_zero 32, c0ArrBytes_zero 32, c0ArrBytes_zero 32, c0ArrBytes_zero 126,
    c0ArrBytes_zero 65, c0ArrBytes_zero 65, hashCtxZero_toBytes⟩

private theorem take_zero_48 (n : Nat) (h : n ≤ 48) :
    (c0ArrBytes (c0ArrZero 48)).take n = List.replicate n 0 := by
  rw [c0ArrBytes_zero, List.take_replicate, Nat.min_eq_left h]

/-- `hsFailClosed` refines `Spec.zeroizeKs` and satisfies `Spec.ksAllZero`. -/
public theorem hsFailClosed_refines_zeroizeKs (c : Tls13Cipher) (hs : SSL_HANDSHAKE)
    (alert : BitVec 32) :
    hsToKsState c (hsFailClosed hs alert) = Spec.zeroizeKs (hsToKsState c hs) ∧
    Spec.ksAllZero (hsToKsState c (hsFailClosed hs alert)) := by
  have hle : c.hash.digestLen ≤ 48 := by cases c.hash <;> decide
  have hlen : ∀ arr : C0Arr (BitVec 8) 48, ((c0ArrBytes arr).take c.hash.digestLen).length =
      c.hash.digestLen := fun arr =>
    List.length_take_of_le (by rw [c0ArrBytes_length]; exact hle)
  have heq : hsToKsState c (hsFailClosed hs alert) = Spec.zeroizeKs (hsToKsState c hs) := by
    simp only [hsToKsState, hsFailClosed, Spec.zeroizeKs, take_zero_48 _ hle, hlen]
  exact ⟨heq, heq ▸ Spec.zeroizeKs_allZero (hsToKsState c hs)⟩

private theorem sep_eq_eq_unique {a b m m' : Mem 64}
    (h1 : (Eq a ⋆ Eq b) m) (h2 : (Eq a ⋆ Eq b) m') : m = m' := by
  obtain ⟨_, _, hu1, _, rfl, rfl⟩ := sep_iff.mp h1
  obtain ⟨_, _, hu2, _, rfl, rfl⟩ := sep_iff.mp h2
  rw [← hu1, ← hu2]

private theorem sep_eq_rem_intro {A B : Mem 64 → Prop} {m : Mem 64} (h : (A ⋆ B) m) :
    ∃ m_rem, (A ⋆ Eq m_rem) m ∧ B m_rem := by
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := sep_iff.mp h
  exact ⟨m2, sep_iff.mpr ⟨m1, m2, hu, hd, h1, rfl⟩, h2⟩

private theorem sep_eq_rem_elim {A B : Mem 64 → Prop} {m_rem m' : Mem 64}
    (h : (A ⋆ Eq m_rem) m') (hB : B m_rem) : (A ⋆ B) m' :=
  sep_mono_r (fun _ heq => heq ▸ hB) h

private theorem hs_replace_disj_ro {hs hs' : SSL_HANDSHAKE} {hsPtr : BitVec 64}
    {m m' m_rem roMem : Mem 64} (hdisj : m.inter roMem = ∅)
    (hm : (Eq (hs.At hsPtr) ⋆ Eq m_rem) m) (hm' : (Eq (hs'.At hsPtr) ⋆ Eq m_rem) m') :
    m'.inter roMem = ∅ := by
  obtain ⟨_, _, hu1, _, rfl, rfl⟩ := sep_iff.mp hm
  obtain ⟨_, _, hu2, _, rfl, rfl⟩ := sep_iff.mp hm'
  have hhs1 : (hs.At hsPtr).inter roMem = ∅ := mem_inter_empty_iff.mpr fun k hk =>
    mem_inter_empty_iff.mp hdisj k (hu1 ▸ ExtHashMap.mem_union_iff.mpr (Or.inl hk))
  have hhs2 : (hs'.At hsPtr).inter roMem = ∅ :=
    bytes_inter_ro_same_len hhs1
      (by rw [SSL_HANDSHAKE.toBytes_length, SSL_HANDSHAKE.toBytes_length])
  exact mem_inter_empty_iff.mpr fun k hk => by
    rw [← hu2] at hk
    rcases ExtHashMap.mem_union_iff.mp hk with hk1 | hk2
    · exact mem_inter_empty_iff.mp hhs2 k hk1
    · exact mem_inter_empty_iff.mp hdisj k (hu1 ▸ ExtHashMap.mem_union_iff.mpr (Or.inr hk2))

private theorem reg2_ne_null_left {p1 p2 : BitVec 64} {n1 n2 : Nat} {m m_z : Mem 64}
    (hm0 : (0#64 : BitVec 64) ∈ m) (hn1 : 0 < n1)
    (h : (region p1 n1 ⋆ (region p2 n2 ⋆ Eq m)) m_z) : p1 ≠ 0#64 := by
  obtain ⟨m1, mr, _, hd, ⟨bs1, hl1, rfl⟩, hmr⟩ := sep_iff.mp h
  obtain ⟨_, m0', hu, _, _, rfl⟩ := sep_iff.mp hmr
  intro hp; subst hp
  exact mem_inter_empty_iff.mp hd 0#64 (by rw [mem_At_iff]; exact ⟨0, by omega, by simp⟩)
    (hu ▸ ExtHashMap.mem_union_iff.mpr (Or.inr hm0))

private theorem reg2_inter_ro {p1 p2 : BitVec 64} {n1 n2 : Nat} {roMem : Mem 64}
    (h1 : ∀ ma, region p1 n1 ma → ma.inter roMem = ∅)
    (h2 : ∀ ma, region p2 n2 ma → ma.inter roMem = ∅) :
    ∀ ma, (region p1 n1 ⋆ region p2 n2) ma → ma.inter roMem = ∅ := by
  intro ma hma; obtain ⟨m1, m2, hu, _, hm1, hm2⟩ := sep_iff.mp hma
  exact mem_inter_empty_iff.mpr fun k hk => by
    rw [← hu] at hk
    rcases ExtHashMap.mem_union_iff.mp hk with hk1 | hk2
    · exact mem_inter_empty_iff.mp (h1 m1 hm1) k hk1
    · exact mem_inter_empty_iff.mp (h2 m2 hm2) k hk2

private theorem mem_inter_ro_of_reg {p1 p2 : BitVec 64} {n1 n2 : Nat} {m m_cur roMem : Mem 64}
    (hdisj : m.inter roMem = ∅)
    (h12 : ∀ ma, (region p1 n1 ⋆ region p2 n2) ma → ma.inter roMem = ∅)
    (hm : ((region p1 n1 ⋆ region p2 n2) ⋆ Eq m) m_cur) : m_cur.inter roMem = ∅ := by
  obtain ⟨ma, mb, hu, _, hma, rfl⟩ := sep_iff.mp hm
  exact mem_inter_empty_iff.mpr fun k hk => by
    rw [← hu] at hk
    rcases ExtHashMap.mem_union_iff.mp hk with hka | hkb
    · exact mem_inter_empty_iff.mp (h12 ma hma) k hka
    · exact mem_inter_empty_iff.mp hdisj k hkb

/-- Predicate asserting `Ψ` provides spec `S` at code pointer `fp`. -/
@[expose] public def CodeHas (Ψ : CodeSpecEnv) (fp : BitVec 64) {as bs : List Ty}
    (S : Spec as bs) : Prop :=
  ∀ xs m Q X, S xs m Q X → Ψ fp as bs xs m Q X

private theorem focus_wp_mem {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {e : Expr Val Cont rs} {m : Mem 64}
    (h : ∀ m_c, m_c = m → wpRoInd ro Γ Ψ Q X e m_c) :
    wpRoInd ro Γ Ψ Q X e m := h m rfl

private theorem focus_pop_mem {p : BitVec 64} {sz : Nat} {P : Mem 64 → Prop} {m : Mem 64}
    (h : ∀ m_c, m_c = m → ∃ mf, (Eq mf ⋆ region p sz) m_c ∧ P mf) :
    ∃ mf, (Eq mf ⋆ region p sz) m ∧ P mf := h m rfl

private theorem roHasBytes_to_ro_sep {ro : RoState} {nm : Sym} {bs pfx : List UInt8}
    (h : RoHasBytes ro nm bs) (htake : bs.take pfx.length = pfx) (hle : bs.length ≤ 2 ^ 64) :
    ∃ p, ro.addr nm = some p ∧ p ≠ 0#64 ∧
      (Eq (pfx.At p) ⋆ (fun _ => True)) ro.mem := by
  obtain ⟨p, R_ro, ha, hnz, hmem⟩ := h
  have hsp : bs = pfx ++ bs.drop pfx.length := by
    conv => lhs; rw [← List.take_append_drop pfx.length bs, htake]
  have hlen : pfx.length + (bs.drop pfx.length).length ≤ 2 ^ 64 := by
    have := congrArg List.length hsp; rw [List.length_append] at this; omega
  rw [hsp, Mem.At_append_sep _ _ p hlen] at hmem
  exact ⟨p, ha, hnz, sep_mono_r (fun _ _ => trivial) (by fperm hmem)⟩

private theorem hs_set_tr_self (hs : SSL_HANDSHAKE) :
    hs.toBytes.take 48 ++ hs.transcript.toBytes ++ hs.toBytes.drop 296 = hs.toBytes := by
  simpa [SSL_HANDSHAKE.set_transcript] using SSL_HANDSHAKE.set_transcript_toBytes hs hs.transcript

private theorem hs_derive_step {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {c : Tls13Cipher} {hs hs' : SSL_HANDSHAKE}
    {hsPtr p_lbl p_th : BitVec 64} {off : Nat} {dstArr : C0Arr (BitVec 8) 48}
    {lbl th pad : List UInt8} {m m_rem : Mem 64} {e : Tup Val [i32] → Expr Val Cont rs}
    (hDerive : Γ.Has "bssl_hs_derive_secret" (bsslHsDeriveSecretSpec ro))
    (hcid : cipherIdToCipher? hs.cipher_id = some c)
    (hfit : off + 48 ≤ 2752) (hslice_dst : (hs.toBytes.drop off).take 48 = c0ArrBytes dstArr)
    (hset : hs.toBytes.take off ++
      c0ArrBytes (c0ArrSetPrefix dstArr
        (Tls13.deriveSecret c.hash ((c0ArrBytes hs.secret).take c.hash.digestLen) lbl th)) ++
      hs.toBytes.drop (off + 48) = hs'.toBytes)
    (hdisj : m.inter ro.mem = ∅) (hm : (Eq (hs.At hsPtr) ⋆ Eq m_rem) m)
    (hlbl_le : lbl.length ≤ 249) (hthL : th.length = c.hash.digestLen)
    (hpadL : pad.length = 48 - c.hash.digestLen)
    (hsec_nz : hsPtr + 1512#64 ≠ 0#64) (hdst_nz : hsPtr + BitVec.ofNat 64 off ≠ 0#64)
    (hlbl_nz : p_lbl ≠ 0#64) (hth_nz : p_th ≠ 0#64)
    (hro_lbl : (Eq (lbl.At p_lbl) ⋆ (fun _ => True)) ro.mem)
    (hm_th : (Eq ((th ++ pad).At p_th) ⋆ (fun _ => True)) m_rem)
    (hk : ∀ m', m'.inter ro.mem = ∅ → (Eq (hs'.At hsPtr) ⋆ Eq m_rem) m' →
      wpRoInd ro Γ Ψ Q X (e (1#32, ())) m') :
    wpRoInd ro Γ Ψ Q X
      (.call "bssl_hs_derive_secret" (as := [i16, i64, i64, i64, i64, i64]) (bs := [i32])
        (Arg.var hs.cipher_id, Arg.var (hsPtr + BitVec.ofNat 64 off),
          Arg.var (hsPtr + 1512#64), Arg.var p_lbl,
          Arg.imm (BitVec.ofNat 64 lbl.length), Arg.var p_th, ()) e) m := by
  have hhl_le : c.hash.digestLen ≤ 48 := by cases c.hash <;> decide
  have hll_to : (BitVec.ofNat 64 lbl.length).toNat = lbl.length := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hfoc := hs_focus_prefix48 (k := c.hash.digestLen) hhl_le hfit hslice_dst hm
  have hrSec := hs_roReadable_prefix48 (k := c.hash.digestLen) hdisj (by decide)
    (SSL_HANDSHAKE.slice_secret hs) hm
  have hrLbl : RoReadable ro p_lbl lbl m := roReadable_of_ro hdisj hro_lbl
  have hrTh : RoReadable ro p_th th m := by
    have h1 : (Eq ((th ++ pad).At p_th) ⋆ (Eq (hs.At hsPtr) ⋆ (fun _ => True))) m := by
      have := sep_mono_r (fun _ heq => heq ▸ hm_th) hm; fperm this
    have h2 := roReadable_take th.length (by rw [List.length_append, hthL, hpadL]; omega)
      (roReadable_of_mem hdisj h1)
    rwa [List.take_left' rfl] at h2
  refine FC.Head.head_wpRoInd_call rfl (hDerive _ _ _ _ ?_)
  dsimp only [bsslHsDeriveSecretSpec, vals, Arg.val]; rw [hcid]; dsimp only
  refine ⟨(c0ArrBytes hs.secret).take c.hash.digestLen, lbl, th, _,
    List.length_take_of_le (by rw [c0ArrBytes_length]; exact hhl_le), hll_to.symm, hthL,
    hfoc, hrSec, hrLbl, hrTh, ?_⟩
  rw [ite_eq_left ⟨hlbl_le, hdst_nz, hsec_nz, Or.inr hlbl_nz, hth_nz⟩]
  intro m1 hm1
  have hrep := hs_repack_prefix48 (hs' := hs') (Tls13.deriveSecret_length _ _ _ _)
    hhl_le hfit hset hm1
  exact hk m1 (hs_replace_disj_ro hdisj hm hrep) hrep

/-- Wipe stack `thash[48]` and pop `(hlen[8], thash[48])` for `derive_{handshake,app,resumption}`.
-/
private theorem bssl_wipe_thash_pop2_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv}
    {Q : Post [i32]} {X : XPost} {a1 p_th p_th' p_hl p_hl' : BitVec 64} {P : Mem 64 → Prop}
    {m : Mem 64} {k : Tup Val [] → Expr Val Cont [i32]}
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (ha1 : a1 = p_th) (hpth : p_th = p_th') (hphl : p_hl = p_hl')
    (hreg : (region p_th 48 ⋆ (region p_hl 8 ⋆ P)) m)
    (hk : ∀ mf1 mf2 mw, (Eq mf1 ⋆ region p_hl' 8) mw → (Eq mf2 ⋆ region p_th' 48) mf1 → P mf2 →
      wpRoInd ro Γ Ψ Q X (k ()) mw) :
    wpRoInd ro Γ Ψ Q X
      (.call (as := [i64, i64]) (bs := []) "bssl_memzero_u8" (Arg.var a1, Arg.imm 48#64, ()) k)
      m := by
  refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
  dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
  refine ⟨_, by rw [ha1]; exact hreg, fun mw hmw => ?_⟩; rw [ha1] at hmw
  have hwt := bytes_At_to_region (n := 48) List.length_replicate hmw
  obtain ⟨mf1, hmf1, hR1⟩ := pop_stack_1 (by fperm hwt : (region p_hl 8 ⋆ _) mw)
  obtain ⟨mf2, hmf2, hR2⟩ := pop_stack_1 hR1
  exact hk mf1 mf2 mw (hphl ▸ hmf1) (hpth ▸ hmf2) hR2
local macro "wipe_th_pop2" hZ:ident hp:ident hl:ident hr:term "," p:term : tactic => `(tactic| (
  refine bssl_wipe_thash_pop2_wp $hZ (by (try rw [add_sext0]); try rw [← $hp]) $hp $hl $hr
    fun mf1 mf2 _ h1 h2 hR2 => by
      sym => fsteps; ftactic => refine ⟨mf1, h1, ?_⟩; sym => fsteps; tactic =>
        refine ⟨mf2, h2, ?_⟩; dsimp only [wpRoInd, vals, Arg.val]
        have hfin := ($p) mf2 hR2; exact hfin))
private theorem derive_stack2_setup {ro : RoState} {hs : SSL_HANDSHAKE} {hsPtr : BitVec 64}
    (p_th p_hl : BitVec 64) {m m_rest m_z m_zt : Mem 64}
    (hm0 : (0#64 : BitVec 64) ∈ m) (hm_hs : (Eq (hs.At hsPtr) ⋆ Eq m_rest) m)
    (hdisj_z : m_z.inter ro.mem = ∅)
    (hcell : (cell (t := i64) p_hl 0#64 ⋆ Eq m_zt) m_z) (hreg_th : (region p_th 48 ⋆ Eq m) m_zt) :
    (region p_th 48 ⋆ region p_hl 8 ⋆ Eq m) m_z ∧ p_th ≠ 0#64 ∧
      (∀ ma, (region p_th 48 ⋆ region p_hl 8) ma → ma.inter ro.mem = ∅) ∧
      (Eq (hs.transcript.toBytes.At (hsPtr + 48#64)) ⋆
        hsFieldFrame hs hsPtr 48 248 (Eq m_rest ⋆ region p_th 48 ⋆
          cell (t := i64) p_hl 0#64)) m_z := by
  have hreg_both : (region p_th 48 ⋆ region p_hl 8 ⋆ Eq m) m_z := by
    have := sep_mono_r (fun _ heq => heq ▸ hreg_th) (cell64_to_region_8 hcell); fperm this
  have h1 : (cell (t := i64) p_hl 0#64 ⋆ region p_th 48 ⋆ Eq m) m_z := by
    have := sep_mono_r (fun _ heq => heq ▸ hreg_th) hcell; fperm this
  have hm_z_tr : (Eq (hs.At hsPtr) ⋆ Eq m_rest ⋆ region p_th 48 ⋆ cell (t := i64) p_hl 0#64) m_z :=
    by have := sep_mono (fun _ heq => heq ▸ hm_hs)
         (by fperm h1 : (Eq m ⋆ (region p_th 48 ⋆ cell (t := i64) p_hl 0#64)) m_z); fperm this
  exact ⟨hreg_both, reg2_ne_null_left (n1 := 48) hm0 (by decide) (by fperm hreg_both),
    reg2_inter_ro
      (region_inter_ro_of_mem_disj hdisj_z (by fperm hreg_both : (region p_th 48 ⋆ _) m_z))
      (region_inter_ro_of_mem_disj hdisj_z (by fperm hreg_both : (region p_hl 8 ⋆ _) m_z)),
    hs_focus_field (off := 48) (n := 248) (by decide) (SSL_HANDSHAKE.slice_transcript hs)
      (by fperm hm_z_tr)⟩
private theorem pack_stack2_after_gethash {hs : SSL_HANDSHAKE} {hsPtr p_th p_hl : BitVec 64}
    {th pad : List UInt8} {m_rest m1 : Mem 64} (hth_pad : (th ++ pad).length = 48)
    (hm1 : (Eq (hs.At hsPtr) ⋆ Eq m_rest ⋆ Eq ((th ++ pad).At p_th) ⋆
      cell (t := i64) p_hl (BitVec.ofNat 64 th.length)) m1) :
    ∃ m_r1, (Eq (hs.At hsPtr) ⋆ Eq m_r1) m1 ∧ (Eq ((th ++ pad).At p_th) ⋆ (fun _ => True)) m_r1 ∧
      (region p_th 48 ⋆ region p_hl 8 ⋆ Eq m_rest) m_r1 := by
  obtain ⟨m_r1, hm_split, hm_r1⟩ := sep_eq_rem_intro
    (by fperm hm1 : (Eq (hs.At hsPtr) ⋆ (Eq ((th ++ pad).At p_th) ⋆
      cell (t := i64) p_hl (BitVec.ofNat 64 th.length) ⋆ Eq m_rest)) m1)
  have h1 := bytes_At_to_region (n := 48) hth_pad (by fperm hm_r1)
  have h2 := cell64_to_region_8 (by fperm h1 : (cell (t := i64) p_hl _ ⋆ _) m_r1)
  exact ⟨m_r1, hm_split, sep_mono_r (fun _ _ => trivial) (by fperm hm_r1), by fperm h2⟩
private theorem derive_after_gethash {ro : RoState} {hs : SSL_HANDSHAKE}
    {hsPtr p_th p_hl : BitVec 64} {th pad : List UInt8} {m m_rest m1 : Mem 64}
    (hdisj : m.inter ro.mem = ∅) (hm_hs : (Eq (hs.At hsPtr) ⋆ Eq m_rest) m)
    (hthhl_ro : ∀ ma, (region p_th 48 ⋆ region p_hl 8) ma → ma.inter ro.mem = ∅)
    (hth_ok : th.length = 32 ∨ th.length = 48) (hpadL : pad.length = 48 - th.length)
    (hm1 : (Eq (hs.transcript.toBytes.At (hsPtr + 48#64)) ⋆
      Eq ((th ++ pad).At p_th) ⋆ cell (t := i64) p_hl (BitVec.ofNat 64 th.length) ⋆
      hsFieldFrame hs hsPtr 48 248 (Eq m_rest)) m1) :
    (th ++ pad).length = 48 ∧
      (Eq (hs.At hsPtr) ⋆ (Eq ((th ++ pad).At p_th) ⋆
        cell (t := i64) p_hl (BitVec.ofNat 64 th.length) ⋆ Eq m_rest)) m1 ∧
      (region p_th 48 ⋆ (region p_hl 8 ⋆ Eq m)) m1 ∧ m1.inter ro.mem = ∅ ∧
      loadVal (roLoadMem ro.mem m1) i16 (hsPtr + 8#64) = some hs.cipher_id := by
  have hrep1 := hs_repack_field (hs' := hs) (SSL_TRANSCRIPT.toBytes_length hs.transcript)
    (by decide) (hs_set_tr_self hs) (by fperm [hsFieldFrame] hm1)
  have hth_pad : (th ++ pad).length = 48 := by rw [List.length_append, hpadL]; omega
  obtain ⟨_, hm1_hs, _, hreg_r1⟩ := pack_stack2_after_gethash hth_pad (by fperm hrep1)
  have hreg1_m : (region p_th 48 ⋆ (region p_hl 8 ⋆ Eq m)) m1 := by
    have h1 : ((region p_th 48 ⋆ region p_hl 8) ⋆ (Eq (hs.At hsPtr) ⋆ Eq m_rest)) m1 := by
      have := sep_eq_rem_elim hm1_hs hreg_r1; fperm this
    have := sep_mono_r (fun _ h => sep_eq_eq_unique hm_hs h) h1; fperm this
  exact ⟨hth_pad, by fperm hrep1, hreg1_m, mem_inter_ro_of_reg hdisj hthhl_ro (by fperm hreg1_m),
    loadVal_bits_mem_off ro hsPtr hs.toBytes 2752 8 16 hs.cipher_id _ m1
      (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide)
      (SSL_HANDSHAKE.slice_cipher_id hs) (by fperm hrep1)⟩

private theorem reg_of_hs_split {hs' : SSL_HANDSHAKE} {hsPtr p_th p_hl : BitVec 64}
    {m_rest m_r1 m' : Mem 64} {R : Mem 64 → Prop}
    (hm' : (Eq (hs'.At hsPtr) ⋆ Eq m_r1) m')
    (hr1 : (region p_th 48 ⋆ region p_hl 8 ⋆ Eq m_rest) m_r1)
    (hrest : (region 0#64 1 ⋆ R) m_rest) :
    (region p_th 48 ⋆ (region p_hl 8 ⋆ (Eq (hs'.At hsPtr) ⋆ region 0#64 1 ⋆ R))) m' := by
  have h1 : (Eq (hs'.At hsPtr) ⋆ (region p_th 48 ⋆ region p_hl 8 ⋆ Eq m_rest)) m' :=
    sep_eq_rem_elim hm' hr1
  have h2 : (Eq (hs'.At hsPtr) ⋆ (region p_th 48 ⋆ region p_hl 8 ⋆ (region 0#64 1 ⋆ R))) m' := by
    have := sep_mono_r (fun _ heq => heq ▸ hrest)
      (by fperm h1 : ((Eq (hs'.At hsPtr) ⋆ region p_th 48 ⋆ region p_hl 8) ⋆ Eq m_rest) m')
    fperm this
  fperm h2

/-! ## 1. Secret Derivations (`handshake`, `application`, `resumption`) -/

/-- Spec for `bssl_tls13_derive_handshake_secrets(hs)`: hashes transcript into stack `thash[48]`,
derives `client_handshake_secret` and `server_handshake_secret` refining `Spec.ksDeriveHandshake`,
and wipes `thash[48]` on all exit paths. -/
@[expose] public def bsslTls13DeriveHandshakeSecretsSpec (ro : RoState) : Spec [i64] [i32] :=
  fun (hsPtr, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (th? : Option (List UInt8)) (R : Mem 64 → Prop),
      m.inter ro.mem = ∅ ∧ (Eq (hs.At hsPtr) ⋆ region 0#64 1 ⋆ R) m ∧
      match th? with
      | none => Q (0#32, ()) m
      | some th =>
        (th.length = 32 ∨ th.length = 48) ∧
        match cipherIdToCipher? hs.cipher_id with
        | none => Q (0#32, ()) m
        | some c =>
          th.length = c.hash.digestLen ∧
          let st' := Spec.ksDeriveHandshake (hsToKsState c hs) th
          let hs1 := hs.set_client_handshake_secret
            (c0ArrSetPrefix hs.client_handshake_secret st'.clientHsSecret)
          let hs' := hs1.set_server_handshake_secret
            (c0ArrSetPrefix hs1.server_handshake_secret st'.serverHsSecret)
          ∀ m', (Eq (hs'.At hsPtr) ⋆ region 0#64 1 ⋆ R) m' → Q (1#32, ()) m'

/-- `bssl_tls13_derive_handshake_secrets` refines `Spec.ksDeriveHandshake` and wipes stack
`thash[48]` on both error and success paths. -/
public theorem bssl_tls13_derive_handshake_secrets_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hRo : KeyScheduleRo ro)
    (hGetHash : Γ.Has "bssl_transcript_get_hash" bsslTranscriptGetHashSpec)
    (hDerive : Γ.Has "bssl_hs_derive_secret" (bsslHsDeriveSecretSpec ro))
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ a m Q X, bsslTls13DeriveHandshakeSecretsSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_derive_handshake_secrets_body a m Q X := by
  rintro ⟨hsPtr, ⟨⟩⟩ m Q X ⟨hs, th?, R, hdisj, hm, hmatch⟩
  unfold Func.wpRoInd bssl_tls13_derive_handshake_secrets_body
  obtain ⟨m_rest, hm_hs, hm_rest⟩ := sep_eq_rem_intro
    (by fperm hm : (Eq (hs.At hsPtr) ⋆ (region 0#64 1 ⋆ R)) m)
  obtain ⟨p_c, ha_c, hnz_c, hro_c⟩ := roHasBytes_to_ro_sep hRo.lbl_c_hs
    (by decide : (Tls13.labelClientHsTraffic ++ [0]).take Tls13.labelClientHsTraffic.length =
      Tls13.labelClientHsTraffic) (by decide)
  obtain ⟨p_s, ha_s, hnz_s, hro_s⟩ := roHasBytes_to_ro_sep hRo.lbl_s_hs
    (by decide : (Tls13.labelServerHsTraffic ++ [0]).take Tls13.labelServerHsTraffic.length =
      Tls13.labelServerHsTraffic) (by decide)
  have hm0 : (0#64 : BitVec 64) ∈ m := mem0_of_region0 (by fperm hm : (region 0#64 1 ⋆ _) m)
  have hsec_nz : hsPtr + 1512#64 ≠ 0#64 := hs_field_ne_null hm (by decide)
  have hchs_nz : hsPtr + 1608#64 ≠ 0#64 := hs_field_ne_null hm (by decide)
  have hshs_nz : hsPtr + 1656#64 ≠ 0#64 := hs_field_ne_null hm (by decide)
  sym =>
    fsteps; ftactic =>
      refine focus_stack2 (rs := [i32]) (Q := Q) (X := X)
        fun p_th p_hl m_z hpth hphl hm_eq => ?_
      have hdisj_z : m_z.inter ro.mem = ∅ := by rw [hm_eq]; assumption
      have ⟨_, hc0, hr0⟩ : ∃ z, (cell (t := i64) p_hl 0#64 ⋆ Eq z) m_z ∧
          (region p_th 48 ⋆ Eq m) z := ⟨_, by rw [hphl, hm_eq]; framecalc, by rw [hpth]; framecalc⟩
      obtain ⟨hreg_both, hpth_nz, hthhl_ro, hfoc_tr⟩ :=
        derive_stack2_setup p_th p_hl hm0 hm_hs hdisj_z hc0 hr0
      refine FC.Head.head_wpRoInd_call rfl (hGetHash _ _ _ _ ?_)
      dsimp only [bsslTranscriptGetHashSpec, vals, Arg.val]
      refine ⟨hs.transcript, th?, 0#64, _,
        by rw [add_sext0, ← hpth, ← hphl]; fperm [hsFieldFrame] hfoc_tr, ?_⟩
      cases th? with
      | none =>
        dsimp only at hmatch ⊢
        sym => fsteps; ftactic =>
          wipe_th_pop2 hMemzero hpth hphl
            (by fperm hreg_both : (region p_th 48 ⋆ (region p_hl 8 ⋆ Eq m)) m_z),
            (fun mf2 (hR2 : Eq m mf2) => hR2 ▸ hmatch)
      | some th =>
        dsimp only at hmatch ⊢; rcases hmatch with ⟨hth_ok, hcid_m⟩
        refine ⟨hth_ok, fun m1 pad hpadL hm1 => ?_⟩
        rw [add_sext0, ← hpth, ← hphl] at hm1
        dsimp only [SSL_TRANSCRIPT.At] at hm1; rw [show (48 : BitVec 64) = 48#64 from rfl] at hm1
        obtain ⟨hth_pad, hrep1, hreg1_m, hdisj1, hld_cid⟩ :=
          derive_after_gethash hdisj hm_hs hthhl_ro hth_ok hpadL (by fperm [hsFieldFrame] hm1)
        sym =>
          fsteps; ftactic =>
            refine ⟨hs.cipher_id, hld_cid, ?_⟩
            sym =>
              fsteps; ftactic =>
                cases hcid : cipherIdToCipher? hs.cipher_id with
                | none =>
                  rw [hcid] at hcid_m; dsimp only at hcid_m
                  refine FC.Head.head_wpRoInd_call rfl (hDerive _ _ _ _ ?_)
                  dsimp only [bsslHsDeriveSecretSpec, vals, Arg.val]; rw [hcid]; dsimp only
                  sym => fsteps; ftactic =>
                    wipe_th_pop2 hMemzero hpth hphl hreg1_m,
                      (fun mf2 (hR2 : Eq m mf2) => hR2 ▸ hcid_m)
                | some c =>
                  rw [hcid] at hcid_m; dsimp only at hcid_m; rcases hcid_m with ⟨hthL, hQ1⟩
                  obtain ⟨m_r1, hm1_hs, hth_true, hreg_r1⟩ :=
                    pack_stack2_after_gethash hth_pad (by fperm hrep1)
                  let st' := Spec.ksDeriveHandshake (hsToKsState c hs) th
                  let hs1 := hs.set_client_handshake_secret
                    (c0ArrSetPrefix hs.client_handshake_secret st'.clientHsSecret)
                  let hs2 := hs1.set_server_handshake_secret
                    (c0ArrSetPrefix hs1.server_handshake_secret st'.serverHsSecret)
                  rw [add_sext0, add_sext0, add_sext0, ← hpth]
                  refine hs_derive_step (hs' := hs1) hDerive hcid (by decide)
                    (SSL_HANDSHAKE.slice_client_handshake_secret hs)
                    (SSL_HANDSHAKE.set_client_handshake_secret_toBytes hs _) hdisj1 hm1_hs
                    (by decide) hthL (by omega) hsec_nz hchs_nz hnz_c hpth_nz hro_c hth_true
                    fun m2 hdisj2 hm2_hs => ?_
                  sym =>
                    fsteps; ftactic =>
                      (try rw [add_sext0, add_sext0, add_sext0]); (try rw [← hpth])
                      refine hs_derive_step (c := c) (hs' := hs2) hDerive
                        (by simpa [hs1, SSL_HANDSHAKE.set_client_handshake_secret] using hcid)
                        (by decide) (SSL_HANDSHAKE.slice_server_handshake_secret hs1)
                        (SSL_HANDSHAKE.set_server_handshake_secret_toBytes hs1 _) hdisj2 hm2_hs
                        (by decide) hthL (by omega) hsec_nz hshs_nz hnz_s hpth_nz hro_s hth_true
                        fun m3 _ hm3_hs => ?_
                      have hreg3 := reg_of_hs_split hm3_hs hreg_r1 hm_rest
                      sym => fsteps; ftactic =>
                        wipe_th_pop2 hMemzero hpth hphl hreg3,
                          (fun mf2 hR2 => hQ1 mf2 (by fperm hR2))

/-- Spec for `bssl_tls13_derive_application_secrets(hs)`: hashes transcript into stack `thash[48]`,
derives `client_traffic_secret_0`, `server_traffic_secret_0`, and `exporter_secret` refining
`Spec.ksDeriveApplication`, and wipes `thash[48]` on all exit paths. -/
@[expose] public def bsslTls13DeriveApplicationSecretsSpec (ro : RoState) : Spec [i64] [i32] :=
  fun (hsPtr, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (th? : Option (List UInt8)) (R : Mem 64 → Prop),
      m.inter ro.mem = ∅ ∧ (Eq (hs.At hsPtr) ⋆ region 0#64 1 ⋆ R) m ∧
      match th? with
      | none => Q (0#32, ()) m
      | some th =>
        (th.length = 32 ∨ th.length = 48) ∧
        match cipherIdToCipher? hs.cipher_id with
        | none => Q (0#32, ()) m
        | some c =>
          th.length = c.hash.digestLen ∧
          let st' := Spec.ksDeriveApplication (hsToKsState c hs) th
          let hs1 := hs.set_client_traffic_secret_0
            (c0ArrSetPrefix hs.client_traffic_secret_0 st'.clientTrafficSecret0)
          let hs2 := hs1.set_server_traffic_secret_0
            (c0ArrSetPrefix hs1.server_traffic_secret_0 st'.serverTrafficSecret0)
          let hs' := hs2.set_exporter_secret
            (c0ArrSetPrefix hs2.exporter_secret st'.exporterSecret)
          ∀ m', (Eq (hs'.At hsPtr) ⋆ region 0#64 1 ⋆ R) m' → Q (1#32, ()) m'

/-- `bssl_tls13_derive_application_secrets` refines `Spec.ksDeriveApplication` and wipes stack
`thash[48]` on both error and success paths. -/
public theorem bssl_tls13_derive_application_secrets_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hRo : KeyScheduleRo ro)
    (hGetHash : Γ.Has "bssl_transcript_get_hash" bsslTranscriptGetHashSpec)
    (hDerive : Γ.Has "bssl_hs_derive_secret" (bsslHsDeriveSecretSpec ro))
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ a m Q X, bsslTls13DeriveApplicationSecretsSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_derive_application_secrets_body a m Q X := by
  rintro ⟨hsPtr, ⟨⟩⟩ m Q X ⟨hs, th?, R, hdisj, hm, hmatch⟩
  unfold Func.wpRoInd bssl_tls13_derive_application_secrets_body
  obtain ⟨m_rest, hm_hs, hm_rest⟩ := sep_eq_rem_intro
    (by fperm hm : (Eq (hs.At hsPtr) ⋆ (region 0#64 1 ⋆ R)) m)
  obtain ⟨p_c, ha_c, hnz_c, hro_c⟩ := roHasBytes_to_ro_sep hRo.lbl_c_ap
    (by decide : (Tls13.labelClientAppTraffic ++ [0]).take Tls13.labelClientAppTraffic.length =
      Tls13.labelClientAppTraffic) (by decide)
  obtain ⟨p_s, ha_s, hnz_s, hro_s⟩ := roHasBytes_to_ro_sep hRo.lbl_s_ap
    (by decide : (Tls13.labelServerAppTraffic ++ [0]).take Tls13.labelServerAppTraffic.length =
      Tls13.labelServerAppTraffic) (by decide)
  obtain ⟨p_e, ha_e, hnz_e, hro_e⟩ := roHasBytes_to_ro_sep hRo.lbl_exp
    (by decide : (Tls13.labelExpMaster ++ [0]).take Tls13.labelExpMaster.length =
      Tls13.labelExpMaster) (by decide)
  have hm0 : (0#64 : BitVec 64) ∈ m := mem0_of_region0 (by fperm hm : (region 0#64 1 ⋆ _) m)
  have hsec_nz : hsPtr + 1512#64 ≠ 0#64 := hs_field_ne_null hm (by decide)
  have hcap_nz : hsPtr + 1704#64 ≠ 0#64 := hs_field_ne_null hm (by decide)
  have hsap_nz : hsPtr + 1752#64 ≠ 0#64 := hs_field_ne_null hm (by decide)
  have hexp_nz : hsPtr + 1800#64 ≠ 0#64 := hs_field_ne_null hm (by decide)
  sym =>
    fsteps; ftactic =>
      refine focus_stack2 (rs := [i32]) (Q := Q) (X := X)
        fun p_th p_hl m_z hpth hphl hm_eq => ?_
      have hdisj_z : m_z.inter ro.mem = ∅ := by rw [hm_eq]; assumption
      have ⟨_, hc0, hr0⟩ : ∃ z, (cell (t := i64) p_hl 0#64 ⋆ Eq z) m_z ∧
          (region p_th 48 ⋆ Eq m) z := ⟨_, by rw [hphl, hm_eq]; framecalc, by rw [hpth]; framecalc⟩
      obtain ⟨hreg_both, hpth_nz, hthhl_ro, hfoc_tr⟩ :=
        derive_stack2_setup p_th p_hl hm0 hm_hs hdisj_z hc0 hr0
      refine FC.Head.head_wpRoInd_call rfl (hGetHash _ _ _ _ ?_)
      dsimp only [bsslTranscriptGetHashSpec, vals, Arg.val]
      refine ⟨hs.transcript, th?, 0#64, _,
        by rw [add_sext0, ← hpth, ← hphl]; fperm [hsFieldFrame] hfoc_tr, ?_⟩
      cases th? with
      | none =>
        dsimp only at hmatch ⊢
        sym => fsteps; ftactic =>
          wipe_th_pop2 hMemzero hpth hphl
            (by fperm hreg_both : (region p_th 48 ⋆ (region p_hl 8 ⋆ Eq m)) m_z),
            (fun mf2 (hR2 : Eq m mf2) => hR2 ▸ hmatch)
      | some th =>
        dsimp only at hmatch ⊢; rcases hmatch with ⟨hth_ok, hcid_m⟩
        refine ⟨hth_ok, fun m1 pad hpadL hm1 => ?_⟩
        rw [add_sext0, ← hpth, ← hphl] at hm1
        dsimp only [SSL_TRANSCRIPT.At] at hm1; rw [show (48 : BitVec 64) = 48#64 from rfl] at hm1
        obtain ⟨hth_pad, hrep1, hreg1_m, hdisj1, hld_cid⟩ :=
          derive_after_gethash hdisj hm_hs hthhl_ro hth_ok hpadL (by fperm [hsFieldFrame] hm1)
        sym =>
          fsteps; ftactic =>
            refine ⟨hs.cipher_id, hld_cid, ?_⟩
            sym =>
              fsteps; ftactic =>
                cases hcid : cipherIdToCipher? hs.cipher_id with
                | none =>
                  rw [hcid] at hcid_m; dsimp only at hcid_m
                  refine FC.Head.head_wpRoInd_call rfl (hDerive _ _ _ _ ?_)
                  dsimp only [bsslHsDeriveSecretSpec, vals, Arg.val]; rw [hcid]; dsimp only
                  sym => fsteps; ftactic =>
                    wipe_th_pop2 hMemzero hpth hphl hreg1_m,
                      (fun mf2 (hR2 : Eq m mf2) => hR2 ▸ hcid_m)
                | some c =>
                  rw [hcid] at hcid_m; dsimp only at hcid_m; rcases hcid_m with ⟨hthL, hQ1⟩
                  obtain ⟨m_r1, hm1_hs, hth_true, hreg_r1⟩ :=
                    pack_stack2_after_gethash hth_pad (by fperm hrep1)
                  let st' := Spec.ksDeriveApplication (hsToKsState c hs) th
                  let hs1 := hs.set_client_traffic_secret_0
                    (c0ArrSetPrefix hs.client_traffic_secret_0 st'.clientTrafficSecret0)
                  let hs2 := hs1.set_server_traffic_secret_0
                    (c0ArrSetPrefix hs1.server_traffic_secret_0 st'.serverTrafficSecret0)
                  let hs3 := hs2.set_exporter_secret
                    (c0ArrSetPrefix hs2.exporter_secret st'.exporterSecret)
                  rw [add_sext0, add_sext0, add_sext0, ← hpth]
                  refine hs_derive_step (hs' := hs1) hDerive hcid (by decide)
                    (SSL_HANDSHAKE.slice_client_traffic_secret_0 hs)
                    (SSL_HANDSHAKE.set_client_traffic_secret_0_toBytes hs _) hdisj1 hm1_hs
                    (by decide) hthL (by omega) hsec_nz hcap_nz hnz_c hpth_nz hro_c hth_true
                    fun m2 hdisj2 hm2_hs => ?_
                  sym =>
                    fsteps; ftactic =>
                      (try rw [add_sext0, add_sext0, add_sext0]); (try rw [← hpth])
                      refine hs_derive_step (c := c) (hs' := hs2) hDerive
                        (by simpa [hs1, SSL_HANDSHAKE.set_client_traffic_secret_0] using hcid)
                        (by decide) (SSL_HANDSHAKE.slice_server_traffic_secret_0 hs1)
                        (SSL_HANDSHAKE.set_server_traffic_secret_0_toBytes hs1 _) hdisj2 hm2_hs
                        (by decide) hthL (by omega) hsec_nz hsap_nz hnz_s hpth_nz hro_s hth_true
                        fun m3 hdisj3 hm3_hs => ?_
                      sym =>
                        fsteps; ftactic =>
                          (try rw [add_sext0, add_sext0, add_sext0]); (try rw [← hpth])
                          refine hs_derive_step (c := c) (hs' := hs3) hDerive
                            (by simpa [hs2, hs1, SSL_HANDSHAKE.set_server_traffic_secret_0,
                              SSL_HANDSHAKE.set_client_traffic_secret_0] using hcid) (by decide)
                            (SSL_HANDSHAKE.slice_exporter_secret hs2)
                            (SSL_HANDSHAKE.set_exporter_secret_toBytes hs2 _) hdisj3 hm3_hs
                            (by decide) hthL (by omega) hsec_nz hexp_nz hnz_e hpth_nz hro_e
                            hth_true fun m4 _ hm4_hs => ?_
                          have hreg4 := reg_of_hs_split hm4_hs hreg_r1 hm_rest
                          sym => fsteps; ftactic =>
                            wipe_th_pop2 hMemzero hpth hphl hreg4,
                              (fun mf2 hR2 => hQ1 mf2 (by fperm hR2))

/-- Spec for `bssl_tls13_derive_resumption_secret(hs)`: hashes transcript into stack `thash[48]`,
rejects `hash_len > 48` or invalid `cipher_id` with `0#32`, derives `resumption_master_secret`
refining `Spec.ksDeriveResumption`, and wipes `thash[48]` on all exit paths. -/
@[expose] public def bsslTls13DeriveResumptionSecretSpec (ro : RoState) : Spec [i64] [i32] :=
  fun (hsPtr, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (th? : Option (List UInt8)) (R : Mem 64 → Prop),
      m.inter ro.mem = ∅ ∧ (Eq (hs.At hsPtr) ⋆ region 0#64 1 ⋆ R) m ∧
      match th? with
      | none => Q (0#32, ()) m
      | some th =>
        (th.length = 32 ∨ th.length = 48) ∧
        if 48 < hs.hash_len.toNat then Q (0#32, ()) m
        else
          match cipherIdToCipher? hs.cipher_id with
          | none => Q (0#32, ()) m
          | some c =>
            th.length = c.hash.digestLen ∧
            let st' := Spec.ksDeriveResumption (hsToKsState c hs) th
            let hs' := hs.set_resumption_master_secret
              (c0ArrSetPrefix hs.resumption_master_secret st'.resumptionMasterSecret)
            ∀ m', (Eq (hs'.At hsPtr) ⋆ region 0#64 1 ⋆ R) m' → Q (1#32, ()) m'

/-- `bssl_tls13_derive_resumption_secret` refines `Spec.ksDeriveResumption`, rejects
`hash_len > 48` with `0#32`, and wipes stack `thash[48]` on all exit paths. -/
public theorem bssl_tls13_derive_resumption_secret_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hRo : KeyScheduleRo ro)
    (hGetHash : Γ.Has "bssl_transcript_get_hash" bsslTranscriptGetHashSpec)
    (hDerive : Γ.Has "bssl_hs_derive_secret" (bsslHsDeriveSecretSpec ro))
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ a m Q X, bsslTls13DeriveResumptionSecretSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_derive_resumption_secret_body a m Q X := by
  rintro ⟨hsPtr, ⟨⟩⟩ m Q X ⟨hs, th?, R, hdisj, hm, hmatch⟩
  unfold Func.wpRoInd bssl_tls13_derive_resumption_secret_body
  obtain ⟨m_rest, hm_hs, hm_rest⟩ := sep_eq_rem_intro
    (by fperm hm : (Eq (hs.At hsPtr) ⋆ (region 0#64 1 ⋆ R)) m)
  obtain ⟨p_r, ha_r, hnz_r, hro_r⟩ := roHasBytes_to_ro_sep hRo.lbl_res
    (by decide : (Tls13.labelResMaster ++ [0]).take Tls13.labelResMaster.length =
      Tls13.labelResMaster) (by decide)
  have hm0 : (0#64 : BitVec 64) ∈ m := mem0_of_region0 (by fperm hm : (region 0#64 1 ⋆ _) m)
  have hsec_nz : hsPtr + 1512#64 ≠ 0#64 := hs_field_ne_null hm (by decide)
  have hres_nz : hsPtr + 1848#64 ≠ 0#64 := hs_field_ne_null hm (by decide)
  sym =>
    fsteps; ftactic =>
      refine focus_stack2 (rs := [i32]) (Q := Q) (X := X)
        fun p_th p_hl m_z hpth hphl hm_eq => ?_
      have hdisj_z : m_z.inter ro.mem = ∅ := by rw [hm_eq]; assumption
      have ⟨_, hc0, hr0⟩ : ∃ z, (cell (t := i64) p_hl 0#64 ⋆ Eq z) m_z ∧
          (region p_th 48 ⋆ Eq m) z := ⟨_, by rw [hphl, hm_eq]; framecalc, by rw [hpth]; framecalc⟩
      obtain ⟨hreg_both, hpth_nz, hthhl_ro, hfoc_tr⟩ :=
        derive_stack2_setup p_th p_hl hm0 hm_hs hdisj_z hc0 hr0
      refine FC.Head.head_wpRoInd_call rfl (hGetHash _ _ _ _ ?_)
      dsimp only [bsslTranscriptGetHashSpec, vals, Arg.val]
      refine ⟨hs.transcript, th?, 0#64, _,
        by rw [add_sext0, ← hpth, ← hphl]; fperm [hsFieldFrame] hfoc_tr, ?_⟩
      cases th? with
      | none =>
        dsimp only at hmatch ⊢
        sym => fsteps; ftactic =>
          wipe_th_pop2 hMemzero hpth hphl
            (by fperm hreg_both : (region p_th 48 ⋆ (region p_hl 8 ⋆ Eq m)) m_z),
            (fun mf2 (hR2 : Eq m mf2) => hR2 ▸ hmatch)
      | some th =>
        dsimp only at hmatch ⊢; rcases hmatch with ⟨hth_ok, hgt_ite⟩
        refine ⟨hth_ok, fun m1 pad hpadL hm1 => ?_⟩
        rw [add_sext0, ← hpth, ← hphl] at hm1
        dsimp only [SSL_TRANSCRIPT.At] at hm1; rw [show (48 : BitVec 64) = 48#64 from rfl] at hm1
        obtain ⟨hth_pad, hrep1, hreg1_m, hdisj1, hld_cid⟩ :=
          derive_after_gethash hdisj hm_hs hthhl_ro hth_ok hpadL (by fperm [hsFieldFrame] hm1)
        have hld_hl1 : loadVal (roLoadMem ro.mem m1) i8 (hsPtr + 14#64) = some hs.hash_len :=
          loadVal_bits_mem_off ro hsPtr hs.toBytes 2752 14 8 hs.hash_len _ m1
            (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide)
            (SSL_HANDSHAKE.slice_hash_len hs) (by fperm hrep1)
        by_cases hgt : 48 < hs.hash_len.toNat
        · rw [ite_eq_left hgt] at hgt_ite
          have hgt64 : 48#64 < BitVec.setWidth 64 hs.hash_len := by
            rw [BitVec.lt_def, bv_zext_toNat (by decide)]; exact hgt
          sym =>
            fsteps; ftactic =>
              refine ⟨hs.hash_len, hld_hl1, ?_⟩
              sym => fsteps; ftactic =>
                wipe_th_pop2 hMemzero hpth hphl hreg1_m,
                  (fun mf2 (hR2 : Eq m mf2) => hR2 ▸ hgt_ite)
        · rw [ite_eq_right hgt] at hgt_ite
          have hle64 : ¬ (48#64 < BitVec.setWidth 64 hs.hash_len) := by
            rw [BitVec.lt_def, bv_zext_toNat (by decide)]; exact hgt
          sym =>
            fsteps; ftactic =>
              refine ⟨hs.hash_len, hld_hl1, ?_⟩
              sym =>
                fsteps; ftactic =>
                  refine ⟨hs.cipher_id, hld_cid, ?_⟩
                  sym =>
                    fsteps; ftactic =>
                      cases hcid : cipherIdToCipher? hs.cipher_id with
                      | none =>
                        rw [hcid] at hgt_ite; dsimp only at hgt_ite
                        refine FC.Head.head_wpRoInd_call rfl (hDerive _ _ _ _ ?_)
                        dsimp only [bsslHsDeriveSecretSpec, vals, Arg.val]; rw [hcid]; dsimp only
                        sym => fsteps; ftactic =>
                          wipe_th_pop2 hMemzero hpth hphl hreg1_m,
                            (fun mf2 (hR2 : Eq m mf2) => hR2 ▸ hgt_ite)
                      | some c =>
                        rw [hcid] at hgt_ite; dsimp only at hgt_ite; rcases hgt_ite with ⟨hthL, hQ1⟩
                        obtain ⟨m_r1, hm1_hs, hth_true, hreg_r1⟩ :=
                          pack_stack2_after_gethash hth_pad (by fperm hrep1)
                        let st' := Spec.ksDeriveResumption (hsToKsState c hs) th
                        let hs' := hs.set_resumption_master_secret
                          (c0ArrSetPrefix hs.resumption_master_secret st'.resumptionMasterSecret)
                        rw [add_sext0, add_sext0, add_sext0, ← hpth]
                        refine hs_derive_step (hs' := hs') hDerive hcid (by decide)
                          (SSL_HANDSHAKE.slice_resumption_master_secret hs)
                          (SSL_HANDSHAKE.set_resumption_master_secret_toBytes hs _) hdisj1 hm1_hs
                          (by decide) hthL (by omega) hsec_nz hres_nz hnz_r hpth_nz hro_r hth_true
                          fun m2 _ hm2_hs => ?_
                        have hreg2 := reg_of_hs_split hm2_hs hreg_r1 hm_rest
                        sym => fsteps; ftactic =>
                          wipe_th_pop2 hMemzero hpth hphl hreg2,
                            (fun mf2 hR2 => hQ1 mf2 (by fperm hR2))

/-! ## 2. Traffic Key Rotation (`bssl_tls13_rotate_traffic_key`, `.callInd`) -/

/-- Spec for `bssl_tls13_rotate_traffic_key(hs, is_read)`:
- Rejects `hs == null`, `hs->method == null`, inbound `is_read ≠ 0 ∧ key_update_count ≥ 32`
  (`BSSL_MAX_KEY_UPDATES`, matching `Spec.ksRotateTrafficKey_max_reject`), or `hash_len ∉ {32, 48}`
  with `0#32`.
- Outbound (`is_read = 0`) is NOT gated by `key_update_count` and does NOT increment it.
- Ratchets `{read,write}_traffic_secret` via `Spec.rotateTrafficSecret` (`"traffic upd"`),
  wipes stack `next_sec[48]`, dispatches `.callInd hs->method->set_{read,write}_state`, wipes
  `{read,write}_traffic_secret[48]` on callback failure (`ok = 0`), and increments
  `key_update_count` ONLY on inbound (`is_read ≠ 0`) success (`ok = 1`). -/
@[expose] public def bsslTls13RotateTrafficKeySpec (ro : RoState) : Spec [i64, i32] [i32] :=
  fun (hsPtr, isRead, ()) m Q _ =>
    if hsPtr = 0#64 then Q (0#32, ()) m
    else
      ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop),
        m.inter ro.mem = ∅ ∧ (Eq (hs.At hsPtr) ⋆ region 0#64 1 ⋆ R) m ∧
        if hs.method = 0#64 then Q (0#32, ()) m
        else if isRead ≠ 0#32 ∧ 32 ≤ hs.key_update_count.toNat then Q (0#32, ()) m
        else if hs.hash_len ≠ 32#8 ∧ hs.hash_len ≠ 48#8 then Q (0#32, ()) m
        else
          match cipherIdToCipher? hs.cipher_id with
          | none => Q (0#32, ()) m
          | some c =>
            hs.hash_len = BitVec.ofNat 8 c.hash.digestLen ∧
            hs.key_len = BitVec.ofNat 8 c.keyLen ∧
            ∃ (meth : SSL_PROTOCOL_METHOD) (R_ro : Mem 64 → Prop),
              (Eq (meth.At hs.method) ⋆ R_ro) ro.mem ∧
              let oldSec := (c0ArrBytes (if isRead ≠ 0#32 then hs.read_traffic_secret
                else hs.write_traffic_secret)).take c.hash.digestLen
              let nextSec := Spec.rotateTrafficSecret c.hash oldSec
              let keys := Tls13.deriveTrafficKeys c nextSec
              ∀ (ok : BitVec 32) (actx' : SSL_AEAD_CTX) (m' : Mem 64),
                (ok = 0#32 ∨ (ok = 1#32 ∧ actx'.cipher_id = hs.cipher_id ∧
                  actx'.version = 0x0304#16 ∧ actx'.secret_len = hs.key_len ∧
                  actx'.fixed_nonce_len = 12#8 ∧ actx'.variable_nonce_len = 8#8 ∧
                  actx'.xor_fixed_nonce = 1#8 ∧ actx'.seq = 0#64 ∧
                  c0ArrBytes actx'.fixed_nonce = keys.iv)) →
                let hs1 := if isRead ≠ 0#32 then
                    (hs.set_read_traffic_secret
                      (c0ArrSetPrefix hs.read_traffic_secret nextSec)).set_read_aead actx'
                  else
                    (hs.set_write_traffic_secret
                      (c0ArrSetPrefix hs.write_traffic_secret nextSec)).set_write_aead actx'
                let hs' := if isRead ≠ 0#32 then
                    if ok = 0#32 then hs1.set_read_traffic_secret (c0ArrZero 48)
                    else hs1.set_key_update_count (hs1.key_update_count + 1#32)
                  else
                    if ok = 0#32 then hs1.set_write_traffic_secret (c0ArrZero 48)
                    else hs1
                (Eq (hs'.At hsPtr) ⋆ region 0#64 1 ⋆ R) m' →
                Q (ok, ()) m'

private theorem c0ArrSetPrefix_idem_take {n : Nat} (arr : C0Arr (BitVec 8) n) (bs : List UInt8)
    (h : bs.length ≤ n) :
    c0ArrSetPrefix (c0ArrSetPrefix arr bs) bs = c0ArrSetPrefix arr bs := by
  have h1 : (c0ArrBytes (c0ArrSetPrefix arr bs)).drop bs.length = (c0ArrBytes arr).drop bs.length :=
    by rw [c0ArrBytes_setPrefix arr bs h, List.drop_left' rfl]
  change c0ArrOfBytes n (bs ++ (c0ArrBytes (c0ArrSetPrefix arr bs)).drop bs.length) =
    c0ArrOfBytes n (bs ++ (c0ArrBytes arr).drop bs.length)
  rw [h1]

private theorem rotate_ku_match_spec (c : Tls13Cipher) (hs : SSL_HANDSHAKE)
    (hlt : hs.key_update_count.toNat < 32) :
    let nextSec := Spec.rotateTrafficSecret c.hash
      ((c0ArrBytes hs.read_traffic_secret).take c.hash.digestLen)
    Spec.ksRotateTrafficKey (hsToKsState c hs) true hs.key_update_count.toNat =
      some ({ hsToKsState c hs with readTrafficSecret := nextSec },
        hs.key_update_count.toNat + 1) := by
  have hge : ¬ (hs.key_update_count.toNat ≥ Spec.tls13MaxKeyUpdates) := by
    dsimp only [Spec.tls13MaxKeyUpdates]; omega
  simp [Spec.ksRotateTrafficKey, hge, hsToKsState]

/-- Step `bssl_hs_expand_empty` + `bssl_memcpy_u8` + `bssl_memzero_u8(&next_sec[0], 48)` for
`bssl_tls13_rotate_traffic_key`, yielding `m3`, `hdisj3`, and `hm3_cb`. -/
private theorem rot_after_expand_disj {ro : RoState} {hs hs0 : SSL_HANDSHAKE}
    {hsPtr p_ns : BitVec 64} {R : Mem 64 → Prop} {m m_rest m3 : Mem 64}
    (hdisj : m.inter ro.mem = ∅) (hm_hs : (Eq (hs.At hsPtr) ⋆ Eq m_rest) m)
    (hm_rest : (region 0#64 1 ⋆ R) m_rest)
    (hns_ro : ∀ ma, region p_ns 48 ma → ma.inter ro.mem = ∅)
    (hreg3 : (region p_ns 48 ⋆ (Eq (hs0.At hsPtr) ⋆ Eq m_rest)) m3) :
    m3.inter ro.mem = ∅ ∧ (Eq (hs0.At hsPtr) ⋆ region 0#64 1 ⋆ (R ⋆ region p_ns 48)) m3 := by
  refine ⟨?_, ?_⟩
  · obtain ⟨m_ns, m_h3, hu3, _, hns3, hh3⟩ := sep_iff.mp hreg3
    have hh3_d := hs_replace_disj_ro hdisj hm_hs hh3
    exact mem_inter_empty_iff.mpr fun k hk => by
      rw [← hu3] at hk
      rcases ExtHashMap.mem_union_iff.mp hk with h1 | h2
      · exact mem_inter_empty_iff.mp (hns_ro m_ns hns3) k h1
      · exact mem_inter_empty_iff.mp hh3_d k h2
  · have h1 := sep_mono_r (fun _ heq => heq ▸ hm_rest)
      (by fperm hreg3 : ((region p_ns 48 ⋆ Eq (hs0.At hsPtr)) ⋆ Eq m_rest) m3)
    fperm h1

private theorem rot_ns_split {c : Tls13Cipher} {p_ns : BitVec 64} {P : Mem 64 → Prop} {m : Mem 64}
    (h : (region p_ns 48 ⋆ P) m) :
    (region p_ns c.hash.digestLen ⋆
      (region (p_ns + BitVec.ofNat 64 c.hash.digestLen) (48 - c.hash.digestLen) ⋆ P)) m := by
  have hle : c.hash.digestLen ≤ 48 := by cases c.hash <;> decide
  have h48 : (48 : Nat) = c.hash.digestLen + (48 - c.hash.digestLen) := by omega
  rw [h48, sep_region_split_eq (by omega)] at h; fperm h

private theorem rot_ns_merge {c : Tls13Cipher} {p_ns : BitVec 64} {bs : List UInt8}
    {P : Mem 64 → Prop} {m : Mem 64} (hbsL : bs.length = c.hash.digestLen)
    (h : (Eq (bs.At p_ns) ⋆
      (region (p_ns + BitVec.ofNat 64 c.hash.digestLen) (48 - c.hash.digestLen) ⋆ P)) m) :
    (region p_ns 48 ⋆ P) m := by
  have hle : c.hash.digestLen ≤ 48 := by cases c.hash <;> decide
  have h48 : (48 : Nat) = c.hash.digestLen + (48 - c.hash.digestLen) := by omega
  have h1 := bytes_At_to_region hbsL h
  have hsp0 := sep_region_split_eq (a := p_ns) (n1 := c.hash.digestLen)
    (n2 := 48 - c.hash.digestLen) (by omega)
  rw [← h48] at hsp0; rw [hsp0]; fperm h1

private theorem bssl_rot_expand_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {c : Tls13Cipher} {hs : SSL_HANDSHAKE}
    {hsPtr p_ns p_lbl a_ns a_sec hlenBv : BitVec 64} {off : Nat} {arr : C0Arr (BitVec 8) 48}
    {m m_rest m_z : Mem 64} {k : Tup Val [i32] → Expr Val Cont rs}
    (hExpand : Γ.Has "bssl_hs_expand_empty" (bsslHsExpandEmptySpec ro))
    (hcid : cipherIdToCipher? hs.cipher_id = some c)
    (hhl_to : hlenBv.toNat = c.hash.digestLen) (hhl_le : c.hash.digestLen ≤ 48)
    (hfit : off + 48 ≤ 2752) (hslice : (hs.toBytes.drop off).take 48 = c0ArrBytes arr)
    (ha_ns : a_ns = p_ns) (ha_sec : a_sec = hsPtr + BitVec.ofNat 64 off)
    (hoff_nz : hsPtr + BitVec.ofNat 64 off ≠ 0#64) (hns_nz : p_ns ≠ 0#64) (hnz_lbl : p_lbl ≠ 0#64)
    (hdisj : m.inter ro.mem = ∅) (hdisj_z : m_z.inter ro.mem = ∅)
    (hm_hs : (Eq (hs.At hsPtr) ⋆ Eq m_rest) m) (hreg_ns : (region p_ns 48 ⋆ Eq m) m_z)
    (hro_lbl : (Eq (Spec.labelTrafficUpd.At p_lbl) ⋆ (fun _ => True)) ro.mem)
    (hns_ro : ∀ ma, region p_ns 48 ma → ma.inter ro.mem = ∅) {nextSec : List UInt8}
    (hnext_eq : nextSec = Spec.rotateTrafficSecret c.hash ((c0ArrBytes arr).take c.hash.digestLen))
    (hk : ∀ m1, (Eq (hs.At hsPtr) ⋆ (Eq m_rest ⋆ Eq (nextSec.At p_ns) ⋆
      region (p_ns + BitVec.ofNat 64 c.hash.digestLen) (48 - c.hash.digestLen))) m1 →
      wpRoInd ro Γ Ψ Q X (k (1#32, ())) m1) :
    wpRoInd ro Γ Ψ Q X (.call (as := [i16, i64, i64, i64, i64, i64]) (bs := [i32])
      "bssl_hs_expand_empty" (Arg.var hs.cipher_id, Arg.var a_ns, Arg.var hlenBv, Arg.var a_sec,
        Arg.var p_lbl, Arg.imm 11#64, ()) k) m_z := by
  have hrOld := roReadable_sep_extend
    (hs_roReadable_prefix48 (k := c.hash.digestLen) hdisj hfit hslice hm_hs) (by fperm hreg_ns)
    hns_ro
  refine FC.Head.head_wpRoInd_call rfl (hExpand _ _ _ _ ?_)
  dsimp only [bsslHsExpandEmptySpec, vals, Arg.val]; rw [hcid]; dsimp only
  refine ⟨(c0ArrBytes arr).take c.hash.digestLen, Spec.labelTrafficUpd, _,
    List.length_take_of_le (by rw [c0ArrBytes_length]; exact hhl_le), by decide,
    by rw [ha_ns, hhl_to]; exact rot_ns_split hreg_ns, by rw [ha_sec]; exact hrOld,
    roReadable_of_ro hdisj_z hro_lbl, ?_⟩
  rw [ite_eq_left ⟨by rw [hhl_to]; cases c.hash <;> decide, by decide,
    Or.inr (by rw [ha_ns]; exact hns_nz), by rw [ha_sec]; exact hoff_nz, Or.inr hnz_lbl⟩]
  intro m1 hm1; rw [ha_ns, hhl_to] at hm1
  change (Eq ((Spec.rotateTrafficSecret c.hash
    ((c0ArrBytes arr).take c.hash.digestLen)).At p_ns) ⋆ _) m1 at hm1
  rw [← hnext_eq] at hm1
  have hm1_hs := sep_mono (fun _ heq => heq ▸ hm_hs) (by fperm hm1 : (Eq m ⋆
    (Eq (nextSec.At p_ns) ⋆ region (p_ns + BitVec.ofNat 64 c.hash.digestLen)
      (48 - c.hash.digestLen))) m1)
  exact hk m1 (by fperm hm1_hs)
private theorem bssl_rot_copy_wipe_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {c : Tls13Cipher} {hs hs0 : SSL_HANDSHAKE}
    {hsPtr p_ns p_ns' a_dst a_src hlenBv : BitVec 64} {off : Nat} {arr : C0Arr (BitVec 8) 48}
    {nextSec : List UInt8} {R : Mem 64 → Prop} {m m_rest m1 : Mem 64}
    {k : Tup Val [] → Expr Val Cont rs}
    (hMemcpy : Γ.Has "bssl_memcpy_u8" bsslMemcpyU8FlexSpec)
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hhl_to : hlenBv.toNat = c.hash.digestLen) (hhl_le : c.hash.digestLen ≤ 48)
    (hnextL : nextSec.length = c.hash.digestLen) (hfit : off + 48 ≤ 2752)
    (hslice : (hs.toBytes.drop off).take 48 = c0ArrBytes arr)
    (hset : hs.toBytes.take off ++ c0ArrBytes (c0ArrSetPrefix arr nextSec) ++
      hs.toBytes.drop (off + 48) = hs0.toBytes)
    (ha_dst : a_dst = hsPtr + BitVec.ofNat 64 off) (ha_src : a_src = p_ns) (hp : p_ns = p_ns')
    (hdisj : m.inter ro.mem = ∅) (hm_hs : (Eq (hs.At hsPtr) ⋆ Eq m_rest) m)
    (hm_rest : (region 0#64 1 ⋆ R) m_rest)
    (hns_ro : ∀ ma, region p_ns 48 ma → ma.inter ro.mem = ∅)
    (hm1_hs : (Eq (hs.At hsPtr) ⋆ (Eq m_rest ⋆ Eq (nextSec.At p_ns) ⋆
      region (p_ns + BitVec.ofNat 64 c.hash.digestLen) (48 - c.hash.digestLen))) m1)
    (hk : ∀ m3, m3.inter ro.mem = ∅ →
      (Eq (hs0.At hsPtr) ⋆ region 0#64 1 ⋆ (R ⋆ region p_ns 48)) m3 →
      wpRoInd ro Γ Ψ Q X (k ()) m3) :
    wpRoInd ro Γ Ψ Q X
      (.call (as := [i64, i64, i64]) (bs := []) "bssl_memcpy_u8"
        (Arg.var a_dst, Arg.var a_src, Arg.var hlenBv, ()) fun _ =>
        .let_ { sig := [i32], code := OpCode.sext 32 64, args := (Arg.imm 0#32, ()) } fun s =>
        .let_ { sig := [i64, i64], code := OpCode.add i64,
                args := (Arg.var p_ns', Arg.var s.fst, ()) } fun a =>
        .call (as := [i64, i64]) (bs := []) "bssl_memzero_u8"
          (Arg.var a.fst, Arg.imm 48#64, ()) k) m1 := by
  have hfoc := hs_focus_prefix48 (k := c.hash.digestLen) hhl_le hfit hslice hm1_hs
  refine FC.Head.head_wpRoInd_call rfl (hMemcpy _ _ _ _ ?_)
  dsimp only [bsslMemcpyU8FlexSpec, bsslMemcpyU8Spec, vals, Arg.val]; left
  refine ⟨nextSec, _, by rw [hnextL, hhl_to],
    by rw [ha_dst, ha_src, hhl_to]; fperm [hsFieldFrame] hfoc, fun m2 hm2 => ?_⟩
  rw [ha_dst, ha_src] at hm2
  have hrep2 := hs_repack_prefix48 (hs' := hs0)
    (R := Eq m_rest ⋆ Eq (nextSec.At p_ns) ⋆
      region (p_ns + BitVec.ofNat 64 c.hash.digestLen) (48 - c.hash.digestLen))
    hnextL hhl_le hfit hset (by fperm [hsFieldFrame] hm2)
  refine FC.Head.head_wpRoInd_let ?_
  dsimp only [Op.wp, OpCode.wp, op1, vals, Arg.val, lift1, i32, i64]
  refine FC.Head.head_wpRoInd_let ?_; dsimp only [Op.wp, OpCode.wp, op2, vals, Arg.val, lift2, i64]
  refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
  dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
  refine ⟨_, by rw [bv64_signExtend_zero, BitVec.add_zero, ← hp]
                exact rot_ns_merge hnextL (by fperm hrep2), fun m3 hm3 => ?_⟩
  rw [bv64_signExtend_zero, BitVec.add_zero, ← hp] at hm3
  obtain ⟨hdisj3, hm3_cb⟩ := rot_after_expand_disj hdisj hm_hs hm_rest hns_ro
    (bytes_At_to_region (n := 48) List.length_replicate hm3)
  exact hk m3 hdisj3 hm3_cb
private theorem rot_stack1_setup {ro : RoState} {hs : SSL_HANDSHAKE} {hsPtr p_ns : BitVec 64}
    {m m_rest m_z : Mem 64} (hm0 : (0#64 : BitVec 64) ∈ m)
    (hm_hs : (Eq (hs.At hsPtr) ⋆ Eq m_rest) m) (hreg_ns : (region p_ns 48 ⋆ Eq m) m_z)
    (hdisj_z : m_z.inter ro.mem = ∅) :
    p_ns ≠ 0#64 ∧ (∀ ma, region p_ns 48 ma → ma.inter ro.mem = ∅) ∧
      (Eq (hs.At hsPtr) ⋆ Eq m_rest ⋆ region p_ns 48) m_z :=
  ⟨region_ne_null_of_mem0 hm0 (by decide) hreg_ns, region_inter_ro_of_mem_disj hdisj_z hreg_ns,
   by have := sep_mono (fun _ heq => heq ▸ hm_hs) (by fperm hreg_ns : (Eq m ⋆ region p_ns 48) m_z)
      fperm this⟩
private theorem rot_fail_wipe_sec_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {hs1 hs2 : SSL_HANDSHAKE} {hsPtr p_ns a1 : BitVec 64} {off : Nat}
    {arr : C0Arr (BitVec 8) 48} {R : Mem 64 → Prop} {m4 : Mem 64}
    {k : Tup Val [] → Expr Val Cont rs}
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) (hfit : off + 48 ≤ 2752)
    (hslice : (hs1.toBytes.drop off).take 48 = c0ArrBytes arr)
    (hset : hs1.toBytes.take off ++ c0ArrBytes (c0ArrZero 48) ++
      hs1.toBytes.drop (off + 48) = hs2.toBytes)
    (ha1 : a1 = hsPtr + BitVec.ofNat 64 off)
    (hm4 : (Eq (hs1.At hsPtr) ⋆ region 0#64 1 ⋆ (R ⋆ region p_ns 48)) m4)
    (hk : ∀ mf m5, (Eq mf ⋆ region p_ns 48) m5 → (Eq (hs2.At hsPtr) ⋆ region 0#64 1 ⋆ R) mf →
      wpRoInd ro Γ Ψ Q X (k ()) m5) :
    wpRoInd ro Γ Ψ Q X
      (.call (as := [i64, i64]) (bs := []) "bssl_memzero_u8" (Arg.var a1, Arg.imm 48#64, ()) k)
      m4 := by
  have hfoc := hs_focus_field (off := off) (n := 48) hfit hslice (by fperm hm4)
  refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
  dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
  refine ⟨_, by rw [ha1]; exact bytes_At_to_region (n := 48) (c0ArrBytes_length _) hfoc,
    fun m5 hm5 => ?_⟩
  rw [ha1, show (48#64 : BitVec 64).toNat = 48 from rfl, ← c0ArrBytes_zero 48] at hm5
  have hrep5 := hs_repack_field (hs' := hs2) (c0ArrBytes_length _) hfit hset hm5
  obtain ⟨mf, hmf, hRes⟩ := pop_stack_1 (by fperm hrep5 : (region p_ns 48 ⋆ _) m5)
  exact hk mf m5 hmf (by fperm hRes)
private theorem rot_none_wipe_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {p_ns a1 : BitVec 64} {m m_z : Mem 64}
    {k : Tup Val [] → Expr Val Cont rs}
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) (ha1 : a1 = p_ns)
    (hreg_ns : (region p_ns 48 ⋆ Eq m) m_z)
    (hk : ∀ mf mw, (Eq mf ⋆ region p_ns 48) mw → mf = m → wpRoInd ro Γ Ψ Q X (k ()) mw) :
    wpRoInd ro Γ Ψ Q X
      (.call (as := [i64, i64]) (bs := []) "bssl_memzero_u8" (Arg.var a1, Arg.imm 48#64, ()) k)
      m_z := by
  refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
  dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
  refine ⟨Eq m, by rw [ha1]; exact hreg_ns, fun mw hmw => ?_⟩; rw [ha1] at hmw
  obtain ⟨mf, hmf, hRes⟩ := pop_stack_1 (bytes_At_to_region (n := 48) List.length_replicate hmw)
  exact hk mf mw hmf hRes.symm
private theorem rot_load_method_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {hs0 : SSL_HANDSHAKE} {meth : SSL_PROTOCOL_METHOD}
    {hsPtr mp fnPtr : BitVec 64} {off : Nat} {R_ro R_m : Mem 64 → Prop} {m3 : Mem 64}
    {k : Val i64 → Expr Val Cont rs}
    (hm_eq : hs0.method = mp) (hdisj3 : m3.inter ro.mem = ∅) (hfit : off + 8 ≤ 40)
    (hslice : (meth.toBytes.drop off).take 8 = Int.toBytes 8 fnPtr.toInt)
    (hm3 : (Eq (hs0.At hsPtr) ⋆ region 0#64 1 ⋆ R_m) m3)
    (hmeth_ro : (Eq (meth.At mp) ⋆ R_ro) ro.mem) (hk : wpRoInd ro Γ Ψ Q X (k fnPtr) m3) :
    wpRoInd ro Γ Ψ Q X
      (.let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var hsPtr, Arg.imm 32#64, ()) } fun p1 =>
       .load i64 (Arg.var p1.fst) fun mpv =>
       .let_ { sig := [i64, i64], code := OpCode.add i64,
               args := (Arg.var mpv, Arg.imm (BitVec.ofNat 64 off), ()) } fun p2 =>
       .load i64 (Arg.var p2.fst) k) m3 := by
  have hld_m : loadVal (roLoadMem ro.mem m3) i64 (hsPtr + 32#64) = some mp :=
    hm_eq ▸ loadVal_bits_mem_off ro hsPtr hs0.toBytes 2752 32 64 hs0.method _ m3
      (SSL_HANDSHAKE.toBytes_length hs0) (by decide) (by decide)
      (SSL_HANDSHAKE.slice_method hs0) (by fperm hm3)
  have hld_fn := roMethodField_load ro mp fnPtr meth.toBytes 40 off R_ro m3 hdisj3
    (SSL_PROTOCOL_METHOD.toBytes_length meth) hfit (by decide) hslice hmeth_ro
  rw [bv64_ofInt_eq_ofNat (by omega)] at hld_fn
  refine FC.Head.head_wpRoInd_let ?_; dsimp only [Op.wp, OpCode.wp, op2, vals, Arg.val, lift2, i64]
  refine FC.Head.head_wpRoInd_load rfl hld_m (FC.Head.head_wpRoInd_let ?_)
  dsimp only [Op.wp, OpCode.wp, op2, vals, Arg.val, lift2, i64]
  exact FC.Head.head_wpRoInd_load rfl hld_fn hk

set_option maxHeartbeats 400000 in
/-- `bssl_tls13_rotate_traffic_key` enforces `key_update_count < 32` and increments ONLY for
`is_read ≠ 0` (matching `Spec.ksRotateTrafficKey`), ratchets `{read,write}_traffic_secret` via
`Spec.rotateTrafficSecret` (`"traffic upd"`), wipes stack `next_sec[48]`, and dispatches
`.callInd hs->method->set_{read,write}_state`. -/
public theorem bssl_tls13_rotate_traffic_key_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hRo : KeyScheduleRo ro)
    (hExpand : Γ.Has "bssl_hs_expand_empty" (bsslHsExpandEmptySpec ro))
    (hMemcpy : Γ.Has "bssl_memcpy_u8" bsslMemcpyU8FlexSpec)
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hSetRead : ∀ (meth : SSL_PROTOCOL_METHOD) (mp : BitVec 64) (R_ro : Mem 64 → Prop),
      (Eq (meth.At mp) ⋆ R_ro) ro.mem →
      CodeHas Ψ meth.set_read_state (bsslTls13SetReadStateSpec ro))
    (hSetWrite : ∀ (meth : SSL_PROTOCOL_METHOD) (mp : BitVec 64) (R_ro : Mem 64 → Prop),
      (Eq (meth.At mp) ⋆ R_ro) ro.mem →
      CodeHas Ψ meth.set_write_state (bsslTls13SetWriteStateSpec ro)) :
    ∀ a m Q X, bsslTls13RotateTrafficKeySpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_rotate_traffic_key_body a m Q X := by
  rintro ⟨hsPtr, isRead, ⟨⟩⟩ m Q X hspec
  dsimp only [bsslTls13RotateTrafficKeySpec] at hspec
  unfold Func.wpRoInd bssl_tls13_rotate_traffic_key_body
  by_cases hnull : hsPtr = 0#64
  · subst hnull; rw [ite_eq_left rfl] at hspec; sym => fsteps
  rw [ite_eq_right hnull] at hspec
  rcases hspec with ⟨hs, R, hdisj, hm, hmeth_ite⟩
  by_cases hmeth0 : hs.method = 0#64
  · rw [ite_eq_left hmeth0] at hmeth_ite; sym => fsteps
  rw [ite_eq_right hmeth0] at hmeth_ite
  by_cases hcap : isRead ≠ 0#32 ∧ 32 ≤ hs.key_update_count.toNat
  · rw [ite_eq_left hcap] at hmeth_ite
    have hrd : isRead ≠ 0#32 := hcap.1
    have hge : ¬ (hs.key_update_count < 32#32) := by rw [BitVec.lt_def]; exact Nat.not_lt.mpr hcap.2
    sym => fsteps
  rw [ite_eq_right hcap] at hmeth_ite
  have hku_ok : isRead = 0#32 ∨ hs.key_update_count < 32#32 := by
    by_cases hrd : isRead = 0#32
    · exact Or.inl hrd
    · refine Or.inr (by rw [BitVec.lt_def]; exact Classical.byContradiction (fun h =>
        hcap ⟨hrd, Nat.le_of_not_lt h⟩))
  by_cases hbad_hl : hs.hash_len ≠ 32#8 ∧ hs.hash_len ≠ 48#8
  · rw [ite_eq_left hbad_hl] at hmeth_ite
    have h32 : BitVec.setWidth 64 hs.hash_len ≠ 32#64 := fun h => hbad_hl.1 (by
      have := congrArg (BitVec.setWidth 8) h; simpa using this)
    have h48 : BitVec.setWidth 64 hs.hash_len ≠ 48#64 := fun h => hbad_hl.2 (by
      have := congrArg (BitVec.setWidth 8) h; simpa using this)
    rcases hku_ok with hwr | hlt
    · subst hwr; sym => fsteps
    · by_cases hrd : isRead = 0#32
      · subst hrd; sym => fsteps
      · sym => fsteps
  rw [ite_eq_right hbad_hl] at hmeth_ite
  have hhl_ok : hs.hash_len = 32#8 ∨ hs.hash_len = 48#8 := by
    by_cases h32 : hs.hash_len = 32#8
    · exact Or.inl h32
    · exact Or.inr (Classical.byContradiction fun h48 => hbad_hl ⟨h32, h48⟩)
  have hm0 : (0#64 : BitVec 64) ∈ m := mem0_of_region0 (by fperm hm : (region 0#64 1 ⋆ _) m)
  have hrd_nz : hsPtr + 1896#64 ≠ 0#64 := hs_field_ne_null hm (by decide)
  have hwr_nz : hsPtr + 1944#64 ≠ 0#64 := hs_field_ne_null hm (by decide)
  have hld_meth : loadVal (roLoadMem ro.mem m) i64 (hsPtr + 32#64) = some hs.method :=
    loadVal_bits_mem_off ro hsPtr hs.toBytes 2752 32 64 hs.method _ m
      (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide)
      (SSL_HANDSHAKE.slice_method hs) (by fperm hm)
  have hld_hl : loadVal (roLoadMem ro.mem m) i8 (hsPtr + 14#64) = some hs.hash_len :=
    loadVal_bits_mem_off ro hsPtr hs.toBytes 2752 14 8 hs.hash_len _ m
      (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide)
      (SSL_HANDSHAKE.slice_hash_len hs) (by fperm hm)
  dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp, CmpOp.evalBits]
  refine ⟨fun h => absurd h (by simp [hnull]), fun _ => ⟨hs.method, hld_meth,
    fun h => absurd h (by simp [hmeth0]), fun _ => fun ⟨J1, ⟨⟩⟩ hc1 => ?_⟩⟩
  · have hJ1 : J1 () m := by
      apply hc1.1
      dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp, CmpOp.evalBits]
      refine ⟨hs.hash_len, hld_hl, fun ⟨J2, ⟨⟩⟩ hc2 => ?_⟩
      · have hJ2 : J2 () m := by
          obtain ⟨m_rest, hm_hs, hm_rest⟩ := sep_eq_rem_intro
            (by fperm hm : (Eq (hs.At hsPtr) ⋆ (region 0#64 1 ⋆ R)) m)
          obtain ⟨p_lbl, ha_lbl, hnz_lbl, hro_lbl⟩ := roHasBytes_to_ro_sep hRo.lbl_upd
            (by decide : (Spec.labelTrafficUpd ++ [0]).take Spec.labelTrafficUpd.length =
              Spec.labelTrafficUpd) (by decide)
          apply hc2.1
          by_cases hrd : isRead ≠ 0#32
          · sym =>
              fsteps; ftactic =>
                refine focus_stack1 (rs := [i32]) (Q := Q) (X := X) fun p_ns m_z hp hm_eq => ?_
                have hreg_ns : (region p_ns 48 ⋆ Eq m) m_z := by rw [hp, hm_eq]; framecalc
                have hdisj_z : m_z.inter ro.mem = ∅ := by rw [hm_eq]; assumption
                obtain ⟨hns_nz, hns_ro, hm_z_hs⟩ := rot_stack1_setup hm0 hm_hs hreg_ns hdisj_z
                sym =>
                  fsteps; ftactic =>
                    cases hcid : cipherIdToCipher? hs.cipher_id with
                    | none =>
                      rw [hcid] at hmeth_ite; dsimp only at hmeth_ite
                      refine FC.Head.head_wpRoInd_call rfl (hExpand _ _ _ _ ?_)
                      dsimp only [bsslHsExpandEmptySpec, vals, Arg.val]; rw [hcid]; dsimp only
                      sym => fsteps; ftactic =>
                        refine rot_none_wipe_wp hMemzero (by rw [add_sext0, ← hp]) hreg_ns
                          fun mf _ hmf hRes => by
                            sym => fsteps; tactic => exact ⟨mf, hp ▸ hmf, hRes ▸ hmeth_ite⟩
                    | some c =>
                      rw [hcid] at hmeth_ite; dsimp only at hmeth_ite
                      rcases hmeth_ite with ⟨hhl_c, hkl_c, meth, R_ro, hmeth_ro, hQ_post⟩
                      simp only [hrd, not_false_eq_true, ↓reduceIte] at hQ_post
                      have hhl_le : c.hash.digestLen ≤ 48 := by cases c.hash <;> decide
                      have hhl_to : (BitVec.setWidth 64 hs.hash_len).toNat = c.hash.digestLen :=
                        by rw [hhl_c, bv_zext_toNat (by decide), BitVec.toNat_ofNat]
                           cases c.hash <;> decide
                      let oldSec := (c0ArrBytes hs.read_traffic_secret).take c.hash.digestLen
                      let nextSec := Spec.rotateTrafficSecret c.hash oldSec
                      have hnextL : nextSec.length = c.hash.digestLen :=
                        Spec.rotateTrafficSecret_length _ _
                      let hs0 := hs.set_read_traffic_secret
                        (c0ArrSetPrefix hs.read_traffic_secret nextSec)
                      refine bssl_rot_expand_wp hExpand hcid hhl_to hhl_le (by decide)
                        (SSL_HANDSHAKE.slice_read_traffic_secret hs) (by rw [add_sext0, ← hp])
                        (by rw [add_sext0]; rfl) hrd_nz hns_nz hnz_lbl hdisj hdisj_z hm_hs hreg_ns
                        hro_lbl hns_ro (nextSec := nextSec) rfl fun m1 hm1_hs => ?_
                      sym => fsteps; ftactic =>
                        refine bssl_rot_copy_wipe_wp (hs0 := hs0) hMemcpy hMemzero hhl_to hhl_le
                          hnextL (by decide) (SSL_HANDSHAKE.slice_read_traffic_secret hs)
                          (SSL_HANDSHAKE.set_read_traffic_secret_toBytes hs _)
                          (by rw [add_sext0]; rfl) (by rw [add_sext0, ← hp]) hp hdisj hm_hs
                          hm_rest hns_ro hm1_hs fun m3 hdisj3 hm3_cb => ?_
                        refine rot_load_method_wp (hs0 := hs0) rfl hdisj3 (by decide)
                          (SSL_PROTOCOL_METHOD.slice_set_read_state meth) hm3_cb hmeth_ro ?_
                        sym =>
                          fsteps; ftactic =>
                                refine FC.Head.head_wpRoInd_callInd rfl rfl
                                  (hSetRead meth hs.method R_ro hmeth_ro _ _ _ _ ?_)
                                dsimp only [bsslTls13SetReadStateSpec,
                                  bsslTls13SetTrafficKeySpec, vals, Arg.val]
                                have hnot_bad : ¬ (hsPtr = 0#64 ∨ hsPtr + 1896#64 = 0#64 ∨
                                    48 < (BitVec.setWidth 64 hs.hash_len).toNat) := by
                                  rw [hhl_to]; rintro (h | h | h)
                                  · exact hnull h
                                  · exact hrd_nz h
                                  · omega
                                rw [add_sext0, show (1896 : BitVec 64) = 1896#64 from rfl,
                                  ite_eq_right hnot_bad]
                                refine ⟨hs0, R ⋆ region p_ns 48, hdisj3, hm3_cb, ?_⟩
                                have hkl_ok : ¬ (hs0.key_len ≠ 16#8 ∧ hs0.key_len ≠ 32#8) := by
                                  have hkl0 : hs0.key_len = hs.key_len := rfl
                                  rw [hkl0, hkl_c]; cases c <;> decide
                                have hcid0 : cipherIdToCipher? hs0.cipher_id = some c := by
                                  simpa [hs0, SSL_HANDSHAKE.set_read_traffic_secret] using hcid
                                rw [ite_eq_right hkl_ok, hcid0]
                                dsimp only
                                have hloc_self : SetTrafficKeySec hs0 hsPtr (hsPtr + 1896#64)
                                    1896 c.hash.digestLen (R ⋆ region p_ns 48) nextSec := by
                                  refine Or.inr ⟨1896, by decide, by decide, rfl, ?_, Or.inl rfl⟩
                                  rw [← Nat.min_eq_left hhl_le, ← List.take_take,
                                    SSL_HANDSHAKE.slice_read_traffic_secret hs0]
                                  dsimp only [hs0, SSL_HANDSHAKE.set_read_traffic_secret]
                                  rw [← hnextL]
                                  exact (c0ArrBytes_setPrefix_take _ _ (by omega)).symm
                                refine ⟨hkl_c, hhl_to, nextSec, hnextL,
                                  by simpa using hloc_self, fun ok actx' m4 hok_p hm4 => ?_⟩
                                simp only [ite_eq_left (by decide : (1#32 : BitVec 32) ≠ 0#32)]
                                  at hm4
                                by_cases hok0 : ok = 0#32
                                · subst hok0; simp only [↓reduceIte] at hm4
                                  let hs1 := hs0.set_read_aead actx'
                                  sym => fsteps; ftactic =>
                                    refine rot_fail_wipe_sec_wp
                                      (hs2 := hs1.set_read_traffic_secret (c0ArrZero 48))
                                      hMemzero (by decide)
                                      (SSL_HANDSHAKE.slice_read_traffic_secret hs1)
                                      (SSL_HANDSHAKE.set_read_traffic_secret_toBytes _ _)
                                      (by rw [add_sext0]) hm4 fun mf _ hmf hRes => by
                                        sym => fsteps; tactic =>
                                          refine ⟨mf, hp ▸ hmf, ?_⟩
                                          have hq := hQ_post 0#32 actx' mf hok_p
                                          simp only [↓reduceIte] at hq; exact hq (by fperm hRes)
                                · simp only [hok0, ↓reduceIte] at hm4
                                  have hidem : (hs0.set_read_aead actx').set_read_traffic_secret
                                      (c0ArrSetPrefix
                                        (hs0.set_read_aead actx').read_traffic_secret
                                        nextSec) = hs0.set_read_aead actx' := by
                                    dsimp only [hs0, SSL_HANDSHAKE.set_read_aead,
                                      SSL_HANDSHAKE.set_read_traffic_secret]
                                    rw [c0ArrSetPrefix_idem_take _ _ (by omega)]
                                  rw [hidem] at hm4
                                  let hs1 := hs0.set_read_aead actx'
                                  sym =>
                                    fsteps; ftactic =>
                                      refine focus_pop_mem fun m_ku hm_ku_eq => ?_
                                      have hku_m : (Eq ((hs1.set_key_update_count
                                          (hs1.key_update_count + 1#32)).At hsPtr) ⋆
                                          region 0#64 1 ⋆ (R ⋆ region p_ns 48)) m_ku := by
                                        rw [hm_ku_eq, show hs1.key_update_count =
                                          hs.key_update_count from rfl]
                                        dsimp only [hs1]; framecalc
                                      obtain ⟨mf, hmf, hRes⟩ :=
                                        pop_stack_1 (by fperm hku_m : (region p_ns 48 ⋆ _) m_ku)
                                      refine ⟨mf, hp ▸ hmf, ?_⟩
                                      have hq := hQ_post ok actx' mf hok_p
                                      simp only [hok0, ↓reduceIte] at hq; exact hq (by fperm hRes)
          · have hwr : isRead = 0#32 := Classical.byContradiction fun h => hrd h
            subst hwr
            sym =>
              fsteps; ftactic =>
                refine focus_stack1 (rs := [i32]) (Q := Q) (X := X) fun p_ns m_z hp hm_eq => ?_
                have hreg_ns : (region p_ns 48 ⋆ Eq m) m_z := by rw [hp, hm_eq]; framecalc
                have hdisj_z : m_z.inter ro.mem = ∅ := by rw [hm_eq]; assumption
                obtain ⟨hns_nz, hns_ro, hm_z_hs⟩ := rot_stack1_setup hm0 hm_hs hreg_ns hdisj_z
                sym =>
                  fsteps; ftactic =>
                    cases hcid : cipherIdToCipher? hs.cipher_id with
                    | none =>
                      rw [hcid] at hmeth_ite; dsimp only at hmeth_ite
                      refine FC.Head.head_wpRoInd_call rfl (hExpand _ _ _ _ ?_)
                      dsimp only [bsslHsExpandEmptySpec, vals, Arg.val]; rw [hcid]; dsimp only
                      sym => fsteps; ftactic =>
                        refine rot_none_wipe_wp hMemzero (by rw [add_sext0, ← hp]) hreg_ns
                          fun mf _ hmf hRes => by
                            sym => fsteps; tactic => exact ⟨mf, hp ▸ hmf, hRes ▸ hmeth_ite⟩
                    | some c =>
                      rw [hcid] at hmeth_ite; dsimp only at hmeth_ite
                      rcases hmeth_ite with ⟨hhl_c, hkl_c, meth, R_ro, hmeth_ro, hQ_post⟩
                      simp only [not_true_eq_false, ↓reduceIte] at hQ_post
                      have hhl_le : c.hash.digestLen ≤ 48 := by cases c.hash <;> decide
                      have hhl_to : (BitVec.setWidth 64 hs.hash_len).toNat = c.hash.digestLen :=
                        by rw [hhl_c, bv_zext_toNat (by decide), BitVec.toNat_ofNat]
                           cases c.hash <;> decide
                      let oldSec := (c0ArrBytes hs.write_traffic_secret).take c.hash.digestLen
                      let nextSec := Spec.rotateTrafficSecret c.hash oldSec
                      have hnextL : nextSec.length = c.hash.digestLen :=
                        Spec.rotateTrafficSecret_length _ _
                      let hs0 := hs.set_write_traffic_secret
                        (c0ArrSetPrefix hs.write_traffic_secret nextSec)
                      refine bssl_rot_expand_wp hExpand hcid hhl_to hhl_le (by decide)
                        (SSL_HANDSHAKE.slice_write_traffic_secret hs) (by rw [add_sext0, ← hp])
                        (by rw [add_sext0]; rfl) hwr_nz hns_nz hnz_lbl hdisj hdisj_z hm_hs hreg_ns
                        hro_lbl hns_ro (nextSec := nextSec) rfl fun m1 hm1_hs => ?_
                      sym => fsteps; ftactic =>
                        refine bssl_rot_copy_wipe_wp (hs0 := hs0) hMemcpy hMemzero hhl_to hhl_le
                          hnextL (by decide) (SSL_HANDSHAKE.slice_write_traffic_secret hs)
                          (SSL_HANDSHAKE.set_write_traffic_secret_toBytes hs _)
                          (by rw [add_sext0]; rfl) (by rw [add_sext0, ← hp]) hp hdisj hm_hs
                          hm_rest hns_ro hm1_hs fun m3 hdisj3 hm3_cb => ?_
                        refine rot_load_method_wp (hs0 := hs0) rfl hdisj3 (by decide)
                          (SSL_PROTOCOL_METHOD.slice_set_write_state meth) hm3_cb hmeth_ro ?_
                        sym =>
                          fsteps; ftactic =>
                                refine FC.Head.head_wpRoInd_callInd rfl rfl
                                  (hSetWrite meth hs.method R_ro hmeth_ro _ _ _ _ ?_)
                                dsimp only [bsslTls13SetWriteStateSpec,
                                  bsslTls13SetTrafficKeySpec, vals, Arg.val]
                                have hnot_bad : ¬ (hsPtr = 0#64 ∨ hsPtr + 1944#64 = 0#64 ∨
                                    48 < (BitVec.setWidth 64 hs.hash_len).toNat) := by
                                  rw [hhl_to]; rintro (h | h | h)
                                  · exact hnull h
                                  · exact hwr_nz h
                                  · omega
                                rw [add_sext0, show (1944 : BitVec 64) = 1944#64 from rfl,
                                  ite_eq_right hnot_bad]
                                refine ⟨hs0, R ⋆ region p_ns 48, hdisj3, hm3_cb, ?_⟩
                                have hkl_ok : ¬ (hs0.key_len ≠ 16#8 ∧ hs0.key_len ≠ 32#8) := by
                                  have hkl0 : hs0.key_len = hs.key_len := rfl
                                  rw [hkl0, hkl_c]; cases c <;> decide
                                have hcid0 : cipherIdToCipher? hs0.cipher_id = some c := by
                                  simpa [hs0, SSL_HANDSHAKE.set_write_traffic_secret] using hcid
                                rw [ite_eq_right hkl_ok, hcid0]
                                dsimp only
                                have hloc_self : SetTrafficKeySec hs0 hsPtr (hsPtr + 1944#64)
                                    1944 c.hash.digestLen (R ⋆ region p_ns 48) nextSec := by
                                  refine Or.inr ⟨1944, by decide, by decide, rfl, ?_, Or.inl rfl⟩
                                  rw [← Nat.min_eq_left hhl_le, ← List.take_take,
                                    SSL_HANDSHAKE.slice_write_traffic_secret hs0]
                                  dsimp only [hs0, SSL_HANDSHAKE.set_write_traffic_secret]
                                  rw [← hnextL]
                                  exact (c0ArrBytes_setPrefix_take _ _ (by omega)).symm
                                refine ⟨hkl_c, hhl_to, nextSec, hnextL,
                                  by simpa using hloc_self, fun ok actx' m4 hok_p hm4 => ?_⟩
                                simp only [ne_eq, not_true_eq_false, ↓reduceIte] at hm4
                                by_cases hok0 : ok = 0#32
                                · subst hok0; simp only [↓reduceIte] at hm4
                                  let hs1 := hs0.set_write_aead actx'
                                  sym => fsteps; ftactic =>
                                    refine rot_fail_wipe_sec_wp
                                      (hs2 := hs1.set_write_traffic_secret (c0ArrZero 48))
                                      hMemzero (by decide)
                                      (SSL_HANDSHAKE.slice_write_traffic_secret hs1)
                                      (SSL_HANDSHAKE.set_write_traffic_secret_toBytes _ _)
                                      (by rw [add_sext0]) hm4 fun mf _ hmf hRes => by
                                        sym => fsteps; tactic =>
                                          refine ⟨mf, hp ▸ hmf, ?_⟩
                                          have hq := hQ_post 0#32 actx' mf hok_p
                                          simp only [↓reduceIte] at hq; exact hq (by fperm hRes)
                                · simp only [hok0, ↓reduceIte] at hm4
                                  have hidem :
                                      (hs0.set_write_aead actx').set_write_traffic_secret
                                        (c0ArrSetPrefix
                                          (hs0.set_write_aead actx').write_traffic_secret
                                          nextSec) = hs0.set_write_aead actx' := by
                                    dsimp only [hs0, SSL_HANDSHAKE.set_write_aead,
                                      SSL_HANDSHAKE.set_write_traffic_secret]
                                    rw [c0ArrSetPrefix_idem_take _ _ (by omega)]
                                  rw [hidem] at hm4
                                  sym =>
                                    fsteps; ftactic =>
                                      obtain ⟨mf, hmf, hRes⟩ := pop_stack_1
                                        (by fperm hm4 : (region p_ns 48 ⋆ _) m4)
                                      refine ⟨mf, hp ▸ hmf, ?_⟩
                                      have hq := hQ_post ok actx' mf hok_p
                                      simp only [hok0, ↓reduceIte] at hq; exact hq (by fperm hRes)
        rcases hhl_ok with hhl_v | hhl_v
        · rw [hhl_v]; exact ⟨fun h => absurd h (by decide), fun _ => hJ2⟩
        · rw [hhl_v]
          exact ⟨fun _ => ⟨fun h => absurd h (by decide), fun _ => hJ2⟩,
            fun h => absurd h (by decide)⟩
    rcases hku_ok with hwr | hlt
    · subst hwr; exact ⟨fun h => absurd h (by decide), fun _ => hJ1⟩
    · by_cases hrd : isRead = 0#32
      · subst hrd; exact ⟨fun h => absurd h (by decide), fun _ => hJ1⟩
      · refine ⟨fun _ => ?_, fun _ => hJ1⟩
        have hld : loadVal (roLoadMem ro.mem m) i32 (hsPtr + 24#64) = some hs.key_update_count :=
          loadVal_bits_mem_off ro hsPtr hs.toBytes 2752 24 32 hs.key_update_count
            (region 0#64 1 ⋆ R) m (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide)
            (SSL_HANDSHAKE.slice_key_update_count hs) (by fperm hm)
        refine ⟨hs.key_update_count, hld, ?_⟩
        have hule_f : (32#32).ule hs.key_update_count = false := by
          simp only [BitVec.ule, decide_eq_false_iff_not]; rw [BitVec.lt_def] at hlt; omega
        exact ⟨fun h => absurd h (by simp [hule_f]), fun _ => hJ1⟩

/-! ## 3. Finished MAC (`bssl_tls13_finished_mac`) -/

/-- Spec for `bssl_tls13_finished_mac(hs, out, out_len, is_server)`: expands `"finished"` from
`server_handshake_secret` (`is_server ≠ 0`) or `client_handshake_secret` (`is_server = 0`), hashes
transcript, computes HMAC-SHA256/384 refining `Spec.ksFinishedMac` / `tls13FinishedVerifyData`,
writes `*out_len = hlen`, and wipes stack `fkey[48]`, `thash[48]`, and `ws[1200]` on all paths. -/
@[expose] public def bsslTls13FinishedMacSpec (ro : RoState) :
    Spec [i64, i64, i64, i32] [i32] :=
  fun (hsPtr, outPtr, outLenPtr, isServer, ()) m Q _ =>
    ∃ (hs : SSL_HANDSHAKE) (th? : Option (List UInt8)) (len0 : BitVec 64) (R : Mem 64 → Prop),
      m.inter ro.mem = ∅ ∧
      (Eq (hs.At hsPtr) ⋆ region outPtr hs.hash_len.toNat ⋆
        cell (t := i64) outLenPtr len0 ⋆ region 0#64 1 ⋆ R) m ∧
      match cipherIdToCipher? hs.cipher_id with
      | none => Q (0#32, ()) m
      | some c =>
        hs.hash_len = BitVec.ofNat 8 c.hash.digestLen ∧
        match th? with
        | none => Q (0#32, ()) m
        | some th =>
          th.length = c.hash.digestLen ∧
          let mac := Spec.ksFinishedMac (hsToKsState c hs) (isServer ≠ 0#32) th
          ∀ m', (Eq (hs.At hsPtr) ⋆ Eq (mac.At outPtr) ⋆
            cell (t := i64) outLenPtr (BitVec.ofNat 64 c.hash.digestLen) ⋆
            region 0#64 1 ⋆ R) m' → Q (1#32, ()) m'

/-- `bssl_tls13_finished_mac` derives the finished key (`"finished"`), hashes the transcript,
computes `hmac_sha256` / `hmac_sha384` refining `Spec.ksFinishedMac`, writes `*out_len = hlen`,
and wipes stack `fkey[48]`, `thash[48]`, and `ws[1200]` on all exit paths. -/
public theorem bssl_tls13_finished_mac_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hRo : KeyScheduleRo ro)
    (hExpand : Γ.Has "bssl_hs_expand_empty" (bsslHsExpandEmptySpec ro))
    (hGetHash : Γ.Has "bssl_transcript_get_hash" bsslTranscriptGetHashSpec)
    (hHmac256 : Γ.Has "hmac_sha256" HmacHkdf.hmacSha256Spec)
    (hHmac384 : Γ.Has "hmac_sha384" Sha384.hmacSha384Spec)
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    ∀ a m Q X, bsslTls13FinishedMacSpec ro a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_finished_mac_body a m Q X := by
  rintro ⟨hsPtr, outPtr, outLenPtr, isServer, ⟨⟩⟩ m Q X ⟨hs, th?, len0, R, hdisj, hm, hmatch⟩
  unfold Func.wpRoInd bssl_tls13_finished_mac_body
  obtain ⟨m_rest, hm_hs, hm_rest⟩ := sep_eq_rem_intro
    (by fperm hm : (Eq (hs.At hsPtr) ⋆
      (region outPtr hs.hash_len.toNat ⋆ cell (t := i64) outLenPtr len0 ⋆ region 0#64 1 ⋆ R)) m)
  have hm0 : (0#64 : BitVec 64) ∈ m := mem0_of_region0 (by fperm hm : (region 0#64 1 ⋆ _) m)
  have hshs_nz : hsPtr + 1656#64 ≠ 0#64 :=
    hs_field_ne_null (by fperm hm : (Eq (hs.At hsPtr) ⋆ region 0#64 1 ⋆ _) m) (by decide)
  have hchs_nz : hsPtr + 1608#64 ≠ 0#64 :=
    hs_field_ne_null (by fperm hm : (Eq (hs.At hsPtr) ⋆ region 0#64 1 ⋆ _) m) (by decide)
  have hld_hl : loadVal (roLoadMem ro.mem m) i8 (hsPtr + 14#64) = some hs.hash_len :=
    loadVal_bits_mem_off ro hsPtr hs.toBytes 2752 14 8 hs.hash_len _ m
      (SSL_HANDSHAKE.toBytes_length hs) (by decide) (by decide)
      (SSL_HANDSHAKE.slice_hash_len hs) hm_hs
  dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2]
  refine ⟨hs.hash_len, hld_hl, fun ⟨J, ⟨⟩⟩ hc => ?_⟩
  · refine id ?_
    · obtain ⟨p_fin, ha_fin, hnz_fin, hro_fin⟩ := roHasBytes_to_ro_sep hRo.lbl_fin
        (by decide : (Tls13.labelFinished ++ [0]).take Tls13.labelFinished.length =
          Tls13.labelFinished) (by decide)
      have hJ_for : ∀ (baseOff : Nat) (baseArr : C0Arr (BitVec 8) 48),
          baseOff + 48 ≤ 2752 →
          (hs.toBytes.drop baseOff).take 48 = c0ArrBytes baseArr →
          hsPtr + BitVec.ofNat 64 baseOff ≠ 0#64 →
          (∀ c th, cipherIdToCipher? hs.cipher_id = some c →
            Tls13.tls13FinishedVerifyData c.hash
              (Tls13.hkdfExpandLabel c.hash ((c0ArrBytes baseArr).take c.hash.digestLen)
                Tls13.labelFinished [] c.hash.digestLen) th =
            Spec.ksFinishedMac (hsToKsState c hs) (isServer ≠ 0#32) th) →
          J (hsPtr + BitVec.ofNat 64 baseOff, ()) m := by
        intro baseOff baseArr hbfit hbslice hbnz hmac_eq
        apply hc.1
        sym =>
          fsteps; ftactic =>
            refine focus_stack1 (rs := [i32]) (Q := Q) (X := X) fun p_fk m_fk hpfk hmfk_eq => ?_
            have hreg_fk : (region p_fk 48 ⋆ Eq m) m_fk := by rw [hpfk, hmfk_eq]; framecalc
            have hdisj_fk : m_fk.inter ro.mem = ∅ := by rw [hmfk_eq]; assumption
            have hfk_nz : p_fk ≠ 0#64 := region_ne_null_of_mem0 hm0 (by decide) hreg_fk
            have hfk_ro := region_inter_ro_of_mem_disj hdisj_fk hreg_fk
            have hmfk_hs : (Eq (hs.At hsPtr) ⋆ Eq m_rest ⋆ region p_fk 48) m_fk := by
              have := sep_mono (fun _ heq => heq ▸ hm_hs)
                (by fperm hreg_fk : (Eq m ⋆ region p_fk 48) m_fk)
              fperm this
            sym =>
              fsteps; ftactic =>
                cases hcid : cipherIdToCipher? hs.cipher_id with
                | none =>
                  rw [hcid] at hmatch; dsimp only at hmatch
                  refine FC.Head.head_wpRoInd_call rfl (hExpand _ _ _ _ ?_)
                  dsimp only [bsslHsExpandEmptySpec, vals, Arg.val]; rw [hcid]; dsimp only
                  sym =>
                    fsteps; ftactic =>
                      refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
                      dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
                      refine ⟨Eq m, by rw [add_sext0, ← hpfk]; exact hreg_fk, fun mw hmw => ?_⟩
                      rw [add_sext0, ← hpfk] at hmw
                      obtain ⟨mf, hmf, hRes⟩ :=
                        pop_stack_1 (bytes_At_to_region (n := 48) List.length_replicate hmw)
                      sym => fsteps; tactic => exact ⟨mf, hpfk ▸ hmf, hRes ▸ hmatch⟩
                | some c =>
                  rw [hcid] at hmatch; dsimp only at hmatch; rcases hmatch with ⟨hhl_c, hth_m⟩
                  have hhl_le : c.hash.digestLen ≤ 48 := by cases c.hash <;> decide
                  have hhl_nat : hs.hash_len.toNat = c.hash.digestLen := by
                    rw [hhl_c, BitVec.toNat_ofNat]; cases c.hash <;> decide
                  have hhl_to : (BitVec.setWidth 64 hs.hash_len).toNat = c.hash.digestLen := by
                    rw [bv_zext_toNat (by decide), hhl_nat]
                  let baseSec := (c0ArrBytes baseArr).take c.hash.digestLen
                  let fkey := Tls13.hkdfExpandLabel c.hash baseSec Tls13.labelFinished []
                    c.hash.digestLen
                  have hfkeyL : fkey.length = c.hash.digestLen :=
                    Tls13.hkdfExpandLabel_length _ _ _ _ _ (by cases c.hash <;> decide)
                  have hsp_fk : (region p_fk c.hash.digestLen ⋆
                      (region (p_fk + BitVec.ofNat 64 c.hash.digestLen) (48 - c.hash.digestLen) ⋆
                        Eq m)) m_fk := by
                    have h48 : (48 : Nat) = c.hash.digestLen + (48 - c.hash.digestLen) := by omega
                    have h1 := hreg_fk; rw [h48, sep_region_split_eq (by omega)] at h1; fperm h1
                  have hrBase := roReadable_sep_extend
                    (hs_roReadable_prefix48 (k := c.hash.digestLen) hdisj hbfit hbslice
                      (by fperm hm : (Eq (hs.At hsPtr) ⋆ _) m))
                    (by fperm hreg_fk) hfk_ro
                  have hrFin := roReadable_of_ro hdisj_fk hro_fin
                  refine FC.Head.head_wpRoInd_call rfl (hExpand _ _ _ _ ?_)
                  dsimp only [bsslHsExpandEmptySpec, vals, Arg.val]; rw [hcid]; dsimp only
                  refine ⟨baseSec, Tls13.labelFinished, _,
                    List.length_take_of_le (by rw [c0ArrBytes_length]; exact hhl_le),
                    by decide, by rw [add_sext0, ← hpfk, hhl_to]; exact hsp_fk,
                    hrBase, hrFin, ?_⟩
                  rw [ite_eq_left ⟨by rw [hhl_to]; cases c.hash <;> decide, by decide,
                    Or.inr (by rw [add_sext0, ← hpfk]; exact hfk_nz), hbnz, Or.inr hnz_fin⟩]
                  intro m1 hm1; rw [add_sext0, ← hpfk, hhl_to] at hm1
                  change (Eq (fkey.At p_fk) ⋆ _) m1 at hm1
                  have hreg1_fk : (region p_fk 48 ⋆ Eq m) m1 := by
                    have h1 := bytes_At_to_region hfkeyL hm1
                    have h48 : (48 : Nat) = c.hash.digestLen + (48 - c.hash.digestLen) := by omega
                    rw [h48, sep_region_split_eq (by omega)]; fperm h1
                  sym =>
                    fsteps; ftactic =>
                      refine focus_stack2 (rs := [i32])
                        (Q := fun r mo => ∃ mf, (Eq mf ⋆ region p_fk 48) mo ∧ Q r mf)
                        (X := fun g cs xs => X g cs xs ⋆ region p_fk 48)
                        fun p_th p_hl m_z hpth hphl hm_z_eq => ?_
                      obtain ⟨m_zt, hcell_hl0, hreg_th0⟩ :
                          ∃ m_zt, (cell (t := i64) p_hl 0#64 ⋆ Eq m_zt) m_z ∧
                            (region p_th 48 ⋆ Eq m1) m_zt :=
                        ⟨_, by rw [hphl, hm_z_eq]; framecalc, by rw [hpth]; framecalc⟩
                      have hreg_hl0 : (region p_hl 8 ⋆ Eq m_zt) m_z := cell64_to_region_8 hcell_hl0
                      have hreg_thhl : (region p_th 48 ⋆ region p_hl 8 ⋆ Eq m1) m_z := by
                        have := sep_mono_r (fun _ heq => heq ▸ hreg_th0) hreg_hl0; fperm this
                      have hmz_tr : (Eq (hs.At hsPtr) ⋆ Eq m_rest ⋆
                          Eq (fkey.At p_fk) ⋆
                          region (p_fk + BitVec.ofNat 64 c.hash.digestLen) (48 - c.hash.digestLen) ⋆
                          region p_th 48 ⋆ cell (t := i64) p_hl 0#64) m_z := by
                        have h1 : (cell (t := i64) p_hl 0#64 ⋆ region p_th 48 ⋆ Eq m1) m_z := by
                          have := sep_mono_r (fun _ heq => heq ▸ hreg_th0) hcell_hl0; fperm this
                        have h2 := sep_mono (fun _ heq => heq ▸ hm1)
                          (by fperm h1 : (Eq m1 ⋆ (region p_th 48 ⋆ cell (t := i64) p_hl 0#64)) m_z)
                        have h3 := sep_mono (fun _ heq => heq ▸ hm_hs)
                          (by fperm h2 : (Eq m ⋆ _) m_z)
                        fperm h3
                      have hfoc_tr := hs_focus_field (off := 48) (n := 248) (by decide)
                        (SSL_HANDSHAKE.slice_transcript hs) (by fperm hmz_tr)
                      refine FC.Head.head_wpRoInd_call rfl (hGetHash _ _ _ _ ?_)
                      dsimp only [bsslTranscriptGetHashSpec, vals, Arg.val]
                      refine ⟨hs.transcript, th?, 0#64, _,
                        by rw [add_sext0, ← hpth, ← hphl]; fperm [hsFieldFrame] hfoc_tr, ?_⟩
                      cases th? with
                      | none =>
                        dsimp only at hth_m ⊢
                        have hreg_all : (region p_fk 48 ⋆ (region p_th 48 ⋆
                            (region p_hl 8 ⋆ Eq m))) m_z := by
                          have := sep_mono (fun _ heq => heq ▸ hreg1_fk)
                            (by fperm hreg_thhl : (Eq m1 ⋆ (region p_th 48 ⋆ region p_hl 8)) m_z)
                          fperm this
                        sym =>
                          fsteps; ftactic =>
                            refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
                            dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
                            refine ⟨_, by rw [add_sext0, ← hpfk]; exact hreg_all,
                              fun mw1 hmw1 => ?_⟩
                            rw [add_sext0, ← hpfk] at hmw1
                            have hwk := bytes_At_to_region (n := 48) List.length_replicate hmw1
                            sym =>
                              fsteps; ftactic =>
                                refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
                                dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
                                refine ⟨_, by rw [add_sext0, ← hpth]; fperm hwk, fun mw2 hmw2 => ?_⟩
                                rw [add_sext0, ← hpth] at hmw2
                                have hwt := bytes_At_to_region (n := 48) List.length_replicate hmw2
                                obtain ⟨mf1, hmf1, hR1⟩ :=
                                  pop_stack_1 (by fperm hwt : (region p_hl 8 ⋆ _) mw2)
                                obtain ⟨mf2, hmf2, hR2⟩ :=
                                  pop_stack_1 (by fperm hR1 : (region p_th 48 ⋆ _) mf1)
                                obtain ⟨mf3, hmf3, hR3⟩ := pop_stack_1 hR2
                                sym => fsteps; ftactic =>
                                  refine ⟨mf1, hphl ▸ hmf1, ?_⟩
                                  sym => fsteps; ftactic =>
                                    refine ⟨mf2, hpth ▸ hmf2, ?_⟩
                                    sym => fsteps; tactic =>
                                      exact ⟨mf3, hpfk ▸ hmf3, hR3 ▸ hth_m⟩
                      | some th =>
                        dsimp only at hth_m ⊢; rcases hth_m with ⟨hthL, hQ1⟩
                        refine ⟨by cases hch : c.hash <;> rw [hthL, hch] <;> decide,
                          fun m2 pad hpadL hm2 => ?_⟩
                        rw [add_sext0, ← hpth, ← hphl] at hm2
                        dsimp only [SSL_TRANSCRIPT.At] at hm2
                        rw [show (48 : BitVec 64) = 48#64 from rfl] at hm2
                        have hrep2 := hs_repack_field (hs' := hs)
                          (SSL_TRANSCRIPT.toBytes_length hs.transcript) (by decide)
                          (hs_set_tr_self hs) (by fperm [hsFieldFrame] hm2)
                        have hth_pad_sp : Eq ((th ++ pad).At p_th) =
                            (Eq (th.At p_th) ⋆ Eq (pad.At (p_th + BitVec.ofNat 64 th.length))) :=
                          Mem.At_append_sep th pad p_th (by rw [hthL, hpadL]; omega)
                        rw [hth_pad_sp] at hrep2
                        have hth_reg : (Eq (hs.At hsPtr) ⋆ region outPtr c.hash.digestLen ⋆
                            cell (t := i64) outLenPtr len0 ⋆ region 0#64 1 ⋆ R ⋆
                            Eq (fkey.At p_fk) ⋆
                            region (p_fk + BitVec.ofNat 64 c.hash.digestLen)
                              (48 - c.hash.digestLen) ⋆
                            Eq (th.At p_th) ⋆
                            Eq (pad.At (p_th + BitVec.ofNat 64 c.hash.digestLen)) ⋆
                            cell (t := i64) p_hl (BitVec.ofNat 64 c.hash.digestLen)) m2 := by
                          rw [hthL] at hrep2
                          have h1 := sep_mono_r (fun _ heq => heq ▸ hm_rest)
                            (by fperm hrep2 : (_ ⋆ Eq m_rest) m2)
                          rw [hhl_nat] at h1; fperm h1
                        sym =>
                          fsteps; ftactic =>
                            refine focus_stack1 (rs := [i32])
                              (Q := fun r mo => ∃ mf, (Eq mf ⋆ region p_hl 8) mo ∧
                                (fun r mo => ∃ mf, (Eq mf ⋆ region p_th 48) mo ∧
                                  (fun r mo => ∃ mf, (Eq mf ⋆ region p_fk 48) mo ∧ Q r mf) r mf)
                                  r mf)
                              (X := fun g cs xs =>
                                ((X g cs xs ⋆ region p_fk 48) ⋆ region p_th 48) ⋆ region p_hl 8)
                              fun p_ws m_w hpws hmw_eq => ?_
                            -- Zero-init `ws[1200]` loop via `wpRoInd_zero_init_eq`
                            have hreg_ws0 : (region p_ws 1200 ⋆ Eq m2) m_w := by
                              rw [hpws, hmw_eq]; framecalc
                            obtain ⟨bs_ws, hbs_ws, hm_ws0⟩ := region_sep_elim hreg_ws0
                            refine wpRoInd_zero_init_eq (by decide) hbs_ws
                              (by rw [← hpws]; dsimp only [bytes]; fperm hm_ws0)
                              fun m_wz hm_wz => ?_
                            have hreg_wz : (region p_ws 1200 ⋆ Eq m2) m_wz := by
                              rw [← hpws] at hm_wz; dsimp only [bytes] at hm_wz
                              exact bytes_At_to_region (n := 1200) (bs := List.replicate 1200 0)
                                List.length_replicate (by fperm hm_wz)
                            have hmwz_all := sep_mono_r (fun _ heq => heq ▸ hth_reg) hreg_wz
                            -- Step join block after `if (hlen == 48) hmac_sha384 else hmac_sha256`
                            refine FC.Head.wpRoInd_unroll_group fun Jw hcw => ?_
                            have hJw_ok : ∀ m3,
                                (Eq (hs.At hsPtr) ⋆
                                  Eq ((Spec.ksFinishedMac (hsToKsState c hs)
                                    (isServer ≠ 0#32) th).At outPtr) ⋆
                                  cell (t := i64) outLenPtr len0 ⋆ region 0#64 1 ⋆ R ⋆
                                  region p_fk 48 ⋆ region p_th 48 ⋆ region p_hl 8 ⋆
                                  region p_ws 1200) m3 →
                                Jw (1#64, ()) m3 := by
                              intro m3 hm3
                              apply hcw
                              sym =>
                                fsteps; ftactic =>
                                  refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
                                  dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
                                  refine ⟨_, by rw [add_sext0, ← hpfk]; fperm hm3,
                                    fun mw1 hmw1 => ?_⟩
                                  rw [add_sext0, ← hpfk] at hmw1
                                  have hw1 :=
                                    bytes_At_to_region (n := 48) List.length_replicate hmw1
                                  sym =>
                                    fsteps; ftactic =>
                                      refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
                                      dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
                                      refine ⟨_, by rw [add_sext0, ← hpth]; fperm hw1,
                                        fun mw2 hmw2 => ?_⟩
                                      rw [add_sext0, ← hpth] at hmw2
                                      have hw2 :=
                                        bytes_At_to_region (n := 48) List.length_replicate hmw2
                                      sym =>
                                        fsteps; ftactic =>
                                          refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
                                          dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
                                          refine ⟨_, by rw [add_sext0, ← hpws]; fperm hw2,
                                            fun mw3 hmw3 => ?_⟩
                                          rw [add_sext0, ← hpws] at hmw3
                                          have hw3 := bytes_At_to_region (n := 1200)
                                            List.length_replicate hmw3
                                          have hhl_bv : BitVec.setWidth 64 hs.hash_len =
                                              BitVec.ofNat 64 c.hash.digestLen := by
                                            apply BitVec.eq_of_toNat_eq
                                            rw [hhl_to, BitVec.toNat_ofNat]
                                            cases c.hash <;> decide
                                          sym =>
                                            fsteps; ftactic =>
                                              refine focus_pop_mem fun m_fin hm_fin_eq => ?_
                                              rename_i hmf_reg
                                              have hw_fin : (region p_ws 1200 ⋆
                                                  (region p_hl 8 ⋆ (region p_th 48 ⋆
                                                    (region p_fk 48 ⋆
                                                      (Eq (hs.At hsPtr) ⋆
                                                        Eq ((Spec.ksFinishedMac (hsToKsState c hs)
                                                          (isServer ≠ 0#32) th).At outPtr) ⋆
                                                        cell (t := i64) outLenPtr
                                                          (BitVec.ofNat 64 c.hash.digestLen) ⋆
                                                        region 0#64 1 ⋆ R))))) m_fin := by
                                                rw [hm_fin_eq, ← hhl_bv]; fperm hmf_reg
                                              obtain ⟨mf1, hmf1, hR1⟩ := pop_stack_1 hw_fin
                                              obtain ⟨mf2, hmf2, hR2⟩ := pop_stack_1 hR1
                                              obtain ⟨mf3, hmf3, hR3⟩ := pop_stack_1 hR2
                                              obtain ⟨mf4, hmf4, hR4⟩ := pop_stack_1 hR3
                                              refine ⟨mf1, hpws ▸ hmf1, ?_⟩
                                              sym => fsteps; ftactic =>
                                                refine ⟨mf2, hphl ▸ hmf2, ?_⟩
                                                sym => fsteps; ftactic =>
                                                  refine ⟨mf3, hpth ▸ hmf3, ?_⟩
                                                  sym => fsteps; tactic =>
                                                    exact ⟨mf4, hpfk ▸ hmf4, hQ1 mf4 hR4⟩
                            cases hhash : c.hash with
                            | sha256 =>
                              have hne48 : BitVec.setWidth 64 hs.hash_len ≠ 48#64 := by
                                rw [hhl_c, hhash]; decide
                              simp only [hhash, Tls13Hash.digestLen] at hmwz_all hfkeyL hthL hpadL
                              simp only [hhash, Tls13Hash.digestLen] at hhl_to
                              sym =>
                                fsteps; ftactic =>
                                  rw [sep_region_split_eq (a := p_ws) (n1 := 576) (n2 := 624)
                                    (by decide)] at hmwz_all
                                  refine FC.Head.head_wpRoInd_call rfl (hHmac256 _ _ _ _ ?_)
                                  dsimp only [HmacHkdf.hmacSha256Spec, vals, Arg.val]
                                  rw [ite_eq_left ⟨by rw [hhl_to]; decide, by decide⟩]
                                  refine ⟨fkey, th, _, by rw [hhl_to, hfkeyL],
                                    by rw [hthL]; decide,
                                    by rw [add_sext0, add_sext0, add_sext0, ← hpfk, ← hpth, ← hpws]
                                       fperm hmwz_all,
                                    fun m3 hm3 => ?_⟩
                                  rw [add_sext0, add_sext0, add_sext0, ← hpfk, ← hpth, ← hpws]
                                    at hm3
                                  have hmac_s : HmacHkdf.hmacSha256 fkey th =
                                      Spec.ksFinishedMac (hsToKsState c hs) (isServer ≠ 0#32) th :=
                                    by simpa [fkey, baseSec, hhash, Tls13.tls13FinishedVerifyData,
                                      Tls13Hash.hmac] using hmac_eq c th hcid
                                  rw [hmac_s] at hm3
                                  apply hJw_ok m3
                                  have h1 := bytes_At_to_region (n := 32) hfkeyL
                                    (by fperm hm3 : (Eq (fkey.At p_fk) ⋆ _) m3)
                                  have h2 := bytes_At_to_region (n := 32) hthL
                                    (by fperm h1 : (Eq (th.At p_th) ⋆ _) m3)
                                  have h3 := bytes_At_to_region (n := 16) (by rw [hpadL, hthL])
                                    (by fperm h2 : (Eq (pad.At (p_th + 32#64)) ⋆ _) m3)
                                  have h4 := cell64_to_region_8
                                    (by fperm h3 : (cell (t := i64) p_hl _ ⋆ _) m3)
                                  have h5 := bytes_At_to_region (n := 576) List.length_replicate
                                    (by fperm h4 : (Eq ((List.replicate 576 0).At p_ws) ⋆ _) m3)
                                  rw [sep_region_split_eq (a := p_fk) (n1 := 32) (n2 := 16)
                                    (by decide),
                                    sep_region_split_eq (a := p_th) (n1 := 32) (n2 := 16)
                                    (by decide),
                                    sep_region_split_eq (a := p_ws) (n1 := 576) (n2 := 624)
                                    (by decide)]
                                  fperm h5
                            | sha384 =>
                              have heq48 : BitVec.setWidth 64 hs.hash_len = 48#64 := by
                                rw [hhl_c, hhash]; rfl
                              simp only [hhash, Tls13Hash.digestLen] at hmwz_all hfkeyL hthL hpadL
                              simp only [hhash, Tls13Hash.digestLen] at hhl_to
                              sym =>
                                fsteps; ftactic =>
                                  rw [sep_region_split_eq (a := p_ws) (n1 := 1152) (n2 := 48)
                                    (by decide)] at hmwz_all
                                  refine FC.Head.head_wpRoInd_call rfl (hHmac384 _ _ _ _ ?_)
                                  dsimp only [Sha384.hmacSha384Spec, Sha384.hmacSha384WorkBytes,
                                    bytes, vals, Arg.val]
                                  rw [ite_eq_left ⟨by rw [hhl_to]; decide, by decide⟩]
                                  refine ⟨fkey, th, _, by rw [hhl_to, hfkeyL],
                                    by rw [hthL]; decide,
                                    by rw [add_sext0, add_sext0, add_sext0, ← hpfk, ← hpth, ← hpws]
                                       fperm hmwz_all,
                                    fun m3 hm3 => ?_⟩
                                  rw [add_sext0, add_sext0, add_sext0, ← hpfk, ← hpth, ← hpws]
                                    at hm3
                                  have hmac_s : Sha384.Spec.hmacSha384 fkey th =
                                      Spec.ksFinishedMac (hsToKsState c hs) (isServer ≠ 0#32) th :=
                                    by simpa [fkey, baseSec, hhash, Tls13.tls13FinishedVerifyData,
                                      Tls13Hash.hmac] using hmac_eq c th hcid
                                  rw [hmac_s] at hm3
                                  apply hJw_ok m3
                                  have h1 := bytes_At_to_region (n := 48) hfkeyL
                                    (by fperm hm3 : (Eq (fkey.At p_fk) ⋆ _) m3)
                                  have h2 := bytes_At_to_region (n := 48) hthL
                                    (by fperm h1 : (Eq (th.At p_th) ⋆ _) m3)
                                  have h3 := cell64_to_region_8
                                    (by fperm h2 : (cell (t := i64) p_hl _ ⋆ _) m3)
                                  have h4 := bytes_At_to_region (n := 1152) List.length_replicate
                                    (by fperm h3 : (Eq ((List.replicate 1152 0).At p_ws) ⋆ _) m3)
                                  have hpad0 : pad = [] :=
                                    List.eq_nil_of_length_eq_zero (by rw [hpadL, hthL])
                                  rw [hpad0, list_At_nil_eq_empty, eq_empty_eq_emp,
                                    show (48 - 48 : Nat) = 0 from rfl, region_zero] at h4
                                  simp only [sep_emp] at h4
                                  rw [sep_region_split_eq (a := p_ws) (n1 := 1152) (n2 := 48)
                                    (by decide)]
                                  fperm h4
      dsimp only [Op.wp, OpCode.wp, vals, Arg.val, lift1, lift2, liftCmp, CmpOp.evalBits]
      by_cases hsrv : isServer ≠ 0#32
      · refine ⟨fun _ => ?_, fun h => absurd h (by simp [hsrv])⟩
        rw [add_sext0]
        exact hJ_for 1656 hs.server_handshake_secret (by decide)
          (SSL_HANDSHAKE.slice_server_handshake_secret hs) hshs_nz
          (fun c th _ => by simp [Spec.ksFinishedMac, hsToKsState, hsrv])
      · have hcli : isServer = 0#32 := Classical.byContradiction fun h => hsrv h
        subst hcli
        refine ⟨fun h => absurd h (by decide), fun _ => ?_⟩
        rw [add_sext0]
        exact hJ_for 1608 hs.client_handshake_secret (by decide)
          (SSL_HANDSHAKE.slice_client_handshake_secret hs) hchs_nz
          (fun c th _ => by simp [Spec.ksFinishedMac, hsToKsState])

/-! ## 4. Critical Fail-Closed Security Zeroization (`bssl_tls13_fail_closed`) -/

private theorem hs_memzero_arr_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {hs hs' : SSL_HANDSHAKE} {hsPtr ptr : BitVec 64} {off n : Nat}
    {arr : C0Arr (BitVec 8) n} {R : Mem 64 → Prop} {m : Mem 64}
    {e : Tup Val [] → Expr Val Cont rs}
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hfit : off + n ≤ 2752) (hslice : (hs.toBytes.drop off).take n = c0ArrBytes arr)
    (hset : hs.toBytes.take off ++ c0ArrBytes (c0ArrZero n) ++ hs.toBytes.drop (off + n) =
      hs'.toBytes)
    (hm : (Eq (hs.At hsPtr) ⋆ R) m)
    (hptr : ptr = hsPtr + BitVec.ofNat 64 off)
    (hk : ∀ m', (Eq (hs'.At hsPtr) ⋆ R) m' → wpRoInd ro Γ Ψ Q X (e ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.call "bssl_memzero_u8" (as := [i64, i64]) (bs := [])
        (Arg.var ptr, Arg.imm (BitVec.ofNat 64 n), ()) e) m := by
  have hn_to : (BitVec.ofNat 64 n).toNat = n := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hfoc := hs_focus_field hfit hslice hm
  refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
  dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
  refine ⟨hsFieldFrame hs hsPtr off n R,
    by rw [hptr, hn_to]; exact bytes_At_to_region (c0ArrBytes_length arr) hfoc, fun m' hm' => ?_⟩
  rw [hptr, hn_to, ← c0ArrBytes_zero n] at hm'
  exact hk m' (hs_repack_field (c0ArrBytes_length _) hfit hset hm')

private theorem tr_memzero_hash_wp {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {tr : SSL_TRANSCRIPT} {trPtr ptr : BitVec 64} {R : Mem 64 → Prop}
    {m : Mem 64} {e : Tup Val [] → Expr Val Cont rs}
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hm : (Eq (tr.At trPtr) ⋆ R) m) (hptr : ptr = trPtr + 40#64)
    (hk : ∀ m', (Eq (({ tr with hash := hashCtxZero } : SSL_TRANSCRIPT).At trPtr) ⋆ R) m' →
      wpRoInd ro Γ Ψ Q X (e ()) m') :
    wpRoInd ro Γ Ψ Q X
      (.call "bssl_memzero_u8" (as := [i64, i64]) (bs := [])
        (Arg.var ptr, Arg.imm 208#64, ()) e) m := by
  have hf := bytes_slice_focus (SSL_TRANSCRIPT.toBytes_length tr) (off := 40) (n := 208)
    (by decide) (by decide) hm
  rw [SSL_TRANSCRIPT.slice_hash tr] at hf
  refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
  dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
  refine ⟨Eq ((tr.toBytes.take 40).At trPtr) ⋆
      Eq ((tr.toBytes.drop (40 + 208)).At (trPtr + 40#64 + 208#64)) ⋆ R, ?_, fun m' hm' => ?_⟩
  · rw [hptr, show (208#64 : BitVec 64).toNat = 208 from rfl]
    exact bytes_At_to_region (n := 208) (bssl_hash_ctx_u.toBytes_length tr.hash) hf
  · rw [hptr, show (208#64 : BitVec 64).toNat = 208 from rfl, ← hashCtxZero_toBytes] at hm'
    have hrep := bytes_slice_repack (SSL_TRANSCRIPT.toBytes_length tr) (off := 40) (n := 208)
      (bssl_hash_ctx_u.toBytes_length hashCtxZero) (by decide) (by decide) hm'
    rw [SSL_TRANSCRIPT.set_hash_toBytes tr hashCtxZero] at hrep
    exact hk m' hrep

local macro "bssl_zero_hs" hMemzero:ident slice:ident setter:ident : tactic => `(tactic| (
  (repeat first
    | refine FC.Head.head_wpRoInd_add rfl rfl ?_
    | refine FC.Head.head_wpRoInd_sext rfl (by decide) ?_)
  refine hs_memzero_arr_wp $hMemzero (by decide) ($slice _) ($setter _ _) ‹_›
    (by (try dsimp only [lift2, Arg.val]); (try rw [add_sext0]); rfl) fun _ _ => ?_))

/-- Spec for `bssl_tls13_fail_closed(hs, alert)`:
- On `hs == nullptr`: returns immediately without touching memory.
- On non-null `hs`: sets `state = 255#32`, `wait = 0#32`, `dead = 1#8`, `last_alert = alert`,
  `hrr_cookie_len = 0#16`, zeroes ALL 19 secret/ECDHE/cookie/P-256/transcript-hash buffers,
  conditionally wipes `transcript.buffer[0..buffer_len)` if `buffer ≠ 0 ∧ buffer_len > 0`, resets
  `transcript.{buffer_len, md, error}` to `(0, 0, 1)`, and cleans up both `read_aead` and
  `write_aead` to `aeadCtxZero` (`hsFailClosed hs alert`). -/
@[expose] public def bsslTls13FailClosedSpec : Spec [i64, i32] [] :=
  fun (hsPtr, alert, ()) m Q _ =>
    if hsPtr = 0#64 then Q () m
    else
      ∃ (hs : SSL_HANDSHAKE) (R : Mem 64 → Prop),
        if hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64 then
          (Eq (hs.At hsPtr) ⋆ region hs.transcript.buffer hs.transcript.buffer_len.toNat ⋆ R) m ∧
          ∀ m', (Eq ((hsFailClosed hs alert).At hsPtr) ⋆
            Eq ((List.replicate hs.transcript.buffer_len.toNat 0).At hs.transcript.buffer) ⋆ R) m' →
            Q () m'
        else
          (Eq (hs.At hsPtr) ⋆ R) m ∧
          ∀ m', (Eq ((hsFailClosed hs alert).At hsPtr) ⋆ R) m' → Q () m'

/-- `bssl_tls13_fail_closed` atomically transitions `SSL_HANDSHAKE` into absorbing dead state
`hsFailClosed hs alert`, wiping all 19 secret/key/cookie/P-256/transcript-hash buffers,
conditionally wiping `transcript.buffer`, and cleaning up both `read_aead` and `write_aead`. -/
public theorem bssl_tls13_fail_closed_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hAeadClean : Γ.Has "bssl_aead_ctx_cleanup" bsslAeadCtxCleanupSpec) :
    ∀ a m Q X, bsslTls13FailClosedSpec a m Q X →
      Func.wpRoInd ro Γ Ψ bssl_tls13_fail_closed_body a m Q X := by
  rintro ⟨hsPtr, alert, ⟨⟩⟩ m Q X hspec
  dsimp only [bsslTls13FailClosedSpec] at hspec
  unfold Func.wpRoInd bssl_tls13_fail_closed_body
  by_cases hnull : hsPtr = 0#64
  · subst hnull; rw [ite_eq_left rfl] at hspec; sym => fsteps
  rw [ite_eq_right hnull] at hspec
  rcases hspec with ⟨hs, R, hbuf_ite⟩
  -- Unify heap frame `R_buf` across both `transcript.buffer` cases
  let hasBuf := hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64
  let R_buf : Mem 64 → Prop :=
    if hasBuf then region hs.transcript.buffer hs.transcript.buffer_len.toNat ⋆ R else R
  have hm0 : (Eq (hs.At hsPtr) ⋆ R_buf) m := by
    by_cases hb : hasBuf
    · have hb' : hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64 := hb
      rw [ite_eq_left hb'] at hbuf_ite
      dsimp only [R_buf]; rw [ite_eq_left hb]; fperm hbuf_ite.1
    · have hb' : ¬ (hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64) := hb
      rw [ite_eq_right hb'] at hbuf_ite
      dsimp only [R_buf]; rw [ite_eq_right hb]; exact hbuf_ite.1
  sym =>
    fsteps; ftactic =>
      bssl_zero_hs hMemzero SSL_HANDSHAKE.slice_secret SSL_HANDSHAKE.set_secret_toBytes
      bssl_zero_hs hMemzero SSL_HANDSHAKE.slice_early_traffic_secret
        SSL_HANDSHAKE.set_early_traffic_secret_toBytes
      bssl_zero_hs hMemzero SSL_HANDSHAKE.slice_client_handshake_secret
        SSL_HANDSHAKE.set_client_handshake_secret_toBytes
      bssl_zero_hs hMemzero SSL_HANDSHAKE.slice_server_handshake_secret
        SSL_HANDSHAKE.set_server_handshake_secret_toBytes
      bssl_zero_hs hMemzero SSL_HANDSHAKE.slice_client_traffic_secret_0
        SSL_HANDSHAKE.set_client_traffic_secret_0_toBytes
      bssl_zero_hs hMemzero SSL_HANDSHAKE.slice_server_traffic_secret_0
        SSL_HANDSHAKE.set_server_traffic_secret_0_toBytes
      bssl_zero_hs hMemzero SSL_HANDSHAKE.slice_exporter_secret
        SSL_HANDSHAKE.set_exporter_secret_toBytes
      bssl_zero_hs hMemzero SSL_HANDSHAKE.slice_resumption_master_secret
        SSL_HANDSHAKE.set_resumption_master_secret_toBytes
      bssl_zero_hs hMemzero SSL_HANDSHAKE.slice_read_traffic_secret
        SSL_HANDSHAKE.set_read_traffic_secret_toBytes
      bssl_zero_hs hMemzero SSL_HANDSHAKE.slice_write_traffic_secret
        SSL_HANDSHAKE.set_write_traffic_secret_toBytes
      bssl_zero_hs hMemzero SSL_HANDSHAKE.slice_expected_verify_data
        SSL_HANDSHAKE.set_expected_verify_data_toBytes
      bssl_zero_hs hMemzero SSL_HANDSHAKE.slice_ecdhe_private
        SSL_HANDSHAKE.set_ecdhe_private_toBytes
      bssl_zero_hs hMemzero SSL_HANDSHAKE.slice_ecdhe_public
        SSL_HANDSHAKE.set_ecdhe_public_toBytes
      bssl_zero_hs hMemzero SSL_HANDSHAKE.slice_ecdhe_shared
        SSL_HANDSHAKE.set_ecdhe_shared_toBytes
      bssl_zero_hs hMemzero SSL_HANDSHAKE.slice_peer_pubkey SSL_HANDSHAKE.set_peer_pubkey_toBytes
      bssl_zero_hs hMemzero SSL_HANDSHAKE.slice_hrr_cookie SSL_HANDSHAKE.set_hrr_cookie_toBytes
      sym =>
        fsteps; ftactic =>
          bssl_zero_hs hMemzero SSL_HANDSHAKE.slice_ecdhe_public_p256
            SSL_HANDSHAKE.set_ecdhe_public_p256_toBytes
          bssl_zero_hs hMemzero SSL_HANDSHAKE.slice_peer_ecdhe_p256
            SSL_HANDSHAKE.set_peer_ecdhe_p256_toBytes
          -- Focus `hs->transcript` (offset 48, size 248) for `hash.raw` + buffer + reset
          let hs_p : SSL_HANDSHAKE :=
            { hsFailClosed hs alert with
              transcript := hs.transcript, read_aead := hs.read_aead, write_aead := hs.write_aead }
          have hfoc_tr := hs_focus_field (hs := hs_p) (off := 48) (n := 248) (by decide)
            (SSL_HANDSHAKE.slice_transcript hs_p) ‹_›
          (repeat first
            | refine FC.Head.head_wpRoInd_add rfl rfl ?_
            | refine FC.Head.head_wpRoInd_sext rfl (by decide) ?_)
          refine tr_memzero_hash_wp hMemzero hfoc_tr
            (by dsimp only [lift2, Arg.val]; rw [add_sext0, BitVec.add_assoc]; rfl)
            fun m_th hm_th => ?_
          -- Peel join block after `if (buffer != nullptr && buffer_len > 0)`
          refine FC.Head.wpRoInd_unroll_group fun Js hJs => ?_
          have finish_after_buf : ∀ {m_b : Mem 64} {R_fin : Mem 64 → Prop},
              (Eq (({ hs.transcript with hash := hashCtxZero } : SSL_TRANSCRIPT).At
                  (hsPtr + 48#64)) ⋆ hsFieldFrame hs_p hsPtr 48 248 R_fin) m_b →
              (∀ mf, (Eq ((hsFailClosed hs alert).At hsPtr) ⋆ R_fin) mf → Q () mf) →
              Js () m_b := by
            intro m_b R_fin hm_b hQ_fin
            apply hJs
            sym =>
              fsteps; ftactic =>
                refine focus_wp_mem fun m_tr2 hm_tr2_eq => ?_
                have hm_tr2 : (Eq (({ hs.transcript with
                    hash := hashCtxZero, buffer_len := 0#64, md := 0#64, error := 1#32 } :
                    SSL_TRANSCRIPT).At (hsPtr + 48#64)) ⋆
                    hsFieldFrame hs_p hsPtr 48 248 R_fin) m_tr2 := by
                  rw [hm_tr2_eq]; framecalc
                have hrep_tr := hs_repack_field (SSL_TRANSCRIPT.toBytes_length _) (by decide)
                  (SSL_HANDSHAKE.set_transcript_toBytes _ _) hm_tr2
                have hfoc_ra := hs_focus_field (off := 296) (n := 608) (by decide)
                  (SSL_HANDSHAKE.slice_read_aead _) hrep_tr
                refine FC.Head.head_wpRoInd_call rfl (hAeadClean _ _ _ _ ?_)
                dsimp only [bsslAeadCtxCleanupSpec, vals, Arg.val]
                refine ⟨_, _, by dsimp only [AeadCtxMem, SSL_AEAD_CTX.At]; exact hfoc_ra,
                  fun m_ra hm_ra => ?_⟩
                dsimp only [AeadCtxMem, SSL_AEAD_CTX.At] at hm_ra
                rw [show (296 : BitVec 64) = 296#64 from rfl] at hm_ra
                have hrep_ra := hs_repack_field (SSL_AEAD_CTX.toBytes_length aeadCtxZero)
                  (by decide) (SSL_HANDSHAKE.set_read_aead_toBytes _ _) hm_ra
                sym =>
                  fsteps; ftactic =>
                    have hfoc_wa := hs_focus_field (off := 904) (n := 608) (by decide)
                      (SSL_HANDSHAKE.slice_write_aead _) hrep_ra
                    refine FC.Head.head_wpRoInd_call rfl (hAeadClean _ _ _ _ ?_)
                    dsimp only [bsslAeadCtxCleanupSpec, vals, Arg.val]
                    refine ⟨_, _, by dsimp only [AeadCtxMem, SSL_AEAD_CTX.At]; exact hfoc_wa,
                      fun m_wa hm_wa => ?_⟩
                    dsimp only [AeadCtxMem, SSL_AEAD_CTX.At] at hm_wa
                    rw [show (904 : BitVec 64) = 904#64 from rfl] at hm_wa
                    have hrep_wa := hs_repack_field (SSL_AEAD_CTX.toBytes_length aeadCtxZero)
                      (by decide) (SSL_HANDSHAKE.set_write_aead_toBytes _ _) hm_wa
                    sym => fsteps; tactic => exact hrep_wa
          clear hJs
          by_cases hb : hasBuf
          · have hb' : hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64 := hb
            rw [ite_eq_left hb'] at hbuf_ite
            dsimp only [R_buf] at hm_th; rw [ite_eq_left hb] at hm_th
            have hbnz : hs.transcript.buffer ≠ 0#64 := hb.1
            have hblpos : 0#64 < hs.transcript.buffer_len := by
              rw [BitVec.lt_def]; exact Nat.pos_of_ne_zero fun h => hb.2 (BitVec.eq_of_toNat_eq h)
            sym =>
              fsteps; ftactic =>
                refine FC.Head.head_wpRoInd_call rfl (hMemzero _ _ _ _ ?_)
                dsimp only [bsslMemzeroU8Spec, vals, Arg.val]
                refine ⟨_, by fperm [hsFieldFrame] hm_th, fun m_bz hm_bz => ?_⟩
                sym =>
                  fsteps; ftactic =>
                    exact finish_after_buf (R_fin :=
                        Eq ((List.replicate hs.transcript.buffer_len.toNat 0).At
                          hs.transcript.buffer) ⋆ R)
                      (by fperm [hsFieldFrame] hm_bz) (fun mf hmf => hbuf_ite.2 mf (by fperm hmf))
          · have hb' : ¬ (hs.transcript.buffer ≠ 0#64 ∧ hs.transcript.buffer_len ≠ 0#64) := hb
            rw [ite_eq_right hb'] at hbuf_ite
            dsimp only [R_buf] at hm_th; rw [ite_eq_right hb] at hm_th
            by_cases hbnz : hs.transcript.buffer = 0#64
            · sym => fsteps; ftactic => exact finish_after_buf hm_th hbuf_ite.2
            · have hbl0 : hs.transcript.buffer_len = 0#64 :=
                Classical.byContradiction fun h => hb ⟨hbnz, h⟩
              sym => fsteps; ftactic => exact finish_after_buf hm_th hbuf_ite.2

/-! ## 5. Concrete Non-Vacuous Witnesses (`*_nonvacuous`) -/

@[expose] public def ksRoEntries : List (Sym × BitVec 64 × List UInt8) :=
  let pfx := "__cpp0_ro_LeanQbe_T_Examples_BoringSsl_KeySchedule_bssl_hs_enc_29d1c3c5_"
  [ (pfx ++ "str_0",  0x100000#64, Tls13.labelDerived ++ [0])
  , (pfx ++ "str_1",  0x100040#64, Tls13.labelKey ++ [0])
  , (pfx ++ "str_2",  0x100080#64, Tls13.labelIv ++ [0])
  , (pfx ++ "str_3",  0x1000c0#64, Tls13.labelClientHsTraffic ++ [0])
  , (pfx ++ "str_4",  0x100100#64, Tls13.labelServerHsTraffic ++ [0])
  , (pfx ++ "str_5",  0x100140#64, Tls13.labelClientAppTraffic ++ [0])
  , (pfx ++ "str_6",  0x100180#64, Tls13.labelServerAppTraffic ++ [0])
  , (pfx ++ "str_7",  0x1001c0#64, Tls13.labelExpMaster ++ [0])
  , (pfx ++ "str_8",  0x100200#64, Tls13.labelResMaster ++ [0])
  , (pfx ++ "str_9",  0x100240#64, Spec.labelTrafficUpd ++ [0])
  , (pfx ++ "str_10", 0x100280#64, Tls13.labelFinished ++ [0])
  , ("k_bssl_empty_sha256", 0x1002c0#64, Tls13Hash.sha256.emptyHash)
  , ("k_bssl_empty_sha384", 0x100300#64, Tls13Hash.sha384.emptyHash) ]

/-- Concrete non-vacuous `RoState` holding all 13 `KeySchedule` `.rodata` blobs at disjoint
64-byte-aligned addresses `0x100000..0x100330`. -/
@[expose] public def concreteKeyScheduleRo : RoState where
  addr := fun nm => (ksRoEntries.find? (fun e => e.1 == nm)).map (fun e => e.2.1)
  codeAddr := fun _ => none
  mem := ksRoEntries.foldl (fun acc e => acc.union (e.2.2.At e.2.1)) ∅

private theorem mem_at_disj_of_hi {p1 p2 : BitVec 64} {bs1 bs2 : List UInt8}
    (h1 : p1.toNat + bs1.length ≤ p2.toNat) (h2 : p2.toNat + bs2.length < 2 ^ 64) :
    (bs1.At p1).inter (bs2.At p2) = ∅ := by
  refine mem_inter_empty_iff.mpr fun k hk1 hk2 => ?_
  rw [mem_At_iff] at hk1 hk2
  rcases hk1 with ⟨i1, hi1, rfl⟩; rcases hk2 with ⟨i2, hi2, heq⟩
  have h1t : (p1 + BitVec.ofNat 64 i1).toNat = p1.toNat + i1 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have h2t : (p2 + BitVec.ofNat 64 i2).toNat = p2.toNat + i2 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)]
  have := congrArg BitVec.toNat heq; omega

private theorem ro_entries_sep_of_mem {nm : Sym} {p : BitVec 64} {bs : List UInt8}
    {entries : List (Sym × BitVec 64 × List UInt8)}
    (hmem : (nm, p, bs) ∈ entries) (huniq : (entries.map Prod.fst).Nodup)
    (hdisj : ∀ e ∈ entries, e.1 ≠ nm → (bs.At p).inter (e.2.2.At e.2.1) = ∅) :
    ∃ R, (Eq (bs.At p) ⋆ R) (entries.foldl (fun acc e => acc.union (e.2.2.At e.2.1)) ∅) := by
  have hgen : ∀ (es : List (Sym × BitVec 64 × List UInt8)) (acc : Mem 64),
      (es.map Prod.fst).Nodup →
      ((∃ R, (Eq (bs.At p) ⋆ R) acc) ∧ (∀ e ∈ es, (bs.At p).inter (e.2.2.At e.2.1) = ∅) ∨
       ((bs.At p).inter acc = ∅ ∧ (nm, p, bs) ∈ es ∧
         ∀ e ∈ es, e.1 ≠ nm → (bs.At p).inter (e.2.2.At e.2.1) = ∅)) →
      ∃ R, (Eq (bs.At p) ⋆ R) (es.foldl (fun a e => a.union (e.2.2.At e.2.1)) acc) := by
    intro es; induction es with
    | nil =>
      rintro acc _ (⟨hR, _⟩ | ⟨_, hm, _⟩)
      · exact hR
      · exact nomatch hm
    | cons hd tl ih =>
      intro acc hnd_c hcase
      obtain ⟨hnot_in, hnd_tl⟩ := List.nodup_cons.mp hnd_c
      dsimp only [List.foldl]
      rcases hcase with ⟨⟨R, hR⟩, hd_all⟩ | ⟨hacc_d, hm_in, htl_d⟩
      · apply ih _ hnd_tl; left
        have hhd : (bs.At p).inter (hd.2.2.At hd.2.1) = ∅ := hd_all hd (by simp)
        obtain ⟨_, mr, hu, hd0, rfl, _⟩ := sep_iff.mp hR
        refine ⟨⟨Eq (mr.union (hd.2.2.At hd.2.1)), sep_iff.mpr ⟨bs.At p,
          mr.union (hd.2.2.At hd.2.1), ?_, ?_, rfl, rfl⟩⟩,
          fun e he => hd_all e (by simp [he])⟩
        · apply ExtHashMap.ext_getElem?; intro k
          rw [← hu]
          change ((bs.At p).union (mr.union (hd.2.2.At hd.2.1)))[k]? =
            (((bs.At p).union mr).union (hd.2.2.At hd.2.1))[k]?
          simp only [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
          cases (bs.At p)[k]? <;> cases mr[k]? <;> cases (hd.2.2.At hd.2.1)[k]? <;> rfl
        · refine mem_inter_empty_iff.mpr fun k hk1 hk2 => ?_
          rcases ExtHashMap.mem_union_iff.mp hk2 with hmr | hhd'
          · exact mem_inter_empty_iff.mp hd0 k hk1 hmr
          · exact mem_inter_empty_iff.mp hhd k hk1 hhd'
      · rcases List.mem_cons.mp hm_in with rfl | hm_tl
        · apply ih _ hnd_tl; left
          refine ⟨⟨Eq acc, sep_iff.mpr ⟨bs.At p, acc, ?_, hacc_d, rfl, rfl⟩⟩,
            fun e he => htl_d e (by simp [he])
              (fun h => hnot_in (List.mem_map.mpr ⟨e, he, h⟩))⟩
          · apply ExtHashMap.ext_getElem?; intro k
            change ((bs.At p).union acc)[k]? = (acc.union (bs.At p))[k]?
            simp only [ExtHashMap.union_eq, ExtHashMap.getElem?_union]
            cases h1 : acc[k]? with
            | none => cases (bs.At p)[k]? <;> rfl
            | some v =>
              cases h2 : (bs.At p)[k]? with
              | none => rfl
              | some _ =>
                exfalso
                exact mem_inter_empty_iff.mp hacc_d k
                  (ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [h2]; rfl))
                  (ExtHashMap.mem_iff_isSome_getElem?.mpr (by rw [h1]; rfl))
        · apply ih _ hnd_tl; right
          have hhd_ne : hd.1 ≠ nm := fun h => hnot_in (by rw [h]; exact List.mem_map_of_mem hm_tl)
          have hhd_d : (bs.At p).inter (hd.2.2.At hd.2.1) = ∅ := htl_d hd (by simp) hhd_ne
          refine ⟨mem_inter_empty_iff.mpr fun k hk1 hk2 => ?_, hm_tl,
            fun e he hne => htl_d e (by simp [he]) hne⟩
          rcases ExtHashMap.mem_union_iff.mp hk2 with ha | hb
          · exact mem_inter_empty_iff.mp hacc_d k hk1 ha
          · exact mem_inter_empty_iff.mp hhd_d k hk1 hb
  exact hgen entries ∅ huniq
    (Or.inr ⟨mem_inter_empty_iff.mpr fun _ _ h => absurd h (by simp), hmem, hdisj⟩)

private theorem ro_entries_inter_mem_empty {p0 : BitVec 64} {bs0 : List UInt8}
    {entries : List (Sym × BitVec 64 × List UInt8)}
    (hdisj : ∀ e ∈ entries, (bs0.At p0).inter (e.2.2.At e.2.1) = ∅) :
    (bs0.At p0).inter (entries.foldl (fun acc e => acc.union (e.2.2.At e.2.1)) ∅) = ∅ := by
  have hgen : ∀ (es : List (Sym × BitVec 64 × List UInt8)) (acc : Mem 64),
      (bs0.At p0).inter acc = ∅ →
      (∀ e ∈ es, (bs0.At p0).inter (e.2.2.At e.2.1) = ∅) →
      (bs0.At p0).inter (es.foldl (fun a e => a.union (e.2.2.At e.2.1)) acc) = ∅ := by
    intro es; induction es with
    | nil => intro acc ha _; exact ha
    | cons hd tl ih =>
      intro acc ha hall
      apply ih _ _ (fun e he => hall e (by simp [he]))
      refine mem_inter_empty_iff.mpr fun k hk1 hk2 => ?_
      rcases ExtHashMap.mem_union_iff.mp hk2 with h1 | h2
      · exact mem_inter_empty_iff.mp ha k hk1 h1
      · exact mem_inter_empty_iff.mp (hall hd (by simp)) k hk1 h2
  exact hgen entries ∅ (mem_inter_empty_iff.mpr fun _ _ h => absurd h (by simp)) hdisj

private theorem ksRoEntries_bounds :
    ∀ e ∈ ksRoEntries,
      e.2.2.length ≤ 48 ∧ 0x100000 ≤ e.2.1.toNat ∧ e.2.1.toNat ≤ 0x100300 ∧
      e.2.1.toNat % 64 = 0 := by
  intro e he
  simp only [ksRoEntries, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · exact ⟨by rw [Tls13Hash.emptyHash_length]; decide, by decide, by decide, by decide⟩
  · exact ⟨by rw [Tls13Hash.emptyHash_length]; decide, by decide, by decide, by decide⟩

private theorem ksRoEntries_addr_inj :
    ∀ e1 ∈ ksRoEntries, ∀ e2 ∈ ksRoEntries, e1.1 ≠ e2.1 → e1.2.1 ≠ e2.2.1 := by
  have hcheck : (ksRoEntries.map (fun e => (e.1, e.2.1))).all (fun a =>
      (ksRoEntries.map (fun e => (e.1, e.2.1))).all (fun b =>
        a.1 == b.1 || a.2 != b.2)) = true := by decide
  intro e1 h1 e2 h2 hne
  have ha := List.all_eq_true.mp hcheck (e1.1, e1.2.1) (List.mem_map_of_mem h1)
  have hb := List.all_eq_true.mp ha (e2.1, e2.2.1) (List.mem_map_of_mem h2)
  simp only [Bool.or_eq_true, beq_iff_eq, bne_iff_ne] at hb
  exact hb.resolve_left hne

private theorem ksRoEntries_nodup_fst : (ksRoEntries.map Prod.fst).Nodup := by decide

private theorem concreteKeyScheduleRo_has {nm : Sym} {bs : List UInt8} (p : BitVec 64)
    (hmem : (nm, p, bs) ∈ ksRoEntries)
    (haddr : concreteKeyScheduleRo.addr nm = some p) (hnz : p ≠ 0#64) :
    RoHasBytes concreteKeyScheduleRo nm bs := by
  obtain ⟨R, hR⟩ := ro_entries_sep_of_mem hmem ksRoEntries_nodup_fst fun e he hne => by
    obtain ⟨hl1, hlo1, hhi1, hm1⟩ := ksRoEntries_bounds (nm, p, bs) hmem
    dsimp only at hl1 hlo1 hhi1 hm1
    obtain ⟨hl2, hlo2, hhi2, hm2⟩ := ksRoEntries_bounds e he
    have hpa : e.2.1 ≠ p := ksRoEntries_addr_inj e he (nm, p, bs) hmem hne
    have hnat_ne : e.2.1.toNat ≠ p.toNat := fun h => hpa (BitVec.eq_of_toNat_eq h)
    by_cases hlt : p.toNat < e.2.1.toNat
    · exact mem_at_disj_of_hi (by omega) (by omega)
    · have := mem_at_disj_of_hi (p1 := e.2.1) (bs1 := e.2.2) (p2 := p) (bs2 := bs)
        (by omega) (by omega)
      exact mem_inter_empty_iff.mpr fun k hk1 hk2 => mem_inter_empty_iff.mp this k hk2 hk1
  exact ⟨p, R, haddr, hnz, hR⟩

private theorem ksRoEntries_addr_eq (nm : Sym) (p : BitVec 64)
    (h : ((ksRoEntries.map (fun e => (e.1, e.2.1))).find? (fun a => a.1 == nm)).map Prod.snd =
      some p) : concreteKeyScheduleRo.addr nm = some p := by
  have hmap : ∀ (l : List (Sym × BitVec 64 × List UInt8)),
      (l.find? (fun e => e.1 == nm)).map (fun e => e.2.1) =
      ((l.map (fun e => (e.1, e.2.1))).find? (fun a => a.1 == nm)).map Prod.snd := by
    intro l; induction l with
    | nil => rfl
    | cons hd tl ih =>
      simp only [List.map_cons, List.find?_cons]; cases hd.1 == nm <;> simp [ih]
  dsimp only [concreteKeyScheduleRo]; rw [hmap]; exact h

/-- `concreteKeyScheduleRo` satisfies the full 13-entry `KeyScheduleRo` `.rodata` bundle. -/
public theorem concreteKeyScheduleRo_ok : KeyScheduleRo concreteKeyScheduleRo := by
  have mk := fun {nm bs} p h1 h2 h3 =>
    concreteKeyScheduleRo_has (nm := nm) (bs := bs) p h1 (ksRoEntries_addr_eq _ _ h2) h3
  exact
    { lbl_derived  := mk 0x100000#64 (by simp [ksRoEntries]) (by decide) (by decide)
      lbl_key      := mk 0x100040#64 (by simp [ksRoEntries]) (by decide) (by decide)
      lbl_iv       := mk 0x100080#64 (by simp [ksRoEntries]) (by decide) (by decide)
      lbl_c_hs     := mk 0x1000c0#64 (by simp [ksRoEntries]) (by decide) (by decide)
      lbl_s_hs     := mk 0x100100#64 (by simp [ksRoEntries]) (by decide) (by decide)
      lbl_c_ap     := mk 0x100140#64 (by simp [ksRoEntries]) (by decide) (by decide)
      lbl_s_ap     := mk 0x100180#64 (by simp [ksRoEntries]) (by decide) (by decide)
      lbl_exp      := mk 0x1001c0#64 (by simp [ksRoEntries]) (by decide) (by decide)
      lbl_res      := mk 0x100200#64 (by simp [ksRoEntries]) (by decide) (by decide)
      lbl_upd      := mk 0x100240#64 (by simp [ksRoEntries]) (by decide) (by decide)
      lbl_fin      := mk 0x100280#64 (by simp [ksRoEntries]) (by decide) (by decide)
      empty_sha256 := mk 0x1002c0#64 (by simp [ksRoEntries]) (by decide) (by decide)
      empty_sha384 := mk 0x100300#64 (by simp [ksRoEntries]) (by decide) (by decide) }

/-- Concrete `SSL_HANDSHAKE` with all non-zero secret bytes and a live 4-byte
`transcript.buffer` at `trBufPtr`, for non-vacuous witnesses. -/
@[expose] public def sampleDirtyHs (cid : BitVec 16) (hlen klen : BitVec 8)
    (ku : BitVec 32) (trBufPtr : BitVec 64) : SSL_HANDSHAKE :=
  { state := 8#32, wait := 3#32, cipher_id := cid, min_version := 0x0304#16,
    max_version := 0x0304#16, hash_len := hlen, key_len := klen, in_handshake := 1#8,
    hrr_received := 1#8, cert_request_seen := 0#8, cert_verified := 0#8, finished_verified := 0#8,
    early_data_accepted := 0#8, need_peer_cert := 0#8, dead := 0#8, key_update_count := ku,
    last_alert := 0#32, method := 0x200000#64, x509_method := 0#64,
    transcript :=
      { md := 0x300000#64, active_hash_type := 1#32, error := 0#32,
        buffer_len := 4#64, buffer_cap := 4#64, buffer := trBufPtr,
        hash := { _bytes := 0x1234#1664 } },
    read_aead := { aeadCtxZero with cipher_id := cid, version := 0x0304#16, seq := 7#64 },
    write_aead := { aeadCtxZero with cipher_id := cid, version := 0x0304#16, seq := 9#64 },
    secret := c0ArrOfBytes 48 (List.replicate 48 0x5a),
    early_traffic_secret := c0ArrOfBytes 48 (List.replicate 48 0x5b),
    client_handshake_secret := c0ArrOfBytes 48 (List.replicate 48 0x5c),
    server_handshake_secret := c0ArrOfBytes 48 (List.replicate 48 0x5d),
    client_traffic_secret_0 := c0ArrOfBytes 48 (List.replicate 48 0x5e),
    server_traffic_secret_0 := c0ArrOfBytes 48 (List.replicate 48 0x5f),
    exporter_secret := c0ArrOfBytes 48 (List.replicate 48 0x60),
    resumption_master_secret := c0ArrOfBytes 48 (List.replicate 48 0x61),
    read_traffic_secret := c0ArrOfBytes 48 (List.replicate 48 0x62),
    write_traffic_secret := c0ArrOfBytes 48 (List.replicate 48 0x63),
    expected_verify_data := c0ArrOfBytes 48 (List.replicate 48 0x64),
    client_random := c0ArrZero 32, server_random := c0ArrZero 32,
    ecdhe_private := c0ArrOfBytes 32 (List.replicate 32 0x65),
    ecdhe_public := c0ArrOfBytes 32 (List.replicate 32 0x66),
    ecdhe_shared := c0ArrOfBytes 32 (List.replicate 32 0x67),
    peer_pubkey := c0ArrOfBytes 32 (List.replicate 32 0x68),
    work_buf := 0#64, work_cap := 0#64, trusted_root_pubkey := c0ArrZero 32,
    legacy_session_id := c0ArrZero 32, has_trusted_root := 0#8, legacy_session_id_len := 0#8,
    hrr_group := 0x001d#16, consec_ccs_count := 0#8, ch1_sent := 1#8, peer_alert_received := 0#8,
    hrr_had_cookie := 0#8, hrr_cookie_len := 16#16,
    hrr_cookie := c0ArrOfBytes 126 (List.replicate 126 0x69),
    is_server := 0#8, key_update_pending := 0#8, empty_record_count := 0#8,
    warning_alert_count := 0#8, ccs_sent := 1#8, hs_has_unprocessed := 0#8, sni_len := 0#8,
    alpn_len := 0#8, selected_group := 0x001d#16, negotiated_sig_alg := 0#16,
    ch_exts_sent_mask := 0#16, _pad_flags := 0#16,
    ecdhe_public_p256 := c0ArrOfBytes 65 (List.replicate 65 0x6a),
    peer_ecdhe_p256 := c0ArrOfBytes 65 (List.replicate 65 0x6b),
    _pad_p256 := c0ArrZero 6, sni := c0ArrZero 64, alpn := c0ArrZero 32,
    hs_buf := 0#64, hs_buf_len := 0#64, hs_buf_cap := 0#64, read_buf := 0#64,
    read_buf_len := 0#64, read_buf_cap := 0#64, hs_read_off := 0#64 }

/-- Non-vacuous witness: `ks_valid_cipher` accepts `0x1301` (`1#32`) and rejects `0x0000` (`0#32`).
-/
public theorem bssl_ks_valid_cipher_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    Func.wpRoInd ro Γ Ψ ks_valid_cipher_body (0x1301#16, ()) ∅ (fun r m => r = (1#32, ()) ∧ m = ∅)
      (fun _ _ _ _ => False) ∧
    Func.wpRoInd ro Γ Ψ ks_valid_cipher_body (0x0000#16, ()) ∅ (fun r m => r = (0#32, ()) ∧ m = ∅)
      (fun _ _ _ _ => False) :=
  ⟨ks_valid_cipher_wp ro Γ Ψ _ _ _ _ ⟨rfl, rfl⟩,
   ks_valid_cipher_wp ro Γ Ψ _ _ _ _ ⟨rfl, rfl⟩⟩

private theorem ks_ro_disj_of_hi {p : BitVec 64} {bs : List UInt8}
    (hhi : 0x100400 ≤ p.toNat) (hfit : p.toNat + bs.length < 2 ^ 64) :
    (bs.At p).inter concreteKeyScheduleRo.mem = ∅ := by
  dsimp only [concreteKeyScheduleRo]
  refine ro_entries_inter_mem_empty fun e he => ?_
  obtain ⟨hl, _, hhi_e, _⟩ := ksRoEntries_bounds e he
  have h1 := mem_at_disj_of_hi (p1 := e.2.1) (bs1 := e.2.2) (p2 := p) (bs2 := bs)
    (by omega) hfit
  exact mem_inter_empty_iff.mpr fun k hk1 hk2 => mem_inter_empty_iff.mp h1 k hk2 hk1

private theorem ks_ro_disj_null :
    (([0] : List UInt8).At 0#64).inter concreteKeyScheduleRo.mem = ∅ := by
  dsimp only [concreteKeyScheduleRo]
  refine ro_entries_inter_mem_empty fun e he => ?_
  obtain ⟨hl, hlo_e, hhi_e, _⟩ := ksRoEntries_bounds e he
  exact mem_at_disj_of_hi (p1 := 0#64) (bs1 := [0]) (p2 := e.2.1) (bs2 := e.2.2)
    (by simp; omega) (by omega)

private theorem union_inter_empty {a b c : Mem 64}
    (ha : a.inter c = ∅) (hb : b.inter c = ∅) : (a.union b).inter c = ∅ :=
  mem_inter_empty_iff.mpr fun k hk1 hk2 => by
    rcases ExtHashMap.mem_union_iff.mp hk1 with h1 | h2
    · exact mem_inter_empty_iff.mp ha k h1 hk2
    · exact mem_inter_empty_iff.mp hb k h2 hk2

/-- Non-vacuous witness: inbound `bssl_tls13_rotate_traffic_key(hs, 1)` on concrete
`sampleDirtyHs` with `key_update_count = 32` (`BSSL_MAX_KEY_UPDATES`) returns `0#32` without
mutating `hs`, matching `Spec.ksRotateTrafficKey_max_reject`. -/
public theorem bssl_tls13_rotate_traffic_key_cap_nonvacuous (Γ : Env) (Ψ : CodeSpecEnv)
    (hExpand : Γ.Has "bssl_hs_expand_empty" (bsslHsExpandEmptySpec concreteKeyScheduleRo))
    (hMemcpy : Γ.Has "bssl_memcpy_u8" bsslMemcpyU8FlexSpec)
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hSetRead : ∀ (meth : SSL_PROTOCOL_METHOD) (mp : BitVec 64) (R_ro : Mem 64 → Prop),
      (Eq (meth.At mp) ⋆ R_ro) concreteKeyScheduleRo.mem →
      CodeHas Ψ meth.set_read_state (bsslTls13SetReadStateSpec concreteKeyScheduleRo))
    (hSetWrite : ∀ (meth : SSL_PROTOCOL_METHOD) (mp : BitVec 64) (R_ro : Mem 64 → Prop),
      (Eq (meth.At mp) ⋆ R_ro) concreteKeyScheduleRo.mem →
      CodeHas Ψ meth.set_write_state (bsslTls13SetWriteStateSpec concreteKeyScheduleRo)) :
    let hs := sampleDirtyHs 0x1301#16 32#8 16#8 32#32 0#64
    let m0 := (hs.At 0x200000#64).union (([0] : List UInt8).At 0#64)
    Func.wpRoInd concreteKeyScheduleRo Γ Ψ bssl_tls13_rotate_traffic_key_body
      (0x200000#64, 1#32, ()) m0 (fun r m' => r = (0#32, ()) ∧ m' = m0) (fun _ _ _ _ => False) ∧
    Spec.ksRotateTrafficKey (hsToKsState .aes128GcmSha256 hs) true hs.key_update_count.toNat =
      none := by
  dsimp only
  let hs := sampleDirtyHs 0x1301#16 32#8 16#8 32#32 0#64
  refine ⟨bssl_tls13_rotate_traffic_key_wp concreteKeyScheduleRo Γ Ψ concreteKeyScheduleRo_ok
    hExpand hMemcpy hMemzero hSetRead hSetWrite _ _ _ _ ?_,
    Spec.ksRotateTrafficKey_max_reject _ true _ (by decide)⟩
  dsimp only [bsslTls13RotateTrafficKeySpec]
  rw [ite_eq_right (by decide : (0x200000#64 : BitVec 64) ≠ 0#64)]
  have hdisj_hs : (hs.At 0x200000#64).inter concreteKeyScheduleRo.mem = ∅ :=
    ks_ro_disj_of_hi (by decide) (by rw [SSL_HANDSHAKE.toBytes_length]; decide)
  have hdisj_0 : (hs.At 0x200000#64).inter (([0] : List UInt8).At 0#64) = ∅ := by
    have h1 := mem_at_disj_of_hi (p1 := 0#64) (bs1 := [0]) (p2 := 0x200000#64) (bs2 := hs.toBytes)
      (by decide) (by rw [SSL_HANDSHAKE.toBytes_length]; decide)
    exact mem_inter_empty_iff.mpr fun k hk1 hk2 => mem_inter_empty_iff.mp h1 k hk2 hk1
  have hm0 : (Eq (hs.At 0x200000#64) ⋆ region 0#64 1 ⋆ emp)
      ((hs.At 0x200000#64).union (([0] : List UInt8).At 0#64)) := by
    rw [sep_emp]
    exact sep_iff.mpr ⟨_, _, rfl, hdisj_0, rfl, ⟨[0], rfl, rfl⟩⟩
  refine ⟨hs, emp, union_inter_empty hdisj_hs ks_ro_disj_null, hm0, ?_⟩
  rw [ite_eq_right (by decide : hs.method ≠ 0#64),
    ite_eq_left ⟨by decide, by decide⟩]
  exact ⟨rfl, rfl⟩

/-- Non-vacuous witness: `bssl_tls13_finished_mac` on concrete `sampleDirtyHs` and
`concreteKeyScheduleRo` returns `1#32`, writes `*out_len = 32#64`, and outputs exact
`Spec.ksFinishedMac` bytes. -/
public theorem bssl_tls13_finished_mac_nonvacuous (Γ : Env) (Ψ : CodeSpecEnv)
    (hExpand : Γ.Has "bssl_hs_expand_empty" (bsslHsExpandEmptySpec concreteKeyScheduleRo))
    (hGetHash : Γ.Has "bssl_transcript_get_hash" bsslTranscriptGetHashSpec)
    (hHmac256 : Γ.Has "hmac_sha256" HmacHkdf.hmacSha256Spec)
    (hHmac384 : Γ.Has "hmac_sha384" Sha384.hmacSha384Spec)
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec) :
    let hs := sampleDirtyHs 0x1301#16 32#8 16#8 0#32 0#64
    let m0 := (((hs.At 0x200000#64).union ((List.replicate 32 0).At 0x300000#64)).union
      ((Int.toBytes 8 (0#64).toInt).At 0x300100#64)).union (([0] : List UInt8).At 0#64)
    let th := Tls13Hash.sha256.emptyHash
    let mac := Spec.ksFinishedMac (hsToKsState .aes128GcmSha256 hs) true th
    mac.length = 32 ∧
    Func.wpRoInd concreteKeyScheduleRo Γ Ψ bssl_tls13_finished_mac_body
      (0x200000#64, 0x300000#64, 0x300100#64, 1#32, ()) m0
      (fun r m' => r = (1#32, ()) ∧
        (Eq (hs.At 0x200000#64) ⋆ Eq (mac.At 0x300000#64) ⋆ cell (t := i64) 0x300100#64 32#64 ⋆
          region 0#64 1 ⋆ emp) m')
      (fun _ _ _ _ => False) := by
  dsimp only
  let hs := sampleDirtyHs 0x1301#16 32#8 16#8 0#32 0#64
  refine ⟨Spec.ksFinishedMac_length _ true _,
    bssl_tls13_finished_mac_wp concreteKeyScheduleRo Γ Ψ concreteKeyScheduleRo_ok
      hExpand hGetHash hHmac256 hHmac384 hMemzero _ _ _ _ ?_⟩
  dsimp only [bsslTls13FinishedMacSpec]
  have hd_hs_out : (hs.At 0x200000#64).inter ((List.replicate 32 0).At 0x300000#64) = ∅ :=
    mem_at_disj_of_hi (by rw [SSL_HANDSHAKE.toBytes_length]; decide) (by decide)
  have hd_ho_len : ((hs.At 0x200000#64).union ((List.replicate 32 0).At 0x300000#64)).inter
      ((Int.toBytes 8 (0#64).toInt).At 0x300100#64) = ∅ :=
    union_inter_empty
      (mem_at_disj_of_hi (by rw [SSL_HANDSHAKE.toBytes_length]; decide) (by decide))
      (mem_at_disj_of_hi (by decide) (by decide))
  have hd_hol_0 : (((hs.At 0x200000#64).union ((List.replicate 32 0).At 0x300000#64)).union
      ((Int.toBytes 8 (0#64).toInt).At 0x300100#64)).inter (([0] : List UInt8).At 0#64) = ∅ := by
    have h1 := mem_at_disj_of_hi (p1 := 0#64) (bs1 := [0]) (p2 := 0x200000#64) (bs2 := hs.toBytes)
      (by decide) (by rw [SSL_HANDSHAKE.toBytes_length]; decide)
    have h2 := mem_at_disj_of_hi (p1 := 0#64) (bs1 := [0]) (p2 := 0x300000#64)
      (bs2 := List.replicate 32 0) (by decide) (by decide)
    have h3 := mem_at_disj_of_hi (p1 := 0#64) (bs1 := [0]) (p2 := 0x300100#64)
      (bs2 := Int.toBytes 8 (0#64).toInt) (by decide) (by decide)
    refine union_inter_empty (union_inter_empty ?_ ?_) ?_
    · exact mem_inter_empty_iff.mpr fun k hk1 hk2 => mem_inter_empty_iff.mp h1 k hk2 hk1
    · exact mem_inter_empty_iff.mpr fun k hk1 hk2 => mem_inter_empty_iff.mp h2 k hk2 hk1
    · exact mem_inter_empty_iff.mpr fun k hk1 hk2 => mem_inter_empty_iff.mp h3 k hk2 hk1
  have hdisj_ro : ((((hs.At 0x200000#64).union ((List.replicate 32 0).At 0x300000#64)).union
      ((Int.toBytes 8 (0#64).toInt).At 0x300100#64)).union (([0] : List UInt8).At 0#64)).inter
      concreteKeyScheduleRo.mem = ∅ :=
    union_inter_empty (union_inter_empty (union_inter_empty
      (ks_ro_disj_of_hi (by decide) (by rw [SSL_HANDSHAKE.toBytes_length]; decide))
      (ks_ro_disj_of_hi (by decide) (by decide)))
      (ks_ro_disj_of_hi (by decide) (by decide))) ks_ro_disj_null
  have hm0 : (Eq (hs.At 0x200000#64) ⋆ region 0x300000#64 32 ⋆
      cell (t := i64) 0x300100#64 0#64 ⋆ region 0#64 1 ⋆ emp)
      ((((hs.At 0x200000#64).union ((List.replicate 32 0).At 0x300000#64)).union
        ((Int.toBytes 8 (0#64).toInt).At 0x300100#64)).union (([0] : List UInt8).At 0#64)) := by
    rw [sep_emp]
    have h_ho : (Eq (hs.At 0x200000#64) ⋆ region 0x300000#64 32)
        ((hs.At 0x200000#64).union ((List.replicate 32 0).At 0x300000#64)) :=
      sep_iff.mpr ⟨_, _, rfl, hd_hs_out, rfl, ⟨List.replicate 32 0, rfl, rfl⟩⟩
    have h_hol : (Eq (hs.At 0x200000#64) ⋆ region 0x300000#64 32 ⋆
        cell (t := i64) 0x300100#64 0#64)
        (((hs.At 0x200000#64).union ((List.replicate 32 0).At 0x300000#64)).union
          ((Int.toBytes 8 (0#64).toInt).At 0x300100#64)) :=
      sep_iff.mpr ⟨_, _, rfl, hd_ho_len, h_ho, by rw [cell_i64_eq]; rfl⟩
    exact sep_iff.mpr ⟨_, _, rfl, hd_hol_0, h_hol, ⟨[0], rfl, rfl⟩⟩
  refine ⟨hs, some Tls13Hash.sha256.emptyHash, 0#64, emp, hdisj_ro, hm0, ?_⟩
  dsimp only [hs, sampleDirtyHs, cipherIdToCipher?]
  exact ⟨rfl, Tls13Hash.emptyHash_length .sha256, fun m' hm' => ⟨rfl, hm'⟩⟩

/-- Non-vacuous witness: `bssl_tls13_fail_closed` on `sampleDirtyHs` (with non-zero secrets and a
4-byte `transcript.buffer` at `0x400000`) zeroes EVERY ONE of the 19 struct buffers AND the
external `transcript.buffer`, sets `dead = 1#8`, `state = 255#32`, `wait = 0#32`,
`last_alert = 20#32`, `hrr_cookie_len = 0#16`, cleans up both AEAD contexts, and satisfies
`Spec.ksAllZero`. -/
public theorem bssl_tls13_fail_closed_nonvacuous (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    (hMemzero : Γ.Has "bssl_memzero_u8" bsslMemzeroU8Spec)
    (hAeadClean : Γ.Has "bssl_aead_ctx_cleanup" bsslAeadCtxCleanupSpec) :
    let hs := sampleDirtyHs 0x1301#16 32#8 16#8 5#32 0x400000#64
    let m0 := (hs.At 0x200000#64).union (([1, 2, 3, 4] : List UInt8).At 0x400000#64)
    let hs' := hsFailClosed hs 20#32
    Spec.ksAllZero (hsToKsState .aes128GcmSha256 hs') ∧
    hs'.dead = 1#8 ∧ hs'.state = 255#32 ∧ hs'.wait = 0#32 ∧ hs'.last_alert = 20#32 ∧
    c0ArrBytes hs'.secret = List.replicate 48 0 ∧
    c0ArrBytes hs'.ecdhe_private = List.replicate 32 0 ∧
    hs'.transcript.hash.toBytes = List.replicate 208 0 ∧
    Func.wpRoInd ro Γ Ψ bssl_tls13_fail_closed_body (0x200000#64, 20#32, ()) m0
      (fun _ m' => (Eq (hs'.At 0x200000#64) ⋆ Eq ((List.replicate 4 0).At 0x400000#64) ⋆ emp) m')
      (fun _ _ _ _ => False) := by
  dsimp only
  have hzero := hsFailClosed_all_secrets_zero (sampleDirtyHs 0x1301#16 32#8 16#8 5#32 0x400000#64)
    20#32
  have hks := (hsFailClosed_refines_zeroizeKs .aes128GcmSha256
    (sampleDirtyHs 0x1301#16 32#8 16#8 5#32 0x400000#64) 20#32).2
  refine ⟨hks, hzero.2.2.1, hzero.1, hzero.2.1, hzero.2.2.2.1, hzero.2.2.2.2.2.2.2.2.2.2.1,
    hzero.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
    hzero.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2,
    bssl_tls13_fail_closed_wp ro Γ Ψ hMemzero hAeadClean _ _ _ _ ?_⟩
  dsimp only [bsslTls13FailClosedSpec]
  rw [ite_eq_right (by decide : (0x200000#64 : BitVec 64) ≠ 0#64)]
  refine ⟨sampleDirtyHs 0x1301#16 32#8 16#8 5#32 0x400000#64, emp, ?_⟩
  rw [ite_eq_left ⟨by decide, by decide⟩]
  have hd : ((sampleDirtyHs 0x1301#16 32#8 16#8 5#32 0x400000#64).At 0x200000#64).inter
      (([1, 2, 3, 4] : List UInt8).At 0x400000#64) = ∅ :=
    mem_at_disj_of_hi (by rw [SSL_HANDSHAKE.toBytes_length]; decide) (by decide)
  have hm0 : (Eq ((sampleDirtyHs 0x1301#16 32#8 16#8 5#32 0x400000#64).At 0x200000#64) ⋆
      region 0x400000#64 4 ⋆ emp)
      (((sampleDirtyHs 0x1301#16 32#8 16#8 5#32 0x400000#64).At 0x200000#64).union
        (([1, 2, 3, 4] : List UInt8).At 0x400000#64)) := by
    rw [sep_emp]
    exact sep_iff.mpr ⟨_, _, rfl, hd, rfl, ⟨[1, 2, 3, 4], rfl, rfl⟩⟩
  exact ⟨hm0, fun m' hm' => hm'⟩

/-! ## 6. `<= std3` Guards (All Exported Theorems) -/

#assert_std3 hsFailClosed_all_secrets_zero
#assert_std3 hsFailClosed_refines_zeroizeKs
#assert_std3 bssl_tls13_derive_handshake_secrets_wp
#assert_std3 bssl_tls13_derive_application_secrets_wp
#assert_std3 bssl_tls13_derive_resumption_secret_wp
#assert_std3 bssl_tls13_rotate_traffic_key_wp
#assert_std3 bssl_tls13_finished_mac_wp
#assert_std3 bssl_tls13_fail_closed_wp
#assert_std3 concreteKeyScheduleRo_ok
#assert_std3 bssl_ks_valid_cipher_nonvacuous
#assert_std3 bssl_tls13_rotate_traffic_key_cap_nonvacuous
#assert_std3 bssl_tls13_finished_mac_nonvacuous
#assert_std3 bssl_tls13_fail_closed_nonvacuous

end

end LeanQbe.T.Examples.BoringSsl.Proofs.KeyScheduleOps
