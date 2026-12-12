module

public import LeanQbe.T.Examples.Crypto.X25519.BoringSslProgram
public import LeanQbe.T.Examples.Crypto.X25519.Proofs
public import LeanQbe.T.Examples.Crypto.CtKit
import LeanQbe.T.Examples.Native.Curve25519Limbs
import LeanQbe.T.WPGenLemmas
import LeanQbe.T.WPGenConjLemmas
import LeanQbe.T.FlatLemmas

/-!
# BoringSSL-Fidelity X25519 Functional + DOIT Constant-Time Proofs (`BoringSslProofs`)

Proves end-to-end functional correctness (`<= std3`, `0` `sorry`) and DOIT constant-time
noninterference across the complete 15-function BoringSSL-fidelity module `x25519BsslMod`:
1. **Functional WP Proofs & `ModuleOk`**:
   - `x25519Ecdh_correct` (`"X25519"`): canonical RFC 7748 output + branchless all-zero rejection.
   - `x25519EcdhBytes_correct` (`"x25519_ecdh_bytes"`): 6-arg byte-buffer wrapper matching
     `x25519EcdhSpec`.
   - `x25519PubFromPriv_correct` (`"X25519_public_from_private"`): `Expr.stackalloc` 32B basepoint
     `u = 9` + stack reclamation.
   - `x25519PubFromPrivBytes_correct` (`"x25519_public_from_private_bytes"`): 4-arg byte-buffer
     wrapper matching `x25519PublicFromPrivateSpec`.
   - `x25519BsslMod_ok : ModuleOk x25519BsslEnv x25519BsslMod`.
2. **DOIT Constant-Time `ObsSem.ct`, `Func.IsCT`, Noninterference, & Conjoined `wp_and_ct`**:
   - Extended `x25519BsslCtEnv` and `x25519BsslMod_ct_ok` across all 15 functions.
   - `x25519Bytes_isCT` + `x25519Bytes_ct_noninterference`.
   - `x25519Ecdh_isCT` + `x25519Ecdh_ct_noninterference` + `x25519Ecdh_wp_and_ct`.
   - `x25519EcdhBytes_isCT` + `x25519EcdhBytes_ct_noninterference` + `x25519EcdhBytes_wp_and_ct`.
   - Stack-parametric `x25519PubFromPriv_ct` and `x25519PubFromPrivBytes_ct`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.X25519

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.Native LeanQbe.T.SemExt LeanQbe.T.ProofUtil
open LeanQbe.T.Examples.Bignum LeanQbe.T.Examples.Native.Curve25519Limbs
open LeanQbe.T.Examples.Crypto.Curve25519 (CtPureStep load4K_ct callPure4_ct callPure5_ct
  callFeBinPtK_ct callFeInv_ct clampScalar4K_ct decodeU4K_ct extractBit4K_ct ct_countdown_jnz)
open LeanQbe.T.Examples.FiatCrypto.Kit (store4K_ct)

/-! ## 1. Functional Specifications & Extended Environment (`x25519BsslEnv`) -/

/-- Functional WP specification for BoringSSL `X25519(out, pscalar, pu) -> rc`. -/
@[expose] public def x25519EcdhSpec_wp : Spec [i64, i64, i64] [i64] :=
  fun (out, pscalar, pu, ()) m Q _ =>
    ∃ (ss us out0 : List (BitVec 64)) (R : Mem 64 → Prop),
      ss.length = 4 ∧ us.length = 4 ∧ out0.length = 4 ∧
      (array64 out out0 ⋆ array64 pscalar ss ⋆ array64 pu us ⋆ R) m ∧
      ∀ (rc : BitVec 64) (rs : List (BitVec 64)) m',
        rs.length = 4 →
        limbsVal rs = x25519Nat (limbsVal ss) (limbsVal us) →
        limbsVal rs < p25519 →
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔ limbsVal rs ≠ 0) →
        (rc = 0#64 ↔ limbsVal rs = 0) →
        (array64 out rs ⋆ array64 pscalar ss ⋆ array64 pu us ⋆ R) m' →
        Q (rc, ()) m'

/-- Functional WP specification for 6-arg
`x25519_ecdh_bytes(pscalar, slen, pu, ulen, pout, olen)`. -/
@[expose] public def x25519EcdhBytesSpec_wp : Spec [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (pscalar, slen, pu, ulen, pout, olen, ()) m Q _ =>
    ∃ (sBs uBs out0Bs : List UInt8) (R : Mem 64 → Prop),
      sBs.length ≤ maxNativeArenaBytes ∧
      uBs.length ≤ maxNativeArenaBytes ∧
      out0Bs.length ≤ maxNativeArenaBytes ∧
      (Eq (sBs.At pscalar) ⋆ Eq (uBs.At pu) ⋆ Eq (out0Bs.At pout) ⋆ R) m ∧
      slen = BitVec.ofNat 64 sBs.length ∧
      ulen = BitVec.ofNat 64 uBs.length ∧
      olen = BitVec.ofNat 64 out0Bs.length ∧
      ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
        outBs.length = out0Bs.length →
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔
          sBs.length = 32 ∧ uBs.length = 32 ∧ out0Bs.length = 32 ∧
          x25519EcdhSpec sBs uBs = some outBs) →
        (sBs.length = 32 ∧ uBs.length = 32 ∧ out0Bs.length = 32 →
          outBs = x25519Spec sBs uBs ∧
          (rc = 1#64 ↔ (x25519EcdhSpec sBs uBs).isSome = true) ∧
          (rc = 0#64 ↔ x25519EcdhSpec sBs uBs = none)) →
        (¬(sBs.length = 32 ∧ uBs.length = 32 ∧ out0Bs.length = 32) →
          rc = 0#64 ∧ outBs = out0Bs) →
        (Eq (outBs.At pout) ⋆ Eq (sBs.At pscalar) ⋆ Eq (uBs.At pu) ⋆ R) m' →
        Q (rc, ()) m'

/-- Functional WP specification for BoringSSL `X25519_public_from_private(out, ppriv)`. -/
@[expose] public def x25519PubFromPrivSpec_wp : Spec [i64, i64] [] :=
  fun (out, ppriv, ()) m Q _ =>
    ∃ (ss out0 : List (BitVec 64)) (R : Mem 64 → Prop),
      ss.length = 4 ∧ out0.length = 4 ∧
      (array64 out out0 ⋆ array64 ppriv ss ⋆ R) m ∧
      ∀ (rs : List (BitVec 64)) m',
        rs.length = 4 →
        limbsVal rs = x25519Nat (limbsVal ss) 9 →
        limbsVal rs < p25519 →
        (array64 out rs ⋆ array64 ppriv ss ⋆ R) m' →
        Q () m'

/-- Functional WP specification for 4-arg `x25519_public_from_private_bytes`. -/
@[expose] public def x25519PubFromPrivBytesSpec_wp : Spec [i64, i64, i64, i64] [i64] :=
  fun (ppriv, slen, pout, olen, ()) m Q _ =>
    ∃ (sBs out0Bs : List UInt8) (R : Mem 64 → Prop),
      sBs.length ≤ maxNativeArenaBytes ∧
      out0Bs.length ≤ maxNativeArenaBytes ∧
      (Eq (sBs.At ppriv) ⋆ Eq (out0Bs.At pout) ⋆ R) m ∧
      slen = BitVec.ofNat 64 sBs.length ∧
      olen = BitVec.ofNat 64 out0Bs.length ∧
      ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
        outBs.length = out0Bs.length →
        (rc = 0#64 ∨ rc = 1#64) →
        (rc = 1#64 ↔ sBs.length = 32 ∧ out0Bs.length = 32) →
        (rc = 1#64 → outBs = x25519PublicFromPrivateSpec sBs) →
        (rc = 0#64 → outBs = out0Bs) →
        (Eq (outBs.At pout) ⋆ Eq (sBs.At ppriv) ⋆ R) m' →
        Q (rc, ()) m'

/-- Extended 15-function functional environment for `x25519BsslMod`. -/
@[expose] public def x25519BsslEnv : Env
  | "X25519", [.bits 64, .bits 64, .bits 64], [.bits 64] => x25519EcdhSpec_wp
  | "x25519_ecdh_bytes",
      [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      x25519EcdhBytesSpec_wp
  | "X25519_public_from_private", [.bits 64, .bits 64], [] => x25519PubFromPrivSpec_wp
  | "x25519_public_from_private_bytes",
      [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
      x25519PubFromPrivBytesSpec_wp
  | f, as, bs => x25519Env f as bs

/-! ## 2. Arithmetic & Memory Helpers -/

private theorem bv64_or_eq_zero_iff (a b : BitVec 64) :
    (a ||| b) = 0#64 ↔ a = 0#64 ∧ b = 0#64 := by
  constructor
  · intro h
    constructor
    · apply BitVec.eq_of_getElem_eq
      intro i hi
      have := congrArg (fun x : BitVec 64 => x[i]) h
      simp only [BitVec.getElem_or, BitVec.getElem_zero, Bool.or_eq_false_iff] at this ⊢
      exact this.1
    · apply BitVec.eq_of_getElem_eq
      intro i hi
      have := congrArg (fun x : BitVec 64 => x[i]) h
      simp only [BitVec.getElem_or, BitVec.getElem_zero, Bool.or_eq_false_iff] at this ⊢
      exact this.2
  · rintro ⟨rfl, rfl⟩
    simp

private theorem limbsVal4_eq_zero_iff (o0 o1 o2 o3 : BitVec 64) :
    limbsVal [o0, o1, o2, o3] = 0 ↔ ((o0 ||| o1) ||| (o2 ||| o3)) = 0#64 := by
  rw [bv64_or_eq_zero_iff, bv64_or_eq_zero_iff, bv64_or_eq_zero_iff]
  simp only [limbsVal, Nat.mul_zero, Nat.add_zero]
  constructor
  · intro h
    have h0 : o0.toNat = 0 := by omega
    have h1 : o1.toNat = 0 := by omega
    have h2 : o2.toNat = 0 := by omega
    have h3 : o3.toNat = 0 := by omega
    exact ⟨⟨BitVec.eq_of_toNat_eq h0, BitVec.eq_of_toNat_eq h1⟩,
      ⟨BitVec.eq_of_toNat_eq h2, BitVec.eq_of_toNat_eq h3⟩⟩
  · rintro ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    rfl

private theorem bv64_ofNat_eq_32_iff {n : Nat} (hn : n ≤ maxNativeArenaBytes) :
    BitVec.ofNat 64 n = (32 : BitVec 64) ↔ n = 32 := by
  have hlt : n < 2 ^ 64 := by unfold maxNativeArenaBytes at hn; omega
  constructor
  · intro h
    have := congrArg BitVec.toNat h
    simpa [Nat.mod_eq_of_lt hlt] using this
  · intro h; subst h; rfl

private theorem limbsVal_base9 : limbsVal [9#64, 0#64, 0#64, 0#64] = 9 := by decide

private theorem littleEndian_rfc7748_base9 : littleEndian rfc7748_base9 = 9 := by decide

private theorem sep_bytes_to_array64_32 {p : BitVec 64} {bs : List UInt8}
    {P : Mem 64 → Prop} {m m_all : Mem 64}
    (hbs : bs.length = 32) (hP : P m) (hm_all : (Eq m ⋆ bytes p bs) m_all) :
    ∃ base0 : List (BitVec 64), base0.length = 4 ∧ (array64 p base0 ⋆ P) m_all := by
  obtain ⟨base0, hlen, _, hAt⟩ :=
    Curve25519.eq_At_to_array64_littleEndian 4 (by decide) hbs (p := p)
  have hbytes : bytes p bs = array64 p base0 := by
    funext m'
    change (bs.At p = m') = array64 p base0 m'
    rw [← hAt]
  rw [hbytes] at hm_all
  have hm1 : (P ⋆ array64 p base0) m_all :=
    sep_mono (fun _ heq => heq ▸ hP) hm_all
  exact ⟨base0, hlen, sep_ac hm1⟩

private theorem list4_eq {α : Type} {xs : List α} (h : xs.length = 4) :
    ∃ a b c d, xs = [a, b, c, d] := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | _⟩⟩⟩⟩ <;> simp at h
  exact ⟨a, b, c, d, rfl⟩

private theorem array64_reclaim_region32 {p : BitVec 64} {xs : List (BitVec 64)}
    {P : Mem 64 → Prop} {m_out : Mem 64}
    (hxs : xs.length = 4) (hm : (array64 p xs ⋆ P) m_out) :
    ∃ m', (Eq m' ⋆ region p 32) m_out ∧ P m' := by
  have hm' : (P ⋆ array64 p xs) m_out := sep_ac hm
  rw [sep_iff] at hm'
  obtain ⟨m1, m2, hu, hd, hP, hA⟩ := hm'
  have hreg : region p 32 m2 := by
    rw [Curve25519.array64_eq_bytes_pred p xs (by omega)] at hA
    exact ⟨bytes64 xs, by rw [bytes64_length, hxs], hA.symm⟩
  exact ⟨m1, sep_iff.mpr ⟨m1, m2, hu, hd, rfl, hreg⟩, hP⟩

/-! ## 3. Functional WP Proofs & Closed `ModuleOk` (`x25519BsslMod_ok`) -/

/-- Functional correctness of BoringSSL `X25519(out, pscalar, pu) -> rc`. -/
public theorem x25519Ecdh_correct (Γ : Env)
    (hSc : ∀ args m Q X, x25519ScalarmultSpec args m Q X →
      Γ "x25519_scalarmult" [i64, i64, i64] [] args m Q X) :
    ∀ args m Q X, x25519EcdhSpec_wp args m Q X →
      Func.spec Γ x25519EcdhBody args m Q X := by
  rintro ⟨out, pscalar, pu, ⟨⟩⟩ m Q X ⟨ss, us, out0, R, hss, hus, hout0, hm, hQ⟩
  dsimp only [Func.spec, Func.wp, x25519EcdhBody, wp, vals, Arg.val]
  let P : Post [] := fun _ m' =>
    ∃ rs : List (BitVec 64),
      rs.length = 4 ∧
      limbsVal rs = x25519Nat (limbsVal ss) (limbsVal us) ∧
      limbsVal rs < p25519 ∧
      (array64 out rs ⋆ array64 pscalar ss ⋆ array64 pu us ⋆ R) m'
  refine ⟨P, fun _ _ _ _ => False,
    hSc (out, pscalar, pu, ()) m P _
      ⟨ss, us, out0, R, hss, hus, hout0, hm,
        fun rs m' hrs hval hlt hm' => ⟨rs, hrs, hval, hlt, hm'⟩⟩,
    fun _ m' ⟨rs, hrs, hval, hlt, hm'⟩ => ?_,
    fun _ _ _ _ hx => nomatch hx⟩
  obtain ⟨o0, o1, o2, o3, rfl⟩ := list4_eq hrs
  refine load4K_spec o0 o1 o2 o3
    (sep_ac hm' : (array64 out [o0, o1, o2, o3] ⋆ (array64 pscalar ss ⋆ array64 pu us ⋆ R)) m') ?_
  t_wp_unfold
  let all : BitVec 64 := (o0 ||| o1) ||| (o2 ||| o3)
  have hzeroIff : limbsVal [o0, o1, o2, o3] = 0 ↔ all = 0#64 :=
    limbsVal4_eq_zero_iff o0 o1 o2 o3
  by_cases hall : all = 0#64
  · rw [show (if ¬(o0 ||| o1 ||| (o2 ||| o3)) = 0 then (1 : BitVec 64) else 0) = 0#64 by
      change (if ¬all = 0#64 then (1 : BitVec 64) else 0) = 0#64; simp [hall]]
    exact hQ 0#64 [o0, o1, o2, o3] m' rfl hval hlt (Or.inl rfl)
      ⟨fun h => absurd h (by decide), fun hne0 => absurd (hzeroIff.mpr hall) hne0⟩
      ⟨fun _ => hzeroIff.mpr hall, fun _ => rfl⟩ hm'
  · rw [show (if ¬(o0 ||| o1 ||| (o2 ||| o3)) = 0 then (1 : BitVec 64) else 0) = 1#64 by
      change (if ¬all = 0#64 then (1 : BitVec 64) else 0) = 1#64; simp [hall]]
    have hnz : limbsVal [o0, o1, o2, o3] ≠ 0 := fun h0 => hall (hzeroIff.mp h0)
    exact hQ 1#64 [o0, o1, o2, o3] m' rfl hval hlt (Or.inr rfl)
      ⟨fun _ => hnz, fun _ => rfl⟩
      ⟨fun h => absurd h (by decide), fun h0 => absurd h0 hnz⟩ hm'

/-- Functional correctness of 6-arg `x25519_ecdh_bytes(pscalar, slen, pu, ulen, pout, olen)`. -/
public theorem x25519EcdhBytes_correct (Γ : Env)
    (hEcdh : ∀ args m Q X, x25519EcdhSpec_wp args m Q X →
      Γ "X25519" [i64, i64, i64] [i64] args m Q X) :
    ∀ args m Q X, x25519EcdhBytesSpec_wp args m Q X →
      Func.spec Γ x25519EcdhBytesBody args m Q X := by
  rintro ⟨pscalar, slen, pu, ulen, pout, olen, ⟨⟩⟩ m Q X
    ⟨sBs, uBs, out0Bs, R, hleS, hleU, hleO, hm, rfl, rfl, rfl, hQ⟩
  dsimp only [Func.spec, Func.wp, x25519EcdhBytesBody]
  t_wp_unfold
  refine ⟨fun hoks => ?_, fun hoks => ?_⟩
  · have hlenS : sBs.length = 32 := (bv64_ofNat_eq_32_iff hleS).mp hoks
    refine ⟨fun hoku => ?_, fun hoku => ?_⟩
    · have hlenU : uBs.length = 32 := (bv64_ofNat_eq_32_iff hleU).mp hoku
      refine ⟨fun hoko => ?_, fun hoko => ?_⟩
      · have hlenO : out0Bs.length = 32 := (bv64_ofNat_eq_32_iff hleO).mp hoko
        obtain ⟨ss, hss, hvalS, hAtS⟩ :=
          Curve25519.eq_At_to_array64_littleEndian 4 (by decide) hlenS (p := pscalar)
        obtain ⟨us, hus, hvalU, hAtU⟩ :=
          Curve25519.eq_At_to_array64_littleEndian 4 (by decide) hlenU (p := pu)
        obtain ⟨out0, hout0, _, hAtO⟩ :=
          Curve25519.eq_At_to_array64_littleEndian 4 (by decide) hlenO (p := pout)
        have hm' : (array64 pout out0 ⋆ array64 pscalar ss ⋆ array64 pu us ⋆ R) m := by
          rw [← hAtS, ← hAtU, ← hAtO]; exact sep_ac hm
        dsimp only [wp, vals, Arg.val]
        let P : Post [i64] := fun (rc, ()) m' =>
          ∃ rs : List (BitVec 64),
            rs.length = 4 ∧
            limbsVal rs = x25519Nat (limbsVal ss) (limbsVal us) ∧
            limbsVal rs < p25519 ∧
            (rc = 0#64 ∨ rc = 1#64) ∧
            (rc = 1#64 ↔ limbsVal rs ≠ 0) ∧
            (rc = 0#64 ↔ limbsVal rs = 0) ∧
            (array64 pout rs ⋆ array64 pscalar ss ⋆ array64 pu us ⋆ R) m'
        refine ⟨P, fun _ _ _ _ => False,
          hEcdh (pout, pscalar, pu, ()) m P _
            ⟨ss, us, out0, R, hss, hus, hout0, hm',
              fun rc rs m' hrs hval hlt h01 h1 h0 hm'' =>
                ⟨rs, hrs, hval, hlt, h01, h1, h0, hm''⟩⟩,
          fun ⟨rc, ⟨⟩⟩ m' ⟨rs, hrs, hval, _, h01, h1, h0, hm''⟩ => ?_,
          fun _ _ _ _ hx => nomatch hx⟩
        have hAtRs : array64 pout rs = Eq ((bytes64 rs).At pout) :=
          Curve25519.array64_eq_bytes_pred pout rs (by omega)
        have hmOut :
            (Eq ((bytes64 rs).At pout) ⋆ Eq (sBs.At pscalar) ⋆ Eq (uBs.At pu) ⋆ R) m' := by
          rw [← hAtRs, hAtS, hAtU]; exact sep_ac hm''
        have hbytesEq : bytes64 rs = x25519Spec sBs uBs := by
          apply encodeBytes_injective
          unfold encodeBytes
          rw [bytes64_length, hrs, x25519Spec_length, littleEndian_bytes64, hval, hvalS, hvalU]
          unfold x25519Spec
          rw [littleEndian_encodeUCoordinate, Nat.mod_eq_of_lt (x25519Nat_lt _ _)]
        have hnatEq : limbsVal rs = x25519Nat (littleEndian sBs) (littleEndian uBs) := by
          rw [hval, hvalS, hvalU]
        have h1_isSome : rc = 1#64 ↔ (x25519EcdhSpec sBs uBs).isSome = true := by
          rw [h1, hnatEq, ← x25519EcdhSpec_isSome_iff]
        have h0_none : rc = 0#64 ↔ x25519EcdhSpec sBs uBs = none := by
          rw [h0, hnatEq, ← x25519EcdhSpec_eq_none_iff]
        have h1_some : rc = 1#64 ↔
            sBs.length = 32 ∧ uBs.length = 32 ∧ out0Bs.length = 32 ∧
            x25519EcdhSpec sBs uBs = some (bytes64 rs) := by
          rw [hbytesEq, h1, hnatEq, ← x25519EcdhSpec_eq_some_iff]
          exact ⟨fun hs => ⟨hlenS, hlenU, hlenO, hs⟩, fun ⟨_, _, _, hs⟩ => hs⟩
        exact hQ rc (bytes64 rs) m' (by rw [bytes64_length, hrs, hlenO]) h01 h1_some
          (fun _ => ⟨hbytesEq, h1_isSome, h0_none⟩)
          (fun hbad => absurd ⟨hlenS, hlenU, hlenO⟩ hbad) hmOut
      · have hneO : out0Bs.length ≠ 32 := fun h => hoko ((bv64_ofNat_eq_32_iff hleO).mpr h)
        exact hQ 0#64 out0Bs m rfl (Or.inl rfl)
          ⟨fun h => absurd h (by decide), fun ⟨_, _, h, _⟩ => absurd h hneO⟩
          (fun ⟨_, _, h⟩ => absurd h hneO) (fun _ => ⟨rfl, rfl⟩) (sep_ac hm)
    · have hneU : uBs.length ≠ 32 := fun h => hoku ((bv64_ofNat_eq_32_iff hleU).mpr h)
      exact hQ 0#64 out0Bs m rfl (Or.inl rfl)
        ⟨fun h => absurd h (by decide), fun ⟨_, h, _, _⟩ => absurd h hneU⟩
        (fun ⟨_, h, _⟩ => absurd h hneU) (fun _ => ⟨rfl, rfl⟩) (sep_ac hm)
  · have hneS : sBs.length ≠ 32 := fun h => hoks ((bv64_ofNat_eq_32_iff hleS).mpr h)
    exact hQ 0#64 out0Bs m rfl (Or.inl rfl)
      ⟨fun h => absurd h (by decide), fun ⟨h, _, _, _⟩ => absurd h hneS⟩
      (fun ⟨h, _, _⟩ => absurd h hneS) (fun _ => ⟨rfl, rfl⟩) (sep_ac hm)

/-- Functional correctness of BoringSSL `X25519_public_from_private(out, ppriv)` using
`Expr.stackalloc 32 8`. -/
public theorem x25519PubFromPriv_correct (Γ : Env)
    (hSc : ∀ args m Q X, x25519ScalarmultSpec args m Q X →
      Γ "x25519_scalarmult" [i64, i64, i64] [] args m Q X) :
    ∀ args m Q X, x25519PubFromPrivSpec_wp args m Q X →
      Func.spec Γ x25519PubFromPrivBody args m Q X := by
  rintro ⟨out, ppriv, ⟨⟩⟩ m Q X ⟨ss, out0, R, hss, hout0, hm, hQ⟩
  dsimp only [Func.spec, Func.wp, x25519PubFromPrivBody]
  refine ⟨⟨by decide, by decide, by decide⟩, fun pbase bs _ hbs m_all hm_all done hdone => ?_⟩
  obtain ⟨base0, hbase0, hmAll⟩ := sep_bytes_to_array64_32 hbs hm hm_all
  t_wp_unfold
  refine store4K_spec (old := base0) hbase0 hmAll fun m1 hm1 => ?_
  dsimp only [wp, vals, Arg.val]
  let baseLimbs : List (BitVec 64) := [9#64, 0#64, 0#64, 0#64]
  let P : Post [] := fun _ m_out =>
    ∃ rs : List (BitVec 64),
      rs.length = 4 ∧
      limbsVal rs = x25519Nat (limbsVal ss) 9 ∧
      limbsVal rs < p25519 ∧
      (array64 out rs ⋆ array64 ppriv ss ⋆ array64 pbase baseLimbs ⋆ R) m_out
  refine ⟨P, fun _ _ _ _ => False,
    hSc (out, ppriv, pbase, ()) m1 P _
      ⟨ss, baseLimbs, out0, R, hss, rfl, hout0, sep_ac hm1,
        fun rs m_out hrs hval hlt hm_out =>
          ⟨rs, hrs, by rwa [limbsVal_base9] at hval, hlt, hm_out⟩⟩,
    fun _ m_out ⟨rs, hrs, hval, hlt, hm_out⟩ => ?_,
    fun _ _ _ _ hx => nomatch hx⟩
  obtain ⟨m', hsep, hm'⟩ := array64_reclaim_region32 (p := pbase) (xs := baseLimbs) rfl
    (sep_ac hm_out : (array64 pbase baseLimbs ⋆ (array64 out rs ⋆ array64 ppriv ss ⋆ R)) m_out)
  exact hdone () m_out ⟨m', hsep, hQ rs m' hrs hval hlt hm'⟩

/-- Functional correctness of 4-arg `x25519_public_from_private_bytes(ppriv, slen, pout, olen)`. -/
public theorem x25519PubFromPrivBytes_correct (Γ : Env)
    (hPub : ∀ args m Q X, x25519PubFromPrivSpec_wp args m Q X →
      Γ "X25519_public_from_private" [i64, i64] [] args m Q X) :
    ∀ args m Q X, x25519PubFromPrivBytesSpec_wp args m Q X →
      Func.spec Γ x25519PubFromPrivBytesBody args m Q X := by
  rintro ⟨ppriv, slen, pout, olen, ⟨⟩⟩ m Q X
    ⟨sBs, out0Bs, R, hleS, hleO, hm, rfl, rfl, hQ⟩
  dsimp only [Func.spec, Func.wp, x25519PubFromPrivBytesBody]
  t_wp_unfold
  refine ⟨fun hoks => ?_, fun hoks => ?_⟩
  · have hlenS : sBs.length = 32 := (bv64_ofNat_eq_32_iff hleS).mp hoks
    refine ⟨fun hoko => ?_, fun hoko => ?_⟩
    · have hlenO : out0Bs.length = 32 := (bv64_ofNat_eq_32_iff hleO).mp hoko
      obtain ⟨ss, hss, hvalS, hAtS⟩ :=
        Curve25519.eq_At_to_array64_littleEndian 4 (by decide) hlenS (p := ppriv)
      obtain ⟨out0, hout0, _, hAtO⟩ :=
        Curve25519.eq_At_to_array64_littleEndian 4 (by decide) hlenO (p := pout)
      have hm' : (array64 pout out0 ⋆ array64 ppriv ss ⋆ R) m := by
        rw [← hAtS, ← hAtO]; exact sep_ac hm
      dsimp only [wp, vals, Arg.val]
      let P : Post [] := fun _ m' =>
        ∃ rs : List (BitVec 64),
          rs.length = 4 ∧
          limbsVal rs = x25519Nat (limbsVal ss) 9 ∧
          limbsVal rs < p25519 ∧
          (array64 pout rs ⋆ array64 ppriv ss ⋆ R) m'
      refine ⟨P, fun _ _ _ _ => False,
        hPub (pout, ppriv, ()) m P _
          ⟨ss, out0, R, hss, hout0, hm',
            fun rs m' hrs hval hlt hm'' => ⟨rs, hrs, hval, hlt, hm''⟩⟩,
        fun _ m' ⟨rs, hrs, hval, _, hm''⟩ => ?_,
        fun _ _ _ _ hx => nomatch hx⟩
      have hAtRs : array64 pout rs = Eq ((bytes64 rs).At pout) :=
        Curve25519.array64_eq_bytes_pred pout rs (by omega)
      have hmOut : (Eq ((bytes64 rs).At pout) ⋆ Eq (sBs.At ppriv) ⋆ R) m' := by
        rw [← hAtRs, hAtS]; exact sep_ac hm''
      have hbytesEq : bytes64 rs = x25519PublicFromPrivateSpec sBs := by
        apply encodeBytes_injective
        unfold encodeBytes
        rw [bytes64_length, hrs, x25519PublicFromPrivateSpec, x25519Spec_length,
          littleEndian_bytes64, hval, hvalS]
        unfold x25519Spec
        rw [littleEndian_encodeUCoordinate, littleEndian_rfc7748_base9,
          Nat.mod_eq_of_lt (x25519Nat_lt _ _)]
      exact hQ 1#64 (bytes64 rs) m' (by rw [bytes64_length, hrs, hlenO]) (Or.inr rfl)
        ⟨fun _ => ⟨hlenS, hlenO⟩, fun _ => rfl⟩
        (fun _ => hbytesEq) (fun h => absurd h (by decide)) hmOut
    · have hneO : out0Bs.length ≠ 32 := fun h => hoko ((bv64_ofNat_eq_32_iff hleO).mpr h)
      exact hQ 0#64 out0Bs m rfl (Or.inl rfl)
        ⟨fun h => absurd h (by decide), fun ⟨_, h⟩ => absurd h hneO⟩
        (fun h => absurd h (by decide)) (fun _ => rfl) (sep_ac hm)
  · have hneS : sBs.length ≠ 32 := fun h => hoks ((bv64_ofNat_eq_32_iff hleS).mpr h)
    exact hQ 0#64 out0Bs m rfl (Or.inl rfl)
      ⟨fun h => absurd h (by decide), fun ⟨h, _⟩ => absurd h hneS⟩
      (fun h => absurd h (by decide)) (fun _ => rfl) (sep_ac hm)

/-- Closed `ModuleOk` certificate across all 15 functions in `x25519BsslMod` (`<= std3`). -/
public theorem x25519BsslMod_ok : ModuleOk x25519BsslEnv x25519BsslMod :=
  Module.moduleOk_of_checkAcyclic x25519BsslMod_checkAcyclic
    (fun fn h => by
      simp only [x25519BsslMod, x25519BsslFns, x25519Mod,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl
      · exact feReduce5_wf
      · exact feSqr_wf
      · exact feSqrN_wf
      · exact feMulPt_wf
      · exact feMulA24_wf
      · exact feAddPt_wf
      · exact feSubPt_wf
      · exact feCswap2_wf
      · exact feInv_wf
      · exact x25519Scalarmult_wf
      · exact x25519Bytes_wf
      · exact x25519Ecdh_wf
      · exact x25519EcdhBytes_wf
      · exact x25519PubFromPriv_wf
      · exact x25519PubFromPrivBytes_wf)
    (fun fn h xs m Q X hc => by
      simp only [x25519BsslMod, x25519BsslFns, x25519Mod,
        List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl
      · exact feReduce5_correct x25519BsslEnv xs m Q X hc
      · exact feSqr_correct x25519BsslEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact feSqrN_correct x25519BsslEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact feMulPt_correct x25519BsslEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact feMulA24_correct x25519BsslEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact feAddPt_correct x25519BsslEnv xs m Q X hc
      · exact feSubPt_correct x25519BsslEnv xs m Q X hc
      · exact feCswap2_correct x25519BsslEnv xs m Q X hc
      · exact feInv_correct x25519BsslEnv (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact x25519Scalarmult_correct x25519BsslEnv
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) (fun _ _ _ _ h => h) (fun _ _ _ _ h => h)
          (fun _ _ _ _ h => h) xs m Q X hc
      · exact x25519Bytes_correct x25519BsslEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact x25519Ecdh_correct x25519BsslEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact x25519EcdhBytes_correct x25519BsslEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact x25519PubFromPriv_correct x25519BsslEnv (fun _ _ _ _ h => h) xs m Q X hc
      · exact x25519PubFromPrivBytes_correct x25519BsslEnv (fun _ _ _ _ h => h) xs m Q X hc)

/-! ## 4. DOIT Constant-Time Leakage Traces & Extended `x25519BsslCtEnv` -/

/-- Public leakage trace of BoringSSL `X25519(out, pscalar, pu)` — 0 branches on the secret
shared key! -/
@[expose] public def x25519EcdhPubLeak (pub : X25519Pub) : LeakTrace :=
  [.call "x25519_scalarmult"] ++ x25519PubLeak pub ++ load4Leak pub.out

/-- Valid heap predicate for `X25519` constant-time contract. -/
@[expose] public def x25519BsslValid (pub : X25519Pub) (sec : X25519Sec) : Prop :=
  sec.ss.length = 4 ∧ sec.us.length = 4 ∧ sec.out0.length = 4 ∧
  (array64 pub.out sec.out0 ⋆ array64 pub.pscalar sec.ss ⋆ array64 pub.pu sec.us ⋆ sec.R) sec.m

/-- Public inputs (pointers + buffer lengths) for 6-arg `x25519_bytes` / `x25519_ecdh_bytes`. -/
public structure X25519BytesPub where
  pscalar : BitVec 64
  slen : Nat
  pu : BitVec 64
  ulen : Nat
  pout : BitVec 64
  olen : Nat

/-- Secret witness state for 6-arg `x25519_bytes` / `x25519_ecdh_bytes`. -/
public structure X25519BytesSec where
  sBs : List UInt8
  uBs : List UInt8
  out0Bs : List UInt8
  R : Mem 64 → Prop
  m : Mem 64

/-- Valid heap predicate for 6-arg `x25519_bytes` / `x25519_ecdh_bytes`. -/
@[expose] public def x25519BytesValid (pub : X25519BytesPub) (sec : X25519BytesSec) : Prop :=
  sec.sBs.length = pub.slen ∧ sec.uBs.length = pub.ulen ∧ sec.out0Bs.length = pub.olen ∧
  pub.slen ≤ maxNativeArenaBytes ∧ pub.ulen ≤ maxNativeArenaBytes ∧
  pub.olen ≤ maxNativeArenaBytes ∧
  (Eq (sec.sBs.At pub.pscalar) ⋆ Eq (sec.uBs.At pub.pu) ⋆ Eq (sec.out0Bs.At pub.pout) ⋆ sec.R) sec.m

/-- Public leakage trace of `x25519_bytes` — depends ONLY on public pointers & lengths. -/
@[expose] public def x25519BytesPubLeak (pub : X25519BytesPub) : LeakTrace :=
  if pub.slen == 32 then
    if pub.ulen == 32 then
      if pub.olen == 32 then
        [.branch true, .branch true, .branch true, .call "x25519_scalarmult"] ++
          x25519PubLeak ⟨pub.pout, pub.pscalar, pub.pu⟩
      else [.branch true, .branch true, .branch false]
    else [.branch true, .branch false]
  else [.branch false]

/-- Public leakage trace of `x25519_ecdh_bytes` — depends ONLY on public pointers & lengths
(identical for all valid 32-byte inputs, including low-order points!). -/
@[expose] public def x25519EcdhBytesPubLeak (pub : X25519BytesPub) : LeakTrace :=
  if pub.slen == 32 then
    if pub.ulen == 32 then
      if pub.olen == 32 then
        [.branch true, .branch true, .branch true, .call "X25519"] ++
          x25519EcdhPubLeak ⟨pub.pout, pub.pscalar, pub.pu⟩
      else [.branch true, .branch true, .branch false]
    else [.branch true, .branch false]
  else [.branch false]

/-- Public inputs `(out, ppriv)` for `X25519_public_from_private`. -/
public structure X25519PubFromPrivPub where
  out : BitVec 64
  ppriv : BitVec 64

/-- Stack-parametric leakage trace of `X25519_public_from_private(out, ppriv)` for stack basepoint
address `pbase` (100% independent of secret `priv`!). -/
@[expose] public def x25519PubFromPrivLeak
    (pub : X25519PubFromPrivPub) (pbase : BitVec 64) : LeakTrace :=
  store4Leak pbase ++ [.call "x25519_scalarmult"] ++ x25519PubLeak ⟨pub.out, pub.ppriv, pbase⟩

/-- Public inputs for 4-arg `x25519_public_from_private_bytes`. -/
public structure X25519PubFromPrivBytesPub where
  ppriv : BitVec 64
  slen : Nat
  pout : BitVec 64
  olen : Nat

/-- Stack-parametric leakage trace of `x25519_public_from_private_bytes` (100% independent of
secret `priv`!). -/
@[expose] public def x25519PubFromPrivBytesLeak
    (pub : X25519PubFromPrivBytesPub) (pbase : BitVec 64) : LeakTrace :=
  if pub.slen == 32 then
    if pub.olen == 32 then
      [.branch true, .branch true, .call "X25519_public_from_private"] ++
        x25519PubFromPrivLeak ⟨pub.pout, pub.ppriv⟩ pbase
    else [.branch true, .branch false]
  else [.branch false]

/-- Compositional `ObsSem.ct` specification for `x25519_scalarmult` preserving memory framing. -/
@[expose] public def x25519ScalarmultCtSpec : SpecG LeakTrace [i64, i64, i64] [] :=
  fun (out, pscalar, pu, ()) m tr Q _ =>
    ∃ (ss us out0 : List (BitVec 64)) (R : Mem 64 → Prop),
      ss.length = 4 ∧ us.length = 4 ∧ out0.length = 4 ∧
      (array64 out out0 ⋆ array64 pscalar ss ⋆ array64 pu us ⋆ R) m ∧
      ∀ (rs : List (BitVec 64)) m',
        rs.length = 4 →
        (array64 out rs ⋆ array64 pscalar ss ⋆ array64 pu us ⋆ R) m' →
        Q () m' (tr ++ x25519PubLeak ⟨out, pscalar, pu⟩)

/-- Compositional `ObsSem.ct` specification for `x25519_bytes`. -/
@[expose] public def x25519BytesCtSpec :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (pscalar, slen, pu, ulen, pout, olen, ()) m tr Q _ =>
    ∃ (sBs uBs out0Bs : List UInt8) (R : Mem 64 → Prop),
      sBs.length ≤ maxNativeArenaBytes ∧
      uBs.length ≤ maxNativeArenaBytes ∧
      out0Bs.length ≤ maxNativeArenaBytes ∧
      (Eq (sBs.At pscalar) ⋆ Eq (uBs.At pu) ⋆ Eq (out0Bs.At pout) ⋆ R) m ∧
      slen = BitVec.ofNat 64 sBs.length ∧
      ulen = BitVec.ofNat 64 uBs.length ∧
      olen = BitVec.ofNat 64 out0Bs.length ∧
      ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
        outBs.length = out0Bs.length →
        (Eq (outBs.At pout) ⋆ Eq (sBs.At pscalar) ⋆ Eq (uBs.At pu) ⋆ R) m' →
        Q (rc, ()) m'
          (tr ++ x25519BytesPubLeak ⟨pscalar, sBs.length, pu, uBs.length, pout, out0Bs.length⟩)

/-- Compositional `ObsSem.ct` specification for BoringSSL `X25519(out, pscalar, pu) -> rc`. -/
@[expose] public def x25519EcdhCtSpec : SpecG LeakTrace [i64, i64, i64] [i64] :=
  fun (out, pscalar, pu, ()) m tr Q _ =>
    ∃ (ss us out0 : List (BitVec 64)) (R : Mem 64 → Prop),
      ss.length = 4 ∧ us.length = 4 ∧ out0.length = 4 ∧
      (array64 out out0 ⋆ array64 pscalar ss ⋆ array64 pu us ⋆ R) m ∧
      ∀ (rc : BitVec 64) (rs : List (BitVec 64)) m',
        rs.length = 4 →
        (array64 out rs ⋆ array64 pscalar ss ⋆ array64 pu us ⋆ R) m' →
        Q (rc, ()) m' (tr ++ x25519EcdhPubLeak ⟨out, pscalar, pu⟩)

/-- Compositional `ObsSem.ct` specification for `x25519_ecdh_bytes`. -/
@[expose] public def x25519EcdhBytesCtSpec :
    SpecG LeakTrace [i64, i64, i64, i64, i64, i64] [i64] :=
  fun (pscalar, slen, pu, ulen, pout, olen, ()) m tr Q _ =>
    ∃ (sBs uBs out0Bs : List UInt8) (R : Mem 64 → Prop),
      sBs.length ≤ maxNativeArenaBytes ∧
      uBs.length ≤ maxNativeArenaBytes ∧
      out0Bs.length ≤ maxNativeArenaBytes ∧
      (Eq (sBs.At pscalar) ⋆ Eq (uBs.At pu) ⋆ Eq (out0Bs.At pout) ⋆ R) m ∧
      slen = BitVec.ofNat 64 sBs.length ∧
      ulen = BitVec.ofNat 64 uBs.length ∧
      olen = BitVec.ofNat 64 out0Bs.length ∧
      ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64),
        outBs.length = out0Bs.length →
        (Eq (outBs.At pout) ⋆ Eq (sBs.At pscalar) ⋆ Eq (uBs.At pu) ⋆ R) m' →
        Q (rc, ()) m'
          (tr ++ x25519EcdhBytesPubLeak
            ⟨pscalar, sBs.length, pu, uBs.length, pout, out0Bs.length⟩)

/-- Compositional stack-parametric `ObsSem.ct` specification for `X25519_public_from_private`. -/
@[expose] public def x25519PubFromPrivCtSpec : SpecG LeakTrace [i64, i64] [] :=
  fun (out, ppriv, ()) m tr Q _ =>
    ∃ (ss out0 : List (BitVec 64)) (R : Mem 64 → Prop),
      ss.length = 4 ∧ out0.length = 4 ∧
      (array64 out out0 ⋆ array64 ppriv ss ⋆ R) m ∧
      ∀ (rs : List (BitVec 64)) m' (pbase : BitVec 64),
        rs.length = 4 →
        (array64 out rs ⋆ array64 ppriv ss ⋆ R) m' →
        Q () m' (tr ++ x25519PubFromPrivLeak ⟨out, ppriv⟩ pbase)

/-- Compositional stack-parametric `ObsSem.ct` specification for
`x25519_public_from_private_bytes`. -/
@[expose] public def x25519PubFromPrivBytesCtSpec :
    SpecG LeakTrace [i64, i64, i64, i64] [i64] :=
  fun (ppriv, slen, pout, olen, ()) m tr Q _ =>
    ∃ (sBs out0Bs : List UInt8) (R : Mem 64 → Prop),
      sBs.length ≤ maxNativeArenaBytes ∧
      out0Bs.length ≤ maxNativeArenaBytes ∧
      (Eq (sBs.At ppriv) ⋆ Eq (out0Bs.At pout) ⋆ R) m ∧
      slen = BitVec.ofNat 64 sBs.length ∧
      olen = BitVec.ofNat 64 out0Bs.length ∧
      ∀ (rc : BitVec 64) (outBs : List UInt8) (m' : Mem 64) (pbase : BitVec 64),
        outBs.length = out0Bs.length →
        (Eq (outBs.At pout) ⋆ Eq (sBs.At ppriv) ⋆ R) m' →
        Q (rc, ()) m'
          (tr ++ x25519PubFromPrivBytesLeak ⟨ppriv, sBs.length, pout, out0Bs.length⟩ pbase)

/-- Extended 15-function DOIT constant-time environment for `x25519BsslMod`. -/
@[expose] public def x25519BsslCtEnv : WpEnvG LeakTrace where
  call f as bs :=
    if f == "x25519_scalarmult" then
      match as, bs with
      | [.bits 64, .bits 64, .bits 64], [] => x25519ScalarmultCtSpec
      | a, b => x25519CtEnv.call f a b
    else if f == "x25519_bytes" then
      match as, bs with
      | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
          x25519BytesCtSpec
      | a, b => x25519CtEnv.call f a b
    else if f == "X25519" then
      match as, bs with
      | [.bits 64, .bits 64, .bits 64], [.bits 64] => x25519EcdhCtSpec
      | a, b => x25519CtEnv.call f a b
    else if f == "x25519_ecdh_bytes" then
      match as, bs with
      | [.bits 64, .bits 64, .bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
          x25519EcdhBytesCtSpec
      | a, b => x25519CtEnv.call f a b
    else if f == "X25519_public_from_private" then
      match as, bs with
      | [.bits 64, .bits 64], [] => x25519PubFromPrivCtSpec
      | a, b => x25519CtEnv.call f a b
    else if f == "x25519_public_from_private_bytes" then
      match as, bs with
      | [.bits 64, .bits 64, .bits 64, .bits 64], [.bits 64] =>
          x25519PubFromPrivBytesCtSpec
      | a, b => x25519CtEnv.call f a b
    else x25519CtEnv.call f as bs

/-! ## 5. Compositional `ObsSem.ct` Proofs Across All 15 Functions -/

private theorem x25519BsslFieldCtEnv : Curve25519.FieldCtEnv x25519BsslCtEnv :=
  ⟨fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h,
   fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h, fun _ _ _ _ _ h => h⟩

private theorem x25519CtEnv_refines_bssl : x25519CtEnv.Refines x25519BsslCtEnv := by
  intro f as bs args m tr Q X h
  dsimp only [x25519BsslCtEnv]
  cases h1 : (f == "x25519_scalarmult")
  · cases h2 : (f == "x25519_bytes")
    · cases h3 : (f == "X25519")
      · cases h4 : (f == "x25519_ecdh_bytes")
        · cases h5 : (f == "X25519_public_from_private")
          · cases h6 : (f == "x25519_public_from_private_bytes")
            · exact h
            · rw [eq_of_beq h6] at h; exact False.elim h
          · rw [eq_of_beq h5] at h; exact False.elim h
        · rw [eq_of_beq h4] at h; exact False.elim h
      · rw [eq_of_beq h3] at h; exact False.elim h
    · rw [eq_of_beq h2] at h; exact False.elim h
  · rw [eq_of_beq h1] at h; exact False.elim h

private theorem bsslCallCswap4K_ct {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    {m : Mem 64} {tr : LeakTrace}
    (swapBit a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ na0 na1 na2 na3 nb0 nb1 nb2 nb3,
      wpGen ObsSem.ct x25519BsslCtEnv Q X (k na0 na1 na2 na3 nb0 nb1 nb2 nb3) m
        (tr ++ callCswap4Leak)) :
    wpGen ObsSem.ct x25519BsslCtEnv Q X
      (callCswap4K swapBit a0 a1 a2 a3 b0 b1 b2 b3 k) m tr := by
  unfold callCswap4K
  refine callPure5_ct "fe_cswap2" (fun _ _ _ _ _ h => h) swapBit a0 a1 b0 b1 _
    fun na0 na1 nb0 nb1 => ?_
  refine callPure5_ct "fe_cswap2" (fun _ _ _ _ _ h => h) swapBit a2 a3 b2 b3 _
    fun na2 na3 nb2 nb3 => ?_
  simpa only [callCswap4Leak, List.append_assoc, List.cons_append, List.nil_append]
    using hk na0 na1 na2 na3 nb0 nb1 nb2 nb3

attribute [local irreducible] callCswap4Leak feBinCallLeak feMulA24BodyLeak

local macro "bssl_step_sqr_ct" : tactic => `(tactic|
  refine callPure4_ct "fe_sqr" feSqrBodyLeak x25519BsslFieldCtEnv.sqr
    _ _ _ _ _ fun _ _ _ _ => ?_)
local macro "bssl_step_mul_ct" : tactic => `(tactic|
  refine callFeBinPtK_ct "fe_mul_pt" feMulPtBodyLeak x25519BsslFieldCtEnv.mulPt
    rfl (by assumption) _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ hm => ?_)
local macro "bssl_step_add_ct" : tactic => `(tactic|
  refine callFeBinPtK_ct "fe_add_pt" load4Leak x25519BsslFieldCtEnv.addPt
    rfl (by assumption) _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ hm => ?_)
local macro "bssl_step_sub_ct" : tactic => `(tactic|
  refine callFeBinPtK_ct "fe_sub_pt" load4Leak x25519BsslFieldCtEnv.subPt
    rfl (by assumption) _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ hm => ?_)

private theorem bsslLadderArithK_ct {rs : List Ty} {Q : PostG LeakTrace rs} {X : XPostG LeakTrace}
    {m : Mem 64} {tr : LeakTrace}
    {tmp : BitVec 64} {tmp0 : List (BitVec 64)} {R : Mem 64 → Prop}
    (htmp0 : tmp0.length = 4) (hm0 : (array64 tmp tmp0 ⋆ R) m)
    (x1_0 x1_1 x1_2 x1_3 x2_0 x2_1 x2_2 x2_3 z2_0 z2_1 z2_2 z2_3
      x3_0 x3_1 x3_2 x3_3 z3_0 z3_1 z3_2 z3_3 : BitVec 64)
    (k : BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 →
         BitVec 64 → BitVec 64 → BitVec 64 → BitVec 64 → Expr Val (ContG LeakTrace) rs)
    (hk : ∀ (nx2_0 nx2_1 nx2_2 nx2_3 nz2_0 nz2_1 nz2_2 nz2_3
             nx3_0 nx3_1 nx3_2 nx3_3 nz3_0 nz3_1 nz3_2 nz3_3 : BitVec 64)
            (tmp1 : List (BitVec 64)) m',
      tmp1.length = 4 → (array64 tmp tmp1 ⋆ R) m' →
      wpGen ObsSem.ct x25519BsslCtEnv Q X
        (k nx2_0 nx2_1 nx2_2 nx2_3 nz2_0 nz2_1 nz2_2 nz2_3
           nx3_0 nx3_1 nx3_2 nx3_3 nz3_0 nz3_1 nz3_2 nz3_3) m'
        (tr ++ ladderArithLeak tmp)) :
    wpGen ObsSem.ct x25519BsslCtEnv Q X
      (ladderArithK tmp x1_0 x1_1 x1_2 x1_3 x2_0 x2_1 x2_2 x2_3
        z2_0 z2_1 z2_2 z2_3 x3_0 x3_1 x3_2 x3_3 z3_0 z3_1 z3_2 z3_3 k) m tr := by
  unfold ladderArithK callFeAddK callFeSubK callFeMulK
  refine callFeBinPtK_ct "fe_add_pt" load4Leak x25519BsslFieldCtEnv.addPt
    htmp0 hm0 _ _ _ _ _ _ _ _ _ fun _ _ _ _ _ _ => ?_
  bssl_step_sqr_ct; bssl_step_sub_ct; bssl_step_sqr_ct; bssl_step_sub_ct
  bssl_step_add_ct; bssl_step_sub_ct; bssl_step_mul_ct; bssl_step_mul_ct
  bssl_step_add_ct; bssl_step_sqr_ct; bssl_step_sub_ct; bssl_step_sqr_ct
  bssl_step_mul_ct; bssl_step_mul_ct
  refine callPure4_ct "fe_mul_a24" feMulA24BodyLeak (fun _ _ _ _ _ h => h) _ _ _ _ _
    fun _ _ _ _ => ?_
  bssl_step_add_ct; bssl_step_mul_ct
  rename_i hmF
  have hk' := fun a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3 =>
    hk a0 a1 a2 a3 b0 b1 b2 b3 c0 c1 c2 c3 d0 d1 d2 d3 _ _ rfl hmF
  dsimp only [ladderArithLeak, callFeAddLeak, callFeSubLeak, callFeMulLeak,
    feSqrCallLeak, feMulA24CallLeak] at hk' ⊢
  simpa only [List.append_assoc, List.cons_append, List.nil_append] using
    hk' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _

attribute [local irreducible] ladderLoopLeak ladderArithLeak feSqrCallLeak feMulA24CallLeak

/-- Compositional `ObsSem.ct` proof for `x25519_scalarmult` in `x25519BsslCtEnv` (preserving
output/input memory framing). -/
public theorem x25519Scalarmult_ct :
    ∀ args m tr Q X, x25519ScalarmultCtSpec args m tr Q X →
      x25519Scalarmult.wpGen ObsSem.ct x25519BsslCtEnv args m tr Q X := by
  rintro ⟨out, pscalar, pu, ⟨⟩⟩ m tr₀ Q X ⟨ss, us, out0, R, hss, hus, hout0, hm, hQ⟩
  let R_rest : Mem 64 → Prop := array64 pscalar ss ⋆ array64 pu us ⋆ R
  dsimp only [Func.wpGen, x25519Scalarmult]
  refine load4K_ct hss (R := array64 out out0 ⋆ array64 pu us ⋆ R) (sep_ac hm)
    fun s0 s1 s2 s3 => ?_
  refine load4K_ct hus (R := array64 out out0 ⋆ array64 pscalar ss ⋆ R) (sep_ac hm)
    fun u0 u1 u2 u3 => ?_
  refine clampScalar4K_ct s0 s1 s2 s3 fun k0 k1 k2 k3 => ?_
  refine decodeU4K_ct u0 u1 u2 u3 fun x1_0 x1_1 x1_2 x1_3 => ?_
  let trInit := (tr₀ ++ load4Leak pscalar) ++ load4Leak pu
  let targetLoopTr := trInit ++ ladderLoopLeak out 255
  refine CtKit.wpGen_ct_loop_break_group
    (fun _ m1 tr1 =>
      (∃ tmpL, tmpL.length = 4 ∧ (array64 out tmpL ⋆ R_rest) m1) ∧
      tr1 = targetLoopTr)
    (fun n (_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rem, ()) m1 tr1 =>
      1 ≤ n ∧ n ≤ 255 ∧ rem = BitVec.ofNat 64 n ∧
      (∃ tmpL, tmpL.length = 4 ∧ (array64 out tmpL ⋆ R_rest) m1) ∧
      tr1 ++ ladderLoopLeak out n = targetLoopTr)
    ?_ ?_ ?_
  · intro _ ⟨fx2_0, fx2_1, fx2_2, fx2_3, fz2_0, fz2_1, fz2_2, fz2_3,
             fx3_0, fx3_1, fx3_2, fx3_3, fz3_0, fz3_1, fz3_2, fz3_3, fswap, ⟨⟩⟩ m1 tr1
      ⟨⟨tmp1, htmp1, hm1⟩, htr1⟩
    subst htr1
    dsimp only [Blocks.get_here]
    refine bsslCallCswap4K_ct fswap fx2_0 fx2_1 fx2_2 fx2_3 fx3_0 fx3_1 fx3_2 fx3_3 _
      fun rx2_0 rx2_1 rx2_2 rx2_3 _ _ _ _ => ?_
    refine bsslCallCswap4K_ct fswap fz2_0 fz2_1 fz2_2 fz2_3 fz3_0 fz3_1 fz3_2 fz3_3 _
      fun rz2_0 rz2_1 rz2_2 rz2_3 _ _ _ _ => ?_
    refine callFeInv_ct (fun _ _ _ _ _ h => h) htmp1 hm1 rz2_0 rz2_1 rz2_2 rz2_3 _
      fun zi0 zi1 zi2 zi3 tmp2 m2 htmp2 hm2 => ?_
    unfold callFeMulK
    refine callFeBinPtK_ct "fe_mul_pt" feMulPtBodyLeak x25519BsslFieldCtEnv.mulPt htmp2 hm2
      rx2_0 rx2_1 rx2_2 rx2_3 zi0 zi1 zi2 zi3 _ fun o0 o1 o2 o3 m3 hm3 => ?_
    refine store4K_ct (old := [rx2_0, rx2_1, rx2_2, rx2_3]) rfl hm3 fun m4 hm4 => ?_
    dsimp only [wpGen, targetLoopTr, trInit, callFeMulLeak]
    have htrEq :
        ((((((((tr₀ ++ load4Leak pscalar) ++ load4Leak pu) ++ ladderLoopLeak out 255) ++
          callCswap4Leak) ++ callCswap4Leak) ++ feInvCallLeak out) ++
          feBinCallLeak "fe_mul_pt" out feMulPtBodyLeak) ++ store4Leak out) =
        tr₀ ++ x25519PubLeak ⟨out, pscalar, pu⟩ := by
      dsimp only [x25519PubLeak, callFeMulLeak]
      simp only [List.append_assoc]
    rw [htrEq]
    exact hQ [o0, o1, o2, o3] m4 rfl (by dsimp only [R_rest] at hm4; exact sep_ac hm4)
  · intro B L n ⟨x2_0, x2_1, x2_2, x2_3, z2_0, z2_1, z2_2, z2_3,
                 x3_0, x3_1, x3_2, x3_3, z3_0, z3_1, z3_2, z3_3, swap, rem, ⟨⟩⟩ m1 tr1 hB hL
      ⟨hn1, hn255, hrem, ⟨tmp1, htmp1, hm1⟩, htr1⟩
    subst hrem
    dsimp only [Blocks.get_here]
    refine CtPureStep.step ?_
    refine extractBit4K_ct k0 k1 k2 k3 (BitVec.ofNat 64 n - 1) fun kt => ?_
    refine CtPureStep.step ?_
    refine bsslCallCswap4K_ct _ x2_0 x2_1 x2_2 x2_3 x3_0 x3_1 x3_2 x3_3 _
      fun cx2_0 cx2_1 cx2_2 cx2_3 cx3_0 cx3_1 cx3_2 cx3_3 => ?_
    refine bsslCallCswap4K_ct _ z2_0 z2_1 z2_2 z2_3 z3_0 z3_1 z3_2 z3_3 _
      fun cz2_0 cz2_1 cz2_2 cz2_3 cz3_0 cz3_1 cz3_2 cz3_3 => ?_
    refine bsslLadderArithK_ct htmp1 hm1
      x1_0 x1_1 x1_2 x1_3 cx2_0 cx2_1 cx2_2 cx2_3 cz2_0 cz2_1 cz2_2 cz2_3
      cx3_0 cx3_1 cx3_2 cx3_3 cz3_0 cz3_1 cz3_2 cz3_3 _
      fun nx2_0 nx2_1 nx2_2 nx2_3 nz2_0 nz2_1 nz2_2 nz2_3
          nx3_0 nx3_1 nx3_2 nx3_3 nz3_0 nz3_1 nz3_2 nz3_3 tmp2 m2 htmp2 hm2 => ?_
    refine CtPureStep.step ?_
    dsimp only [wpGen, Arg.val]
    refine ct_countdown_jnz hn1 (by omega) (fun hn => ?_) (fun k' hn => ?_)
    · subst hn; dsimp only [wpGen, vals, Arg.val]
      refine hB _ m2 _ ⟨⟨tmp2, htmp2, hm2⟩, ?_⟩
      rw [ladderLoopLeak_one] at htr1
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using htr1
    · subst hn; dsimp only [wpGen, vals, Arg.val]
      refine hL (k' + 1) _ m2 _ (by omega) ⟨by omega, by omega,
        by rw [show BitVec.ofNat 64 (k' + 2) - 1 = BitVec.ofNat 64 (k' + 1) by
          rw [show k' + 2 = k' + 1 + 1 by omega, BitVec.ofNat_add]
          exact BitVec.add_sub_cancel _ _],
        ⟨tmp2, htmp2, hm2⟩, ?_⟩
      rw [ladderLoopLeak_add2] at htr1
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using htr1
  · intro _ L _ hL
    dsimp only [wpGen, vals, Arg.val]
    exact hL 255 _ m trInit
      ⟨by decide, by decide, rfl, ⟨out0, hout0, by dsimp only [R_rest]; exact sep_ac hm⟩, rfl⟩

private theorem cmpEq_bv64_32_eq {n : Nat} (hn : n ≤ maxNativeArenaBytes) :
    CmpOp.eq.evalBits (BitVec.ofNat 64 n) 32#64 = decide (n = 32) := by
  change (BitVec.ofNat 64 n == 32#64) = decide (n = 32)
  rw [show (BitVec.ofNat 64 n == 32#64) = decide (BitVec.ofNat 64 n = 32#64) by
    cases h : (BitVec.ofNat 64 n == 32#64) <;> simp_all]
  exact decide_eq_decide.mpr (bv64_ofNat_eq_32_iff hn)

/-- Compositional `ObsSem.ct` proof for `x25519_bytes` in `x25519BsslCtEnv`. -/
public theorem x25519Bytes_ct :
    ∀ args m tr Q X, x25519BytesCtSpec args m tr Q X →
      x25519BytesBody.wpGen ObsSem.ct x25519BsslCtEnv args m tr Q X := by
  rintro ⟨pscalar, slen, pu, ulen, pout, olen, ⟨⟩⟩ m tr₀ Q X
    ⟨sBs, uBs, out0Bs, R, hleS, hleU, hleO, hm, rfl, rfl, rfl, hQ⟩
  dsimp only [Func.wpGen, x25519BytesBody]
  t_ct_unfold
  rw [cmpEq_bv64_32_eq hleS]
  refine ⟨fun hoks => ?_, fun hoks => ?_⟩
  · have hlenS : sBs.length = 32 := of_decide_eq_true hoks
    rw [hoks, cmpEq_bv64_32_eq hleU]
    refine ⟨fun hoku => ?_, fun hoku => ?_⟩
    · have hlenU : uBs.length = 32 := of_decide_eq_true hoku
      rw [hoku, cmpEq_bv64_32_eq hleO]
      refine ⟨fun hoko => ?_, fun hoko => ?_⟩
      · have hlenO : out0Bs.length = 32 := of_decide_eq_true hoko
        rw [hoko]
        obtain ⟨ss, hss, _, hAtS⟩ :=
          Curve25519.eq_At_to_array64_littleEndian 4 (by decide) hlenS (p := pscalar)
        obtain ⟨us, hus, _, hAtU⟩ :=
          Curve25519.eq_At_to_array64_littleEndian 4 (by decide) hlenU (p := pu)
        obtain ⟨out0, hout0, _, hAtO⟩ :=
          Curve25519.eq_At_to_array64_littleEndian 4 (by decide) hlenO (p := pout)
        have hm' : (array64 pout out0 ⋆ array64 pscalar ss ⋆ array64 pu us ⋆ R) m := by
          rw [← hAtS, ← hAtU, ← hAtO]; exact sep_ac hm
        let P : PostG LeakTrace [] := fun _ m' tr' =>
          ∃ rs : List (BitVec 64),
            rs.length = 4 ∧
            (array64 pout rs ⋆ array64 pscalar ss ⋆ array64 pu us ⋆ R) m' ∧
            tr' = tr₀ ++ x25519BytesPubLeak
              ⟨pscalar, sBs.length, pu, uBs.length, pout, out0Bs.length⟩
        refine CtKit.wpGen_ct_call_has P ?_ ?_
        · refine ⟨ss, us, out0, R, hss, hus, hout0, hm', fun rs m' hrs hm'' => ?_⟩
          refine ⟨rs, hrs, hm'', ?_⟩
          simp only [x25519BytesPubLeak, hlenS, hlenU, hlenO, beq_self_eq_true, ↓reduceIte,
            Arg.val, List.append_assoc, List.cons_append, List.nil_append]
        · rintro _ m' tr' ⟨rs, hrs, hm'', rfl⟩
          have hAtRs : array64 pout rs = Eq ((bytes64 rs).At pout) :=
            Curve25519.array64_eq_bytes_pred pout rs (by omega)
          have hmOut :
              (Eq ((bytes64 rs).At pout) ⋆ Eq (sBs.At pscalar) ⋆ Eq (uBs.At pu) ⋆ R) m' := by
            rw [← hAtRs, hAtS, hAtU]; exact sep_ac hm''
          exact hQ 1#64 (bytes64 rs) m' (by rw [bytes64_length, hrs, hlenO]) hmOut
      · have hneO : out0Bs.length ≠ 32 := of_decide_eq_false hoko
        rw [hoko]
        have hleak : x25519BytesPubLeak
            ⟨pscalar, sBs.length, pu, uBs.length, pout, out0Bs.length⟩ =
            [.branch true, .branch true, .branch false] := by
          simp [x25519BytesPubLeak, hlenS, hlenU, hneO]
        simpa [hleak, List.append_assoc] using hQ 0#64 out0Bs m rfl (sep_ac hm)
    · have hneU : uBs.length ≠ 32 := of_decide_eq_false hoku
      rw [hoku]
      have hleak : x25519BytesPubLeak
          ⟨pscalar, sBs.length, pu, uBs.length, pout, out0Bs.length⟩ =
          [.branch true, .branch false] := by
        simp [x25519BytesPubLeak, hlenS, hneU]
      simpa [hleak, List.append_assoc] using hQ 0#64 out0Bs m rfl (sep_ac hm)
  · have hneS : sBs.length ≠ 32 := of_decide_eq_false hoks
    rw [hoks]
    have hleak : x25519BytesPubLeak
        ⟨pscalar, sBs.length, pu, uBs.length, pout, out0Bs.length⟩ =
        [.branch false] := by
      simp [x25519BytesPubLeak, hneS]
    simpa [hleak, List.append_assoc] using hQ 0#64 out0Bs m rfl (sep_ac hm)

/-- Compositional `ObsSem.ct` proof for BoringSSL `X25519` (0 branches on secret shared key!). -/
public theorem x25519Ecdh_ct :
    ∀ args m tr Q X, x25519EcdhCtSpec args m tr Q X →
      x25519EcdhBody.wpGen ObsSem.ct x25519BsslCtEnv args m tr Q X := by
  rintro ⟨out, pscalar, pu, ⟨⟩⟩ m tr₀ Q X ⟨ss, us, out0, R, hss, hus, hout0, hm, hQ⟩
  dsimp only [Func.wpGen, x25519EcdhBody]
  let P : PostG LeakTrace [] := fun _ m' tr' =>
    ∃ rs : List (BitVec 64),
      rs.length = 4 ∧
      (array64 out rs ⋆ array64 pscalar ss ⋆ array64 pu us ⋆ R) m' ∧
      tr' = (tr₀ ++ [.call "x25519_scalarmult"]) ++ x25519PubLeak ⟨out, pscalar, pu⟩
  refine CtKit.wpGen_ct_call_has P ?_ ?_
  · exact ⟨ss, us, out0, R, hss, hus, hout0, hm, fun rs m' hrs hm' => ⟨rs, hrs, hm', rfl⟩⟩
  · rintro _ m' tr' ⟨rs, hrs, hm', rfl⟩
    refine load4K_ct hrs (R := array64 pscalar ss ⋆ array64 pu us ⋆ R) (sep_ac hm')
      fun o0 o1 o2 o3 => ?_
    t_ct_unfold
    have htrEq :
        ((tr₀ ++ [.call "x25519_scalarmult"]) ++ x25519PubLeak ⟨out, pscalar, pu⟩) ++
          load4Leak out =
        tr₀ ++ x25519EcdhPubLeak ⟨out, pscalar, pu⟩ := by
      simp only [x25519EcdhPubLeak, List.append_assoc]
    rw [htrEq]
    exact hQ _ rs m' hrs hm'

/-- Compositional `ObsSem.ct` proof for 6-arg `x25519_ecdh_bytes`. -/
public theorem x25519EcdhBytes_ct :
    ∀ args m tr Q X, x25519EcdhBytesCtSpec args m tr Q X →
      x25519EcdhBytesBody.wpGen ObsSem.ct x25519BsslCtEnv args m tr Q X := by
  rintro ⟨pscalar, slen, pu, ulen, pout, olen, ⟨⟩⟩ m tr₀ Q X
    ⟨sBs, uBs, out0Bs, R, hleS, hleU, hleO, hm, rfl, rfl, rfl, hQ⟩
  dsimp only [Func.wpGen, x25519EcdhBytesBody]
  t_ct_unfold
  rw [cmpEq_bv64_32_eq hleS]
  refine ⟨fun hoks => ?_, fun hoks => ?_⟩
  · have hlenS : sBs.length = 32 := of_decide_eq_true hoks
    rw [hoks, cmpEq_bv64_32_eq hleU]
    refine ⟨fun hoku => ?_, fun hoku => ?_⟩
    · have hlenU : uBs.length = 32 := of_decide_eq_true hoku
      rw [hoku, cmpEq_bv64_32_eq hleO]
      refine ⟨fun hoko => ?_, fun hoko => ?_⟩
      · have hlenO : out0Bs.length = 32 := of_decide_eq_true hoko
        rw [hoko]
        obtain ⟨ss, hss, _, hAtS⟩ :=
          Curve25519.eq_At_to_array64_littleEndian 4 (by decide) hlenS (p := pscalar)
        obtain ⟨us, hus, _, hAtU⟩ :=
          Curve25519.eq_At_to_array64_littleEndian 4 (by decide) hlenU (p := pu)
        obtain ⟨out0, hout0, _, hAtO⟩ :=
          Curve25519.eq_At_to_array64_littleEndian 4 (by decide) hlenO (p := pout)
        have hm' : (array64 pout out0 ⋆ array64 pscalar ss ⋆ array64 pu us ⋆ R) m := by
          rw [← hAtS, ← hAtU, ← hAtO]; exact sep_ac hm
        let P : PostG LeakTrace [i64] := fun (rc, ()) m' tr' =>
          ∃ rs : List (BitVec 64),
            rs.length = 4 ∧
            (array64 pout rs ⋆ array64 pscalar ss ⋆ array64 pu us ⋆ R) m' ∧
            tr' = tr₀ ++ x25519EcdhBytesPubLeak
              ⟨pscalar, sBs.length, pu, uBs.length, pout, out0Bs.length⟩
        refine CtKit.wpGen_ct_call_has P ?_ ?_
        · refine ⟨ss, us, out0, R, hss, hus, hout0, hm', fun rc rs m' hrs hm'' => ?_⟩
          refine ⟨rs, hrs, hm'', ?_⟩
          simp only [x25519EcdhBytesPubLeak, hlenS, hlenU, hlenO, beq_self_eq_true, ↓reduceIte,
            Arg.val, List.append_assoc, List.cons_append, List.nil_append]
        · rintro ⟨rc, ⟨⟩⟩ m' tr' ⟨rs, hrs, hm'', rfl⟩
          have hAtRs : array64 pout rs = Eq ((bytes64 rs).At pout) :=
            Curve25519.array64_eq_bytes_pred pout rs (by omega)
          have hmOut :
              (Eq ((bytes64 rs).At pout) ⋆ Eq (sBs.At pscalar) ⋆ Eq (uBs.At pu) ⋆ R) m' := by
            rw [← hAtRs, hAtS, hAtU]; exact sep_ac hm''
          exact hQ rc (bytes64 rs) m' (by rw [bytes64_length, hrs, hlenO]) hmOut
      · have hneO : out0Bs.length ≠ 32 := of_decide_eq_false hoko
        rw [hoko]
        have hleak : x25519EcdhBytesPubLeak
            ⟨pscalar, sBs.length, pu, uBs.length, pout, out0Bs.length⟩ =
            [.branch true, .branch true, .branch false] := by
          simp [x25519EcdhBytesPubLeak, hlenS, hlenU, hneO]
        simpa [hleak, List.append_assoc] using hQ 0#64 out0Bs m rfl (sep_ac hm)
    · have hneU : uBs.length ≠ 32 := of_decide_eq_false hoku
      rw [hoku]
      have hleak : x25519EcdhBytesPubLeak
          ⟨pscalar, sBs.length, pu, uBs.length, pout, out0Bs.length⟩ =
          [.branch true, .branch false] := by
        simp [x25519EcdhBytesPubLeak, hlenS, hneU]
      simpa [hleak, List.append_assoc] using hQ 0#64 out0Bs m rfl (sep_ac hm)
  · have hneS : sBs.length ≠ 32 := of_decide_eq_false hoks
    rw [hoks]
    have hleak : x25519EcdhBytesPubLeak
        ⟨pscalar, sBs.length, pu, uBs.length, pout, out0Bs.length⟩ =
        [.branch false] := by
      simp [x25519EcdhBytesPubLeak, hneS]
    simpa [hleak, List.append_assoc] using hQ 0#64 out0Bs m rfl (sep_ac hm)

/-- Stack-parametric `ObsSem.ct` proof for `X25519_public_from_private` (`Expr.stackalloc 32 8`):
for any allocated stack address `pbase`, the trace is `tr₀ ++ x25519PubFromPrivLeak pub pbase`,
100% independent of secret `priv`! -/
public theorem x25519PubFromPriv_ct :
    ∀ args m tr Q X, x25519PubFromPrivCtSpec args m tr Q X →
      x25519PubFromPrivBody.wpGen ObsSem.ct x25519BsslCtEnv args m tr Q X := by
  rintro ⟨out, ppriv, ⟨⟩⟩ m tr₀ Q X ⟨ss, out0, R, hss, hout0, hm, hQ⟩
  dsimp only [Func.wpGen, x25519PubFromPrivBody]
  refine ⟨⟨by decide, by decide, by decide⟩, fun pbase bs _ hbs m_all hm_all done hdone => ?_⟩
  obtain ⟨base0, hbase0, hmAll⟩ := sep_bytes_to_array64_32 hbs hm hm_all
  t_ct_unfold
  refine store4K_ct (old := base0) hbase0 hmAll fun m1 hm1 => ?_
  let baseLimbs : List (BitVec 64) := [9#64, 0#64, 0#64, 0#64]
  let P : PostG LeakTrace [] := fun _ m_out tr' =>
    ∃ rs : List (BitVec 64),
      rs.length = 4 ∧
      (array64 out rs ⋆ array64 ppriv ss ⋆ array64 pbase baseLimbs ⋆ R) m_out ∧
      tr' = tr₀ ++ x25519PubFromPrivLeak ⟨out, ppriv⟩ pbase
  refine CtKit.wpGen_ct_call_has P ?_ ?_
  · refine ⟨ss, baseLimbs, out0, R, hss, rfl, hout0, sep_ac hm1, fun rs m_out hrs hm_out => ?_⟩
    refine ⟨rs, hrs, hm_out, ?_⟩
    simp only [x25519PubFromPrivLeak, Arg.val, List.append_assoc]
  · rintro _ m_out tr' ⟨rs, hrs, hm_out, rfl⟩
    dsimp only [wpGen, ObsSem.ct, vals]
    obtain ⟨m', hsep, hm'⟩ := array64_reclaim_region32 (p := pbase) (xs := baseLimbs) rfl
      (sep_ac hm_out : (array64 pbase baseLimbs ⋆ (array64 out rs ⋆ array64 ppriv ss ⋆ R)) m_out)
    exact hdone () m_out _ ⟨m', hsep, hQ rs m' pbase hrs hm'⟩

/-- Stack-parametric `ObsSem.ct` proof for `x25519_public_from_private_bytes`. -/
public theorem x25519PubFromPrivBytes_ct :
    ∀ args m tr Q X, x25519PubFromPrivBytesCtSpec args m tr Q X →
      x25519PubFromPrivBytesBody.wpGen ObsSem.ct x25519BsslCtEnv args m tr Q X := by
  rintro ⟨ppriv, slen, pout, olen, ⟨⟩⟩ m tr₀ Q X
    ⟨sBs, out0Bs, R, hleS, hleO, hm, rfl, rfl, hQ⟩
  dsimp only [Func.wpGen, x25519PubFromPrivBytesBody]
  t_ct_unfold
  rw [cmpEq_bv64_32_eq hleS]
  refine ⟨fun hoks => ?_, fun hoks => ?_⟩
  · have hlenS : sBs.length = 32 := of_decide_eq_true hoks
    rw [hoks, cmpEq_bv64_32_eq hleO]
    refine ⟨fun hoko => ?_, fun hoko => ?_⟩
    · have hlenO : out0Bs.length = 32 := of_decide_eq_true hoko
      rw [hoko]
      obtain ⟨ss, hss, _, hAtS⟩ :=
        Curve25519.eq_At_to_array64_littleEndian 4 (by decide) hlenS (p := ppriv)
      obtain ⟨out0, hout0, _, hAtO⟩ :=
        Curve25519.eq_At_to_array64_littleEndian 4 (by decide) hlenO (p := pout)
      have hm' : (array64 pout out0 ⋆ array64 ppriv ss ⋆ R) m := by
        rw [← hAtS, ← hAtO]; exact sep_ac hm
      let P : PostG LeakTrace [] := fun _ m' tr' =>
        ∃ (rs : List (BitVec 64)) (pbase : BitVec 64),
          rs.length = 4 ∧
          (array64 pout rs ⋆ array64 ppriv ss ⋆ R) m' ∧
          tr' = tr₀ ++ x25519PubFromPrivBytesLeak ⟨ppriv, sBs.length, pout, out0Bs.length⟩ pbase
      refine CtKit.wpGen_ct_call_has P ?_ ?_
      · refine ⟨ss, out0, R, hss, hout0, hm', fun rs m' pbase hrs hm'' => ?_⟩
        refine ⟨rs, pbase, hrs, hm'', ?_⟩
        simp only [x25519PubFromPrivBytesLeak, hlenS, hlenO, beq_self_eq_true, ↓reduceIte,
          Arg.val, List.append_assoc, List.cons_append, List.nil_append]
      · rintro _ m' tr' ⟨rs, pbase, hrs, hm'', rfl⟩
        have hAtRs : array64 pout rs = Eq ((bytes64 rs).At pout) :=
          Curve25519.array64_eq_bytes_pred pout rs (by omega)
        have hmOut : (Eq ((bytes64 rs).At pout) ⋆ Eq (sBs.At ppriv) ⋆ R) m' := by
          rw [← hAtRs, hAtS]; exact sep_ac hm''
        exact hQ 1#64 (bytes64 rs) m' pbase (by rw [bytes64_length, hrs, hlenO]) hmOut
    · have hneO : out0Bs.length ≠ 32 := of_decide_eq_false hoko
      rw [hoko]
      have hleak : x25519PubFromPrivBytesLeak ⟨ppriv, sBs.length, pout, out0Bs.length⟩ 0#64 =
          [.branch true, .branch false] := by
        simp [x25519PubFromPrivBytesLeak, hlenS, hneO]
      simpa [hleak, List.append_assoc] using hQ 0#64 out0Bs m 0#64 rfl (sep_ac hm)
  · have hneS : sBs.length ≠ 32 := of_decide_eq_false hoks
    rw [hoks]
    have hleak : x25519PubFromPrivBytesLeak ⟨ppriv, sBs.length, pout, out0Bs.length⟩ 0#64 =
        [.branch false] := by
      simp [x25519PubFromPrivBytesLeak, hneS]
    simpa [hleak, List.append_assoc] using hQ 0#64 out0Bs m 0#64 rfl (sep_ac hm)

/-- Closed per-function `ObsSem.ct` soundness across all 15 functions in `x25519BsslMod`. -/
public theorem x25519BsslMod_ct_ok :
    ∀ fn ∈ x25519BsslMod.fns,
      ∀ args m tr Q X,
        x25519BsslCtEnv.call fn.name fn.as fn.rs args m tr Q X →
        fn.body.wpGen ObsSem.ct x25519BsslCtEnv args m tr Q X := by
  intro fn hfn args m tr Q X hc
  simp only [x25519BsslMod, x25519BsslFns, x25519Mod,
    List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hfn
  rcases hfn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl
  · exact Func.wpGen_conseq ObsSem.ct_mono x25519CtEnv_refines_bssl feReduce5_wf
      (fun _ _ _ h => h) (fun _ _ _ _ _ h => h) (feReduce5_ct args m tr Q X hc)
  · exact Func.wpGen_conseq ObsSem.ct_mono x25519CtEnv_refines_bssl feSqr_wf
      (fun _ _ _ h => h) (fun _ _ _ _ _ h => h) (feSqr_ct args m tr Q X hc)
  · exact Func.wpGen_conseq ObsSem.ct_mono x25519CtEnv_refines_bssl feSqrN_wf
      (fun _ _ _ h => h) (fun _ _ _ _ _ h => h) (feSqrN_ct args m tr Q X hc)
  · exact Func.wpGen_conseq ObsSem.ct_mono x25519CtEnv_refines_bssl feMulPt_wf
      (fun _ _ _ h => h) (fun _ _ _ _ _ h => h) (feMulPt_ct args m tr Q X hc)
  · exact Func.wpGen_conseq ObsSem.ct_mono x25519CtEnv_refines_bssl feMulA24_wf
      (fun _ _ _ h => h) (fun _ _ _ _ _ h => h) (feMulA24_ct args m tr Q X hc)
  · exact Func.wpGen_conseq ObsSem.ct_mono x25519CtEnv_refines_bssl feAddPt_wf
      (fun _ _ _ h => h) (fun _ _ _ _ _ h => h) (feAddPt_ct args m tr Q X hc)
  · exact Func.wpGen_conseq ObsSem.ct_mono x25519CtEnv_refines_bssl feSubPt_wf
      (fun _ _ _ h => h) (fun _ _ _ _ _ h => h) (feSubPt_ct args m tr Q X hc)
  · exact Func.wpGen_conseq ObsSem.ct_mono x25519CtEnv_refines_bssl feCswap2_wf
      (fun _ _ _ h => h) (fun _ _ _ _ _ h => h) (feCswap2_ct args m tr Q X hc)
  · exact Func.wpGen_conseq ObsSem.ct_mono x25519CtEnv_refines_bssl feInv_wf
      (fun _ _ _ h => h) (fun _ _ _ _ _ h => h) (feInv_ct args m tr Q X hc)
  · exact x25519Scalarmult_ct args m tr Q X hc
  · exact x25519Bytes_ct args m tr Q X hc
  · exact x25519Ecdh_ct args m tr Q X hc
  · exact x25519EcdhBytes_ct args m tr Q X hc
  · exact x25519PubFromPriv_ct args m tr Q X hc
  · exact x25519PubFromPrivBytes_ct args m tr Q X hc

/-! ## 6. `Func.IsCT`, Two-Run Noninterference, & Conjoined `wp_and_ct` -/

/-- Unary SmoothCT contract for exported `x25519_bytes`. -/
public theorem x25519Bytes_isCT :
    Func.IsCT x25519BsslCtEnv x25519BytesBody
      (fun pub _ => (pub.pscalar, BitVec.ofNat 64 pub.slen,
        pub.pu, BitVec.ofNat 64 pub.ulen, pub.pout, BitVec.ofNat 64 pub.olen, ()))
      (fun _ sec => sec.m)
      x25519BytesValid
      x25519BytesPubLeak := by
  rintro ⟨pscalar, slen, pu, ulen, pout, olen⟩ ⟨sBs, uBs, out0Bs, R, m⟩ tr₀
    ⟨hs, hu, ho, hleS, hleU, hleO, hm⟩
  exact x25519Bytes_ct _ m tr₀ _ _
    ⟨sBs, uBs, out0Bs, R, hs.symm ▸ hleS, hu.symm ▸ hleU, ho.symm ▸ hleO, hm,
      congrArg (BitVec.ofNat 64) hs.symm, congrArg (BitVec.ofNat 64) hu.symm,
      congrArg (BitVec.ofNat 64) ho.symm,
      fun _ _ _ _ _ => by simp only [hs, hu, ho]⟩

/-- Two-run constant-time noninterference for exported `x25519_bytes`. -/
public theorem x25519Bytes_ct_noninterference
    (pub : X25519BytesPub) (sec₁ sec₂ : X25519BytesSec)
    (hv₁ : x25519BytesValid pub sec₁) (hv₂ : x25519BytesValid pub sec₂) :
    ∃ L : LeakTrace,
      x25519BytesBody.wpGen ObsSem.ct x25519BsslCtEnv
        (pub.pscalar, BitVec.ofNat 64 pub.slen,
         pub.pu, BitVec.ofNat 64 pub.ulen, pub.pout, BitVec.ofNat 64 pub.olen, ())
        sec₁.m [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      x25519BytesBody.wpGen ObsSem.ct x25519BsslCtEnv
        (pub.pscalar, BitVec.ofNat 64 pub.slen,
         pub.pu, BitVec.ofNat 64 pub.ulen, pub.pout, BitVec.ofNat 64 pub.olen, ())
        sec₂.m [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference x25519Bytes_isCT hv₁ hv₂

/-- Unary SmoothCT contract for BoringSSL `X25519` (including branchless all-zero check). -/
public theorem x25519Ecdh_isCT :
    Func.IsCT x25519BsslCtEnv x25519EcdhBody
      (fun pub _ => (pub.out, pub.pscalar, pub.pu, ()))
      (fun _ sec => sec.m)
      x25519BsslValid
      x25519EcdhPubLeak := by
  rintro ⟨out, pscalar, pu⟩ ⟨ss, us, out0, R, m⟩ tr₀ ⟨hss, hus, hout0, hm⟩
  exact x25519Ecdh_ct _ m tr₀ _ _ ⟨ss, us, out0, R, hss, hus, hout0, hm, fun _ _ _ _ _ => rfl⟩

/-- Two-run constant-time noninterference for BoringSSL `X25519`. -/
public theorem x25519Ecdh_ct_noninterference
    (pub : X25519Pub) (sec₁ sec₂ : X25519Sec)
    (hv₁ : x25519BsslValid pub sec₁) (hv₂ : x25519BsslValid pub sec₂) :
    ∃ L : LeakTrace,
      x25519EcdhBody.wpGen ObsSem.ct x25519BsslCtEnv (pub.out, pub.pscalar, pub.pu, ())
        sec₁.m [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      x25519EcdhBody.wpGen ObsSem.ct x25519BsslCtEnv (pub.out, pub.pscalar, pub.pu, ())
        sec₂.m [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference x25519Ecdh_isCT hv₁ hv₂

/-- Conjoined `(ObsSem.plain.prod ObsSem.ct)` theorem for BoringSSL `X25519`. -/
public theorem x25519Ecdh_wp_and_ct
    (pub : X25519Pub) (sec : X25519Sec) (tr₀ : LeakTrace)
    (hv : x25519BsslValid pub sec) :
    x25519EcdhBody.wpGen (ObsSem.plain.prod ObsSem.ct)
      ((WpEnvG.ofEnv x25519BsslEnv).Prod x25519BsslCtEnv)
      (pub.out, pub.pscalar, pub.pu, ()) sec.m ((), tr₀)
      (fun (rc, ()) m' w =>
        (∃ rs : List (BitVec 64),
          rs.length = 4 ∧
          limbsVal rs = x25519Nat (limbsVal sec.ss) (limbsVal sec.us) ∧
          limbsVal rs < p25519 ∧
          (rc = 0#64 ∨ rc = 1#64) ∧
          (rc = 1#64 ↔ limbsVal rs ≠ 0) ∧
          (rc = 0#64 ↔ limbsVal rs = 0) ∧
          (array64 pub.out rs ⋆ array64 pub.pscalar sec.ss ⋆
            array64 pub.pu sec.us ⋆ sec.R) m') ∧
        w.2 = tr₀ ++ x25519EcdhPubLeak pub)
      (fun _ _ _ _ _ => False) := by
  rcases hv with ⟨hss, hus, hout0, hm⟩
  have hwp := x25519Ecdh_correct x25519BsslEnv (fun _ _ _ _ h => h)
    (pub.out, pub.pscalar, pub.pu, ()) sec.m
    (fun (rc, ()) m' =>
      ∃ rs : List (BitVec 64),
        rs.length = 4 ∧
        limbsVal rs = x25519Nat (limbsVal sec.ss) (limbsVal sec.us) ∧
        limbsVal rs < p25519 ∧
        (rc = 0#64 ∨ rc = 1#64) ∧
        (rc = 1#64 ↔ limbsVal rs ≠ 0) ∧
        (rc = 0#64 ↔ limbsVal rs = 0) ∧
        (array64 pub.out rs ⋆ array64 pub.pscalar sec.ss ⋆ array64 pub.pu sec.us ⋆ sec.R) m')
    (fun _ _ _ _ => False)
    ⟨sec.ss, sec.us, sec.out0, sec.R, hss, hus, hout0, hm,
      fun rc rs m' hrs hval hlt h01 h1 h0 hm' => ⟨rs, hrs, hval, hlt, h01, h1, h0, hm'⟩⟩
  have hct := x25519Ecdh_isCT pub sec tr₀ ⟨hss, hus, hout0, hm⟩
  exact Func.wpGen_conseq (ObsSem.prod_mono ObsSem.plain_mono ObsSem.ct_mono)
    (fun _ _ _ _ _ _ _ _ h => h) x25519Ecdh_wf
    (fun ⟨_, ⟨⟩⟩ _ _ h => h) (fun _ _ _ _ _ h => h.1)
    (Func.wp_and_ct_conj x25519Ecdh_wf hwp hct)

/-- Unary SmoothCT contract for 6-arg `x25519_ecdh_bytes` (identical trace for all valid 32-byte
inputs, including low-order points!). -/
public theorem x25519EcdhBytes_isCT :
    Func.IsCT x25519BsslCtEnv x25519EcdhBytesBody
      (fun pub _ => (pub.pscalar, BitVec.ofNat 64 pub.slen,
        pub.pu, BitVec.ofNat 64 pub.ulen, pub.pout, BitVec.ofNat 64 pub.olen, ()))
      (fun _ sec => sec.m)
      x25519BytesValid
      x25519EcdhBytesPubLeak := by
  rintro ⟨pscalar, slen, pu, ulen, pout, olen⟩ ⟨sBs, uBs, out0Bs, R, m⟩ tr₀
    ⟨hs, hu, ho, hleS, hleU, hleO, hm⟩
  exact x25519EcdhBytes_ct _ m tr₀ _ _
    ⟨sBs, uBs, out0Bs, R, hs.symm ▸ hleS, hu.symm ▸ hleU, ho.symm ▸ hleO, hm,
      congrArg (BitVec.ofNat 64) hs.symm, congrArg (BitVec.ofNat 64) hu.symm,
      congrArg (BitVec.ofNat 64) ho.symm,
      fun _ _ _ _ _ => by simp only [hs, hu, ho]⟩

/-- Two-run constant-time noninterference for 6-arg `x25519_ecdh_bytes`. -/
public theorem x25519EcdhBytes_ct_noninterference
    (pub : X25519BytesPub) (sec₁ sec₂ : X25519BytesSec)
    (hv₁ : x25519BytesValid pub sec₁) (hv₂ : x25519BytesValid pub sec₂) :
    ∃ L : LeakTrace,
      x25519EcdhBytesBody.wpGen ObsSem.ct x25519BsslCtEnv
        (pub.pscalar, BitVec.ofNat 64 pub.slen,
         pub.pu, BitVec.ofNat 64 pub.ulen, pub.pout, BitVec.ofNat 64 pub.olen, ())
        sec₁.m [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) ∧
      x25519EcdhBytesBody.wpGen ObsSem.ct x25519BsslCtEnv
        (pub.pscalar, BitVec.ofNat 64 pub.slen,
         pub.pu, BitVec.ofNat 64 pub.ulen, pub.pout, BitVec.ofNat 64 pub.olen, ())
        sec₂.m [] (fun _ _ tr => tr = L) (fun _ _ _ _ _ => False) :=
  Func.ct_noninterference x25519EcdhBytes_isCT hv₁ hv₂

/-- Conjoined `(ObsSem.plain.prod ObsSem.ct)` theorem for 6-arg `x25519_ecdh_bytes`. -/
public theorem x25519EcdhBytes_wp_and_ct
    (pub : X25519BytesPub) (sec : X25519BytesSec) (tr₀ : LeakTrace)
    (hv : x25519BytesValid pub sec) :
    x25519EcdhBytesBody.wpGen (ObsSem.plain.prod ObsSem.ct)
      ((WpEnvG.ofEnv x25519BsslEnv).Prod x25519BsslCtEnv)
      (pub.pscalar, BitVec.ofNat 64 pub.slen,
       pub.pu, BitVec.ofNat 64 pub.ulen, pub.pout, BitVec.ofNat 64 pub.olen, ())
      sec.m ((), tr₀)
      (fun (rc, ()) m' w =>
        (∃ outBs : List UInt8,
          outBs.length = sec.out0Bs.length ∧
          (rc = 0#64 ∨ rc = 1#64) ∧
          (rc = 1#64 ↔
            sec.sBs.length = 32 ∧ sec.uBs.length = 32 ∧ sec.out0Bs.length = 32 ∧
            x25519EcdhSpec sec.sBs sec.uBs = some outBs) ∧
          (sec.sBs.length = 32 ∧ sec.uBs.length = 32 ∧ sec.out0Bs.length = 32 →
            outBs = x25519Spec sec.sBs sec.uBs ∧
            (rc = 1#64 ↔ (x25519EcdhSpec sec.sBs sec.uBs).isSome = true) ∧
            (rc = 0#64 ↔ x25519EcdhSpec sec.sBs sec.uBs = none)) ∧
          (¬(sec.sBs.length = 32 ∧ sec.uBs.length = 32 ∧ sec.out0Bs.length = 32) →
            rc = 0#64 ∧ outBs = sec.out0Bs) ∧
          (Eq (outBs.At pub.pout) ⋆ Eq (sec.sBs.At pub.pscalar) ⋆
            Eq (sec.uBs.At pub.pu) ⋆ sec.R) m') ∧
        w.2 = tr₀ ++ x25519EcdhBytesPubLeak pub)
      (fun _ _ _ _ _ => False) := by
  rcases hv with ⟨hs, hu, ho, hleS, hleU, hleO, hm⟩
  have hwp := x25519EcdhBytes_correct x25519BsslEnv (fun _ _ _ _ h => h)
    (pub.pscalar, BitVec.ofNat 64 pub.slen,
     pub.pu, BitVec.ofNat 64 pub.ulen, pub.pout, BitVec.ofNat 64 pub.olen, ())
    sec.m
    (fun (rc, ()) m' =>
      ∃ outBs : List UInt8,
        outBs.length = sec.out0Bs.length ∧
        (rc = 0#64 ∨ rc = 1#64) ∧
        (rc = 1#64 ↔
          sec.sBs.length = 32 ∧ sec.uBs.length = 32 ∧ sec.out0Bs.length = 32 ∧
          x25519EcdhSpec sec.sBs sec.uBs = some outBs) ∧
        (sec.sBs.length = 32 ∧ sec.uBs.length = 32 ∧ sec.out0Bs.length = 32 →
          outBs = x25519Spec sec.sBs sec.uBs ∧
          (rc = 1#64 ↔ (x25519EcdhSpec sec.sBs sec.uBs).isSome = true) ∧
          (rc = 0#64 ↔ x25519EcdhSpec sec.sBs sec.uBs = none)) ∧
        (¬(sec.sBs.length = 32 ∧ sec.uBs.length = 32 ∧ sec.out0Bs.length = 32) →
          rc = 0#64 ∧ outBs = sec.out0Bs) ∧
        (Eq (outBs.At pub.pout) ⋆ Eq (sec.sBs.At pub.pscalar) ⋆
          Eq (sec.uBs.At pub.pu) ⋆ sec.R) m')
    (fun _ _ _ _ => False)
    ⟨sec.sBs, sec.uBs, sec.out0Bs, sec.R, hs.symm ▸ hleS, hu.symm ▸ hleU, ho.symm ▸ hleO, hm,
      congrArg (BitVec.ofNat 64) hs.symm, congrArg (BitVec.ofNat 64) hu.symm,
      congrArg (BitVec.ofNat 64) ho.symm,
      fun rc outBs m' hlen h01 h1 h32 hbad hm' =>
        ⟨outBs, hlen, h01, h1, h32, hbad, hm'⟩⟩
  have hct := x25519EcdhBytes_isCT pub sec tr₀ ⟨hs, hu, ho, hleS, hleU, hleO, hm⟩
  exact Func.wpGen_conseq (ObsSem.prod_mono ObsSem.plain_mono ObsSem.ct_mono)
    (fun _ _ _ _ _ _ _ _ h => h) x25519EcdhBytes_wf
    (fun ⟨_, ⟨⟩⟩ _ _ h => h) (fun _ _ _ _ _ h => h.1)
    (Func.wp_and_ct_conj x25519EcdhBytes_wf hwp hct)

end LeanQbe.T.Examples.Crypto.X25519
