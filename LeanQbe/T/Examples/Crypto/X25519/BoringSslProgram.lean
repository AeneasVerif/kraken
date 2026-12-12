module

public import LeanQbe.T.Examples.Crypto.X25519.Spec
public import LeanQbe.T.Examples.Crypto.X25519.Program
public import LeanQbe.T.SemExt.CT
public import LeanQbe.T.WfLemmas
import LeanQbe.T.FlatLemmas

/-!
# BoringSSL-Fidelity X25519 Spec & PHOAS IR (`LeanQbe.T.Examples.Crypto.X25519.BoringSslProgram`)

BoringSSL `crypto/curve25519/curve25519.cc` (`X25519`, `X25519_public_from_private`) fidelity layer:
- Pure mathematical specifications `x25519AllZero`, `x25519EcdhSpec` (rejecting all-zero shared
  secrets), and `x25519PublicFromPrivateSpec`, with `x25519EcdhSpec_eq_none_iff` /
  `x25519EcdhSpec_isSome_iff` and kernel-verified RFC 7748 / BoringSSL / Wycheproof low-order
  point rejection vectors.
- Branch-free, DOIT-safe PHOAS / `tqbe` IR wrappers (`X25519`, `x25519_ecdh_bytes`,
  `X25519_public_from_private` using `Expr.stackalloc`, and `x25519_public_from_private_bytes`)
  packaged into the 15-function acyclic DOIT-safe module `x25519BsslMod`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Crypto.X25519

open LeanQbe.T
open LeanQbe.T.Native
open LeanQbe.T.SemExt
open LeanQbe.T.Examples.Bignum

/-! ## 1. Pure Mathematical Specifications (`X25519` & `X25519_public_from_private`) -/

/-- True iff `bs` is the 32-byte all-zero byte string. -/
@[expose] public def x25519AllZero (bs : List UInt8) : Bool :=
  bs == List.replicate 32 0

/-- BoringSSL `X25519` ECDH specification: returns `none` iff the 32-byte shared secret is all
zeros (RFC 7748 §6.1 / BoringSSL `CRYPTO_memcmp` all-zero check), else `some ss`. -/
@[expose] public def x25519EcdhSpec (priv peer : List UInt8) : Option (List UInt8) :=
  let ss := x25519Spec priv peer
  if x25519AllZero ss then none else some ss

/-- BoringSSL `X25519_public_from_private` specification: scalar multiplication of the standard
RFC 7748 basepoint `u = 9`. -/
@[expose] public def x25519PublicFromPrivateSpec (priv : List UInt8) : List UInt8 :=
  x25519Spec priv rfc7748_base9

private theorem encodeUCoordinate_zero : encodeUCoordinate 0 = List.replicate 32 0 := by
  decide

private theorem littleEndian_replicate_32_zero : littleEndian (List.replicate 32 0) = 0 := by
  decide

/-- `x25519EcdhSpec` rejects `(priv, peer)` iff the raw `x25519Nat` output is `0`. -/
public theorem x25519EcdhSpec_eq_none_iff (priv peer : List UInt8) :
    x25519EcdhSpec priv peer = none ↔
      x25519Nat (littleEndian priv) (littleEndian peer) = 0 := by
  unfold x25519EcdhSpec x25519AllZero x25519Spec
  dsimp only
  constructor
  · intro h
    have hzero : encodeUCoordinate (x25519Nat (littleEndian priv) (littleEndian peer)) =
        List.replicate 32 0 := by
      split at h
      · rename_i heq
        exact beq_iff_eq.mp heq
      · cases h
    have hle := congrArg littleEndian hzero
    rw [littleEndian_encodeUCoordinate, Nat.mod_eq_of_lt (x25519Nat_lt _ _),
      littleEndian_replicate_32_zero] at hle
    exact hle
  · intro h
    rw [h, encodeUCoordinate_zero]
    simp

/-- `x25519EcdhSpec` succeeds (`isSome = true`) iff `x25519Nat` is nonzero. -/
public theorem x25519EcdhSpec_isSome_iff (priv peer : List UInt8) :
    (x25519EcdhSpec priv peer).isSome = true ↔
      x25519Nat (littleEndian priv) (littleEndian peer) ≠ 0 := by
  cases h : x25519EcdhSpec priv peer with
  | none =>
    simp [(x25519EcdhSpec_eq_none_iff priv peer).mp h]
  | some ss =>
    simp only [Option.isSome_some, true_iff]
    intro h0
    have hnone := (x25519EcdhSpec_eq_none_iff priv peer).mpr h0
    rw [h] at hnone
    cases hnone

/-- `x25519EcdhSpec` returns `some (x25519Spec priv peer)` iff `x25519Nat` is nonzero. -/
public theorem x25519EcdhSpec_eq_some_iff (priv peer : List UInt8) :
    x25519EcdhSpec priv peer = some (x25519Spec priv peer) ↔
      x25519Nat (littleEndian priv) (littleEndian peer) ≠ 0 := by
  rw [← x25519EcdhSpec_isSome_iff]
  unfold x25519EcdhSpec
  dsimp only
  split <;> simp

/-! ## 2. RFC 7748 / BoringSSL / Wycheproof Low-Order Points & Test Vectors -/

/-- Canonical low-order point `u = 0` (`0x00 * 32`). -/
@[expose] public def x25519LowOrder_0 : List UInt8 :=
  hexToBytes "0000000000000000000000000000000000000000000000000000000000000000"

/-- Canonical low-order point `u = 1` (`0x01 || 0x00 * 31`). -/
@[expose] public def x25519LowOrder_1 : List UInt8 :=
  hexToBytes "0100000000000000000000000000000000000000000000000000000000000000"

/-- Canonical order-8 point
`u = 325606250916557431795983626356110631294008115727848805560023387167927233504`. -/
@[expose] public def x25519LowOrder_order8a : List UInt8 :=
  hexToBytes "e0eb7a7c3b41b8ae1656e3faf19fc46ada098deb9c32b1fd866205165f49b800"

/-- Canonical order-8 point
`u = 39382357235489614581723060781553021112529911719440698176882885853963445705823`. -/
@[expose] public def x25519LowOrder_order8b : List UInt8 :=
  hexToBytes "5f9c95bca3508c24b1d0b1559c83ef5b04445cc4581c8e86d8224eddd09f1157"

/-- Canonical twist low-order point `u = p25519 - 1`. -/
@[expose] public def x25519LowOrder_pSub1 : List UInt8 :=
  hexToBytes "ecffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f"

/-- Non-canonical low-order point `u = p25519 ≡ 0 (mod p25519)`. -/
@[expose] public def x25519LowOrder_p : List UInt8 :=
  hexToBytes "edffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f"

/-- Non-canonical low-order point `u = p25519 + 1 ≡ 1 (mod p25519)`. -/
@[expose] public def x25519LowOrder_pAdd1 : List UInt8 :=
  hexToBytes "eeffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff7f"

/-- Non-canonical MSB-set zero `u = 2^255` (`00...0080`). -/
@[expose] public def x25519LowOrder_msb0 : List UInt8 :=
  hexToBytes "0000000000000000000000000000000000000000000000000000000000000080"

/-- Non-canonical MSB-set one `u = 2^255 + 1` (`0100...0080`). -/
@[expose] public def x25519LowOrder_msb1 : List UInt8 :=
  hexToBytes "0100000000000000000000000000000000000000000000000000000000000080"

/-- Non-canonical MSB-set `p25519 + 2^255` (`edff...ffff`). -/
@[expose] public def x25519LowOrder_msbP : List UInt8 :=
  hexToBytes "edffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff"

/-- Complete list of canonical and non-canonical RFC 7748 / BoringSSL / Wycheproof low-order
Curve25519 and quadratic-twist points. -/
@[expose] public def x25519LowOrderPoints : List (List UInt8) :=
  [ x25519LowOrder_0,
    x25519LowOrder_1,
    x25519LowOrder_order8a,
    x25519LowOrder_order8b,
    x25519LowOrder_pSub1,
    x25519LowOrder_p,
    x25519LowOrder_pAdd1,
    x25519LowOrder_msb0,
    x25519LowOrder_msb1,
    x25519LowOrder_msbP ]

public theorem x25519EcdhSpec_lowOrder_0 :
    x25519EcdhSpec rfc7748_alice_priv x25519LowOrder_0 = none := by
  t_kernel_rfl

public theorem x25519EcdhSpec_lowOrder_1 :
    x25519EcdhSpec rfc7748_alice_priv x25519LowOrder_1 = none := by
  t_kernel_rfl

public theorem x25519EcdhSpec_lowOrder_order8a :
    x25519EcdhSpec rfc7748_alice_priv x25519LowOrder_order8a = none := by
  t_kernel_rfl

public theorem x25519EcdhSpec_lowOrder_order8b :
    x25519EcdhSpec rfc7748_alice_priv x25519LowOrder_order8b = none := by
  t_kernel_rfl

public theorem x25519EcdhSpec_lowOrder_pSub1 :
    x25519EcdhSpec rfc7748_alice_priv x25519LowOrder_pSub1 = none := by
  t_kernel_rfl

public theorem x25519EcdhSpec_lowOrder_p :
    x25519EcdhSpec rfc7748_alice_priv x25519LowOrder_p = none := by
  t_kernel_rfl

public theorem x25519EcdhSpec_lowOrder_pAdd1 :
    x25519EcdhSpec rfc7748_alice_priv x25519LowOrder_pAdd1 = none := by
  t_kernel_rfl

public theorem x25519EcdhSpec_lowOrder_msb0 :
    x25519EcdhSpec rfc7748_alice_priv x25519LowOrder_msb0 = none := by
  t_kernel_rfl

public theorem x25519EcdhSpec_lowOrder_msb1 :
    x25519EcdhSpec rfc7748_alice_priv x25519LowOrder_msb1 = none := by
  t_kernel_rfl

public theorem x25519EcdhSpec_lowOrder_msbP :
    x25519EcdhSpec rfc7748_alice_priv x25519LowOrder_msbP = none := by
  t_kernel_rfl

/-- Every RFC 7748 / BoringSSL / Wycheproof low-order point in `x25519LowOrderPoints` is rejected
(`none`) by `x25519EcdhSpec rfc7748_alice_priv`. -/
public theorem x25519EcdhSpec_lowOrderPoints_none :
    ∀ pt ∈ x25519LowOrderPoints, x25519EcdhSpec rfc7748_alice_priv pt = none := by
  intro pt hpt
  simp only [x25519LowOrderPoints, List.mem_cons, List.not_mem_nil, or_false] at hpt
  rcases hpt with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact x25519EcdhSpec_lowOrder_0
  · exact x25519EcdhSpec_lowOrder_1
  · exact x25519EcdhSpec_lowOrder_order8a
  · exact x25519EcdhSpec_lowOrder_order8b
  · exact x25519EcdhSpec_lowOrder_pSub1
  · exact x25519EcdhSpec_lowOrder_p
  · exact x25519EcdhSpec_lowOrder_pAdd1
  · exact x25519EcdhSpec_lowOrder_msb0
  · exact x25519EcdhSpec_lowOrder_msb1
  · exact x25519EcdhSpec_lowOrder_msbP

public theorem x25519EcdhSpec_rfc7748_alice_bob :
    x25519EcdhSpec rfc7748_alice_priv rfc7748_bob_pub = some rfc7748_shared_secret := by
  t_kernel_rfl

public theorem x25519EcdhSpec_rfc7748_bob_alice :
    x25519EcdhSpec rfc7748_bob_priv rfc7748_alice_pub = some rfc7748_shared_secret := by
  t_kernel_rfl

public theorem x25519PublicFromPrivateSpec_rfc7748_alice :
    x25519PublicFromPrivateSpec rfc7748_alice_priv = rfc7748_alice_pub := by
  t_kernel_rfl

public theorem x25519PublicFromPrivateSpec_rfc7748_bob :
    x25519PublicFromPrivateSpec rfc7748_bob_priv = rfc7748_bob_pub := by
  t_kernel_rfl

/-! ## 3. BoringSSL-Fidelity PHOAS / `tqbe` IR Functions (DOIT-Safe, `≤ 6` Register Args) -/

/-- BoringSSL `X25519(out, scalar, u) -> rc`: computes `$x25519_scalarmult(out, scalar, u)` and
branchlessly checks whether the 32-byte output is non-zero (`1` if non-zero, `0` if all-zero). -/
@[expose] public def x25519EcdhBody : Func [i64, i64, i64] [i64] :=
  tqbe(%out:l, %pscalar:l, %pu:l) -> l {
    call $x25519_scalarmult(%out, %pscalar, %pu)
    %o0:l, %o1:l, %o2:l, %o3:l <- load4K(%out)
    %o01:l = or %o0, %o1
    %o23:l = or %o2, %o3
    %all:l = or %o01, %o23
    %nz:b = cnel %all, 0
    %rc:l = select %nz, 1, 0
    ret %rc
  }

/-- 6-argument byte-buffer wrapper `(pscalar, slen, pu, ulen, pout, olen) -> rc` checking
`slen == 32 ∧ ulen == 32 ∧ olen == 32` before invoking `$X25519(pout, pscalar, pu)`. -/
@[expose] public def x25519EcdhBytesBody : Func [i64, i64, i64, i64, i64, i64] [i64] :=
  tqbe(%pscalar:l, %slen:l, %pu:l, %ulen:l, %pout:l, %olen:l) -> l {
    %oks =b ceql %slen, 32
    jnz %oks, {
      %oku =b ceql %ulen, 32
      jnz %oku, {
        %oko =b ceql %olen, 32
        jnz %oko, {
          %rc:l = call $X25519(%pout, %pscalar, %pu)
          ret %rc
        }, { ret 0 }
      }, { ret 0 }
    }, { ret 0 }
  }

/-- BoringSSL `X25519_public_from_private(pout, ppriv)`: allocates a 32-byte aligned stack buffer
for the RFC 7748 basepoint `u = 9` via `Expr.stackalloc` and calls
`$x25519_scalarmult(pout, ppriv, pbase)`. -/
@[expose] public def x25519PubFromPrivBody : Func [i64, i64] [] :=
  fun _ _ (pout, ppriv, ()) =>
    .stackalloc 32 8 (ts := [])
      (fun pbase done =>
        tqbe {
          %b0:l = copy 9
          %b1:l = copy 0
          use store4K(%pbase, %b0, %b1, %b1, %b1)
          call $x25519_scalarmult(%pout, %ppriv, %pbase)
          ⟨.jump done ()⟩
        })
      (fun () => .ret ())

/-- 4-argument byte-buffer wrapper `(ppriv, slen, pout, olen) -> rc` checking
`slen == 32 ∧ olen == 32` before invoking `$X25519_public_from_private(pout, ppriv)`. -/
@[expose] public def x25519PubFromPrivBytesBody : Func [i64, i64, i64, i64] [i64] :=
  tqbe(%ppriv:l, %slen:l, %pout:l, %olen:l) -> l {
    %oks =b ceql %slen, 32
    jnz %oks, {
      %oko =b ceql %olen, 32
      jnz %oko, {
        call $X25519_public_from_private(%pout, %ppriv)
        ret 1
      }, { ret 0 }
    }, { ret 0 }
  }

/-! ## 4. Named `Fn`s, Acyclic DOIT-Safe `Module`, & Well-Formedness -/

@[expose] public def x25519EcdhFn : Fn :=
  ⟨"X25519", [i64, i64, i64], [i64], x25519EcdhBody⟩

@[expose] public def x25519EcdhBytesFn : Fn :=
  ⟨"x25519_ecdh_bytes", [i64, i64, i64, i64, i64, i64], [i64], x25519EcdhBytesBody⟩

@[expose] public def x25519PubFromPrivFn : Fn :=
  ⟨"X25519_public_from_private", [i64, i64], [], x25519PubFromPrivBody⟩

@[expose] public def x25519PubFromPrivBytesFn : Fn :=
  ⟨"x25519_public_from_private_bytes", [i64, i64, i64, i64], [i64], x25519PubFromPrivBytesBody⟩

/-- Complete 15-function BoringSSL-fidelity X25519 function list in topological call order. -/
@[expose] public def x25519BsslFns : List Fn :=
  x25519Mod.fns ++
    [x25519EcdhFn, x25519EcdhBytesFn, x25519PubFromPrivFn, x25519PubFromPrivBytesFn]

/-- Complete 15-function BoringSSL-fidelity X25519 module. -/
@[expose] public def x25519BsslMod : Module :=
  ⟨x25519BsslFns, [], [], []⟩

public theorem x25519Ecdh_wf : Func.Wf x25519EcdhBody := by t_wf_reify

public theorem x25519EcdhBytes_wf : Func.Wf x25519EcdhBytesBody := by t_wf_reify

public theorem x25519PubFromPriv_wf : Func.Wf x25519PubFromPrivBody := by t_wf_reify

public theorem x25519PubFromPrivBytes_wf : Func.Wf x25519PubFromPrivBytesBody := by t_wf_reify

public theorem x25519BsslMod_checkAcyclic : x25519BsslMod.checkAcyclic = true := by
  t_kernel_rfl

public theorem x25519BsslMod_doitSafe : x25519BsslMod.fns.all fnIsDoitSafe = true := by
  t_kernel_rfl

end LeanQbe.T.Examples.Crypto.X25519
