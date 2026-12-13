/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Module
public import LeanQbe.T.Examples.Crypto.ChaChaPoly.CoreProofs
import LeanQbe.T.Examples.Crypto.ChaChaPoly.Proofs
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.Logic.MemLemmas

/-! # Verified CT-Free `ChaChaPoly` `ModuleOk` Bridge (`ChaChaPolyBridge`)
Arch-free (`0` X64/Arm64 imports, `<= std3`) functional `ModuleOk` certificate over
unmodified `LeanQbe.T.Examples.Crypto.ChaChaPoly.Program.chaChaPolyMod`. -/
set_option autoImplicit false
namespace LeanQbe.T.Examples.HareCrypto.ChaChaPolyBridge
open Std.ExtHashMap LeanQbe.T LeanQbe.T.Examples.Crypto.ChaChaPoly

private theorem eq_At_split2 {p : BitVec 64} {bs : List UInt8} (k : Nat) (hk : k ≤ bs.length)
    (hle : bs.length ≤ 2 ^ 64) :
    Eq (bs.At p) = (Eq ((bs.take k).At p) ⋆ Eq ((bs.drop k).At (p + BitVec.ofNat 64 k))) := by
  conv => lhs; rw [← List.take_append_drop k bs]
  rw [eq_append_At p _ _ (by rw [← List.length_append, List.take_append_drop]; exact hle),
    List.length_take_of_le hk]

public theorem eq_At_split3 {p : BitVec 64} {bs : List UInt8} (a b : Nat)
    (hab : a + b ≤ bs.length) (hle : bs.length ≤ 2 ^ 64) :
    Eq (bs.At p) = (Eq ((bs.take a).At p) ⋆
      Eq (((bs.drop a).take b).At (p + BitVec.ofNat 64 a)) ⋆
      Eq (((bs.drop a).drop b).At (p + BitVec.ofNat 64 (a + b)))) := by
  rw [eq_At_split2 a (by omega) hle,
    eq_At_split2 (p := p + BitVec.ofNat 64 a) b (by rw [List.length_drop]; omega)
      (by rw [List.length_drop]; omega),
    BitVec.add_assoc, ← BitVec.ofNat_add, ← sep_assoc]

public theorem chacha20XorCore_wp : ∀ args m Q X, chacha20XorCoreSpec args m Q X →
      Func.spec chaChaPolyEnv chacha20XorCoreBody args m Q X :=
  Crypto.ChaChaPoly.chacha20XorCore_wp

public theorem poly1305Mac_wp : ∀ args m Q X, poly1305MacEnvSpec args m Q X →
      Func.spec chaChaPolyEnv poly1305MacBody args m Q X :=
  Crypto.ChaChaPoly.poly1305Mac_wp

public theorem chacha20Xor_wp : ∀ args m Q X, chacha20XorEnvSpec args m Q X →
      Func.spec chaChaPolyEnv chacha20XorBody args m Q X :=
  Crypto.ChaChaPoly.chacha20Xor_wp

public theorem aeadSeal_wp : ∀ args m Q X, aeadSealEnvSpec args m Q X →
      Func.spec chaChaPolyEnv aeadSealBody args m Q X :=
  Crypto.ChaChaPoly.aeadSeal_wp

public theorem aeadOpen_wp : ∀ args m Q X, aeadOpenEnvSpec args m Q X →
      Func.spec chaChaPolyEnv aeadOpenBody args m Q X :=
  Crypto.ChaChaPoly.aeadOpen_wp

public theorem chaChaPolyMod_ok : ModuleOk chaChaPolyEnv chaChaPolyMod :=
  Crypto.ChaChaPoly.chaChaPolyMod_ok

end LeanQbe.T.Examples.HareCrypto.ChaChaPolyBridge
