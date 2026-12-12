/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.ChaCha
public import LeanQbe.T.Examples.Bignum
public import LeanQbe.T.Examples.UnionFind
public import LeanQbe.T.Logic.MemLemmas

/-!
# Shared Arch-Free Separation-Logic Predicates for `WorkloadsAudit{X64,Arm64}`

Target-neutral (`0` Amd64/Arm64/Kraken-ISA imports) `@[expose] abbrev` memory and postcondition
predicates shared across `WorkloadsAuditX64` and `WorkloadsAuditArm64`. Every abbreviation reduces
definitionally to the underlying separation-logic formula so headline theorem types are 100%
preserved.
-/

set_option autoImplicit false

public section

namespace WorkloadsAuditCommon

open Std.ExtHashMap
open LeanQbe.T LeanQbe.T.ProofUtil LeanQbe.T.Examples

abbrev stackRegion (sp : BitVec 64) (bound extra : Nat) : Mem 64 → Prop :=
  region (sp - BitVec.ofNat 64 bound) (bound + extra)

abbrev stackEntryWithRa (sp : BitVec 64) (bound : Nat) (ra : BitVec 64) :
    Mem 64 → Prop :=
  region (sp - BitVec.ofNat 64 bound) bound ⋆ cell64 sp ra

abbrev chachaInMem (out inp : BitVec 64) (old : List ChaCha.Row)
    (init : ChaCha.State) : Mem 64 → Prop :=
  array (t := v4i32) out old ⋆ array (t := v4i32) inp init.toRows

abbrev chachaOutMem (out inp : BitVec 64) (init : ChaCha.State) : Mem 64 → Prop :=
  array (t := v4i32) out (ChaCha.rfcChaCha20Core init).toRows ⋆
    array (t := v4i32) inp init.toRows

abbrev chachaRfcMemPost (dmem : Mem 64) (exitFrame : Mem 64 → Prop) : Prop :=
  dmem.loadBytes 0x1000#64 64 = some ChaCha.rfc8439_expected_bytes ∧
    ∃ res : ChaCha.State,
      res.toWords = ChaCha.rfc8439_expected_words ∧
      res.toBytes = ChaCha.rfc8439_expected_bytes ∧
      (dmem =⋆
        (array (t := v4i32) 0x1000#64 res.toRows ⋆
          array (t := v4i32) 0x1040#64 ChaCha.rfc8439_test_init.toRows) ⋆
        exitFrame ⋆ emp)

abbrev bignumBufs (out pa pb : BitVec 64) (rs as bs : List (BitVec 64)) :
    Mem 64 → Prop :=
  array64 out rs ⋆ array64 pa as ⋆ array64 pb bs

abbrev mul4x4OutMem (out pa pb : BitVec 64) (as bs : List (BitVec 64)) :
    Mem 64 → Prop :=
  fun m' => ∃ rs : List (BitVec 64), rs.length = 8 ∧
    limbsVal rs = limbsVal as * limbsVal bs ∧ (bignumBufs out pa pb rs as bs) m'

abbrev add25519OutMem (out pa pb : BitVec 64) (as bs : List (BitVec 64)) :
    Mem 64 → Prop :=
  fun m' => ∃ rs : List (BitVec 64), rs.length = 4 ∧
    limbsVal rs = (limbsVal as + limbsVal bs) % Bignum.p25519 ∧
    limbsVal rs < Bignum.p25519 ∧ (bignumBufs out pa pb rs as bs) m'

abbrev sub25519OutMem (out pa pb : BitVec 64) (as bs : List (BitVec 64)) :
    Mem 64 → Prop :=
  fun m' => ∃ rs : List (BitVec 64), rs.length = 4 ∧
    limbsVal rs = (if limbsVal bs ≤ limbsVal as then limbsVal as - limbsVal bs
                   else limbsVal as + Bignum.p25519 - limbsVal bs) ∧
    limbsVal rs < Bignum.p25519 ∧ (bignumBufs out pa pb rs as bs) m'

abbrev mod25519NvOutMem (wantVal : Nat) (nvA nvB : List (BitVec 64)) : Mem 64 → Prop :=
  fun m' => ∃ rs : List (BitVec 64), rs.length = 4 ∧ limbsVal rs = wantVal ∧
    (bignumBufs 0x1000#64 0x1020#64 0x1040#64 rs nvA nvB) m'

abbrev ufUnionNvPost (dmem : Mem 64) (exitFrame : Mem 64 → Prop) : Prop :=
  (dmem =⋆ UnionFind.uf 0x1000#64 4 (UnionFind.merge id 1 2) ⋆ exitFrame ⋆ emp) ∧
    UnionFind.merge id 1 2 1 = UnionFind.merge id 1 2 2 ∧
    UnionFind.merge id 1 2 0 ≠ UnionFind.merge id 1 2 1

end WorkloadsAuditCommon
