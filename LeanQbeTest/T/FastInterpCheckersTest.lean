/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

import LeanQbe.T.Examples.FastInterp.Kit
import LeanQbe.T.Examples.FastInterp.AriscaFi
import LeanQbe.T.Examples.FastInterp.AriscaFiLemmas
import LeanQbe.T.Examples.FastInterp.CecFi
import LeanQbe.T.Examples.FastInterp.CecFiLemmas
import LeanQbe.T.Examples.FastInterp.LratFiLemmas
import LeanQbe.T.FastInterp.Compile
import LeanQbe.T.FlatInterp
import LeanQbe.T.Notation
meta import LeanQbe.T.Examples.FastInterp.Kit
meta import LeanQbe.T.Examples.FastInterp.AriscaFi
meta import LeanQbe.T.Examples.FastInterp.CecFi
meta import LeanQbe.T.Examples.Arisca.Src.Module
meta import LeanQbe.T.Examples.LratBytes.Spec.Lib.Module
meta import LeanQbe.T.Examples.LratBytes.Ref.Format
meta import LeanQbe.T.FastInterp.Compile
meta import LeanQbe.T.FlatInterp
meta import LeanQbe.T.Notation

/-!
# FastInterp Checkers Base-0 Wrapper Test Suite (`FastInterpCheckersTest`)

Exercises and audits all `sd2-checkers-fi` deliverables (`0` ISA imports, `<= std3` axioms):
1. Lowering, signature, WF, acyclicity, and `fiSupported` / `compile` checks on `arisca_check_fi`,
   `ariscaFiMod`, `cec_check_fi`, `cec_fd_check_fi`, and `lratBytesModule`.
2. Base-0 regression test: raw `arisca_check_bytes` returns `0` at `base = 0` even on a valid
   `2×2` multiplier certificate, whereas `arisca_check_fi` passes non-null pointers and accepts
   (`20`) on real `ariscaFiMod`!
3. Live base-0 `interpFn` forwarding & alignment tests for `arisca_check_fi`, `cec_check_fi`
   (including strict `(work & 7) == 0` / `(work & 63) == 0`), `cec_fd_check_fi`, and real
   `lratBytesModule` (`accept = 1`, `reject = 0`).
4. Single-line `#print axioms` audit (`<= std3`) on every exported theorem in `AriscaFiLemmas`,
   `CecFiLemmas`, and `LratFiLemmas`.
-/

set_option autoImplicit false

namespace LeanQbeTest.T.FastInterpCheckersTest

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.Examples.FastInterp
open LeanQbe.T.Examples.Arisca.Src.Module
open LeanQbe.T.Examples.LratBytes

/-! ## 1. Lowering, Signatures, Acyclicity & `fiSupported` Checks -/

#guard arisca_check_fi.name == "arisca_check_fi"
#guard arisca_check_fi.as == [i64, i64, i64, i64, i64, i64]
#guard arisca_check_fi.rs == [i64]
#guard ariscaFiWrapMod.checkAcyclic == true
#guard ariscaFiWrapMod.exits == []
#guard ariscaFiMod.fns.length == 46
#guard ariscaFiMod.externs.isEmpty
#guard ariscaFiMod.exits.isEmpty

#guard cec_check_fi.name == "cec_check_fi"
#guard cec_check_fi.as == [i64, i64, i64, i64, i64, i64]
#guard cec_check_fi.rs == [i64]
#guard cecFiWrapMod.checkAcyclic == true
#guard cecFiWrapMod.exits == []

#guard cec_fd_check_fi.name == "cec_fd_check_fi"
#guard cec_fd_check_fi.as == [i64, i64, i64, i64, i64, i64]
#guard cec_fd_check_fi.rs == [i64]
#guard cecFdFiWrapMod.checkAcyclic == true
#guard cecFdFiWrapMod.exits == []

-- `fiSupported` and pure bytecode `compile` checks on small closed modules.
#guard lratBytesModule.fiSupported == true
#guard (compile lratBytesModule).isOk == true
#guard ariscaModule.fiSupported == true
#guard ariscaFiMod.fiSupported == true
#guard (compile ariscaFiMod).isOk == true

/-! ## 2. Base-0 `arisca_check_bytes` Regression vs `arisca_check_fi` Wrapper -/

private def u32BytesLE (w : UInt32) : List UInt8 :=
  [ w.toUInt8, (w >>> 8).toUInt8, (w >>> 16).toUInt8, (w >>> 24).toUInt8 ]

/-- Concrete `2×2`-bit unsigned multiplier binary AIGER (`48` bytes). -/
private def mul2AigBytes : List UInt8 :=
  [ 97, 105, 103, 32, 49, 52, 32, 52, 32, 48, 32, 52, 32, 49, 48, 10
  , 49, 48, 10, 50, 50, 10, 50, 56, 10, 50, 52, 10
  , 4, 4, 4, 6, 8, 2, 8, 4, 4, 2, 5, 2, 1, 2, 6, 2, 7, 2, 1, 2 ]

/-- Concrete valid ART v1.5 certificate for `mul2AigBytes` (`248` bytes). -/
private def mul2ArtBytes : List UInt8 :=
  ([ 0x31545241, 1, 0, 4, 4, 12, 6, 0, 6, 62
   , 2, 4, 6, 8, 10, 12, 14, 16, 18, 22, 24, 28
   , 0, 1, 2, 3, 8, 18, 22, 20
   , 1, 4, 0, 4, 1, 5, 0, 6, 1, 6, 2, 4, 1, 7, 2, 6
   , 6, 8, 9, 10, 12, 6, 10, 11, 14, 16
   , 22, 18, 14, 12, 10, 8 ] : List UInt32).flatMap u32BytesLE

private def ariscaRawEntryFn : Fn :=
  ⟨"arisca_check_bytes", [i64, i64, i64, i64, i64, i64], [i64],
    LeanQbe.T.Examples.Arisca.Src.Driver.arisca_check_bytes_body⟩

-- Regression: calling `arisca_check_bytes` directly at `base = 0` silently returns `0` (reject)
-- on a valid `2×2` multiplier because `aig_ptr == 0` trips the null guard!
#guard
  match interpFn ariscaModule 1000 ariscaRawEntryFn
      (fiCanonArgs mul2AigBytes.length mul2ArtBytes.length 2048)
      ((fiInitBytes mul2AigBytes mul2ArtBytes 2048).At 0#64) with
  | .ok (r, ()) _ => r == 0#64
  | _ => false

-- Mock callee verifying `arisca_check_fi` passes strictly non-null, 64-aligned inner pointers
-- and exact inner lengths `(16, len1 - 16, len1, len2, align64(len1+len2), n - pad)`.
private def mockAriscaCheckBytesFn : Fn :=
  tqbe $arisca_check_bytes(%p1:l, %l1:l, %p2:l, %l2:l, %w:l, %wc:l) -> l {
    %z1:b = ceql %p1, 0
    jnz %z1, { ret 999 }, {
      %z2:b = ceql %p2, 0
      jnz %z2, { ret 998 }, {
        %zw:b = ceql %w, 0
        jnz %zw, { ret 997 }, {
          %al:l = and %w, 63
          %badal:b = cnel %al, 0
          jnz %badal, { ret 996 }, {
            %a:l = add %p1, %l1
            %b:l = add %a, %p2
            %c:l = add %b, %l2
            %d:l = add %c, %w
            %e:l = add %d, %wc
            ret %e
          }
        }
      }
    }
  }

private def mockAriscaFiMod : Module :=
  ariscaFiModOf { fns := [mockAriscaCheckBytesFn], externs := [], exits := [] }

#guard mockAriscaFiMod.fiSupported == true

private def runMockAriscaFi (bs1 bs2 : List UInt8) (n : Nat) : Option (BitVec 64) :=
  match interpFn mockAriscaFiMod 64 arisca_check_fi
      (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64) with
  | .ok (r, ()) _ => some r
  | _ => none

#guard runMockAriscaFi [1, 2, 3] [4, 5] 128 == some 0#64
#guard runMockAriscaFi (ariscaFiInput1List [1, 2, 3]) [4, 5] 42 == some 0#64
#guard runMockAriscaFi (ariscaFiInput1List [1, 2, 3]) [4, 5] 43 ==
  some (BitVec.ofNat 64 (16 + 3 + 19 + 2 + 64 + 0))
#guard runMockAriscaFi (ariscaFiInput1List mul2AigBytes) mul2ArtBytes 1024 ==
  some (BitVec.ofNat 64 (16 + 48 + 64 + 248 + 320 + (1024 - 8)))

-- End-to-end live base-0 acceptance on REAL `ariscaFiMod`: whereas raw `arisca_check_bytes`
-- returned `0` above on the exact same `2×2` multiplier, `arisca_check_fi` accepts (`20#64`)!
#guard
  let bs1 := ariscaFiInput1List mul2AigBytes
  match interpFn ariscaFiMod 50000 arisca_check_fi
      (fiCanonArgs bs1.length mul2ArtBytes.length 16384)
      ((fiInitBytes bs1 mul2ArtBytes 16384).At 0#64) with
  | .ok (r, ()) _ => r == 20#64
  | _ => false

/-! ## 3. Base-0 `cec_check_fi` & `cec_fd_check_fi` Forwarding & `fiSupported` Tests -/

private def mockCecCheckBytesFn : Fn :=
  tqbe $cec_check_bytes(%p1:l, %l1:l, %p2:l, %l2:l, %w:l, %wc:l) -> l {
    %z1:b = ceql %p1, 0
    jnz %z1, { ret 999 }, {
      %zw:b = ceql %w, 0
      jnz %zw, { ret 998 }, {
        %al8:l = and %w, 7
        %bad8:b = cnel %al8, 0
        jnz %bad8, { ret 997 }, {
          %al64:l = and %w, 63
          %bad64:b = cnel %al64, 0
          jnz %bad64, { ret 996 }, {
            %a:l = add %p1, %l1
            %b:l = add %a, %p2
            %c:l = add %b, %l2
            %d:l = add %c, %w
            %e:l = add %d, %wc
            ret %e
          }
        }
      }
    }
  }

private def mockCecFiMod : Module :=
  cecFiModOf { fns := [mockCecCheckBytesFn], externs := [], exits := [] }

#guard mockCecFiMod.fiSupported == true
#guard (compile mockCecFiMod).isOk == true

private def runMockCecFi (bs1 bs2 : List UInt8) (n : Nat) : Option (BitVec 64) :=
  match interpFn mockCecFiMod 64 cec_check_fi
      (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64) with
  | .ok (r, ()) _ => some r
  | _ => none

-- Short input (`len1 < 16`) and tiny output (`n < pad`) return `0`.
#guard runMockCecFi [1, 2, 3, 4] [] 256 == some 0#64
#guard runMockCecFi (cecFiInput1List [1, 2, 3]) [] 44 == some 0#64
-- Unaligned `po = 19` aligns up to `w = 64` (`(w & 7) == 0`, `(w & 63) == 0`), `cap = 200 - 45`.
#guard runMockCecFi (cecFiInput1List [1, 2, 3]) [] 200 ==
  some (BitVec.ofNat 64 (16 + 3 + 19 + 0 + 64 + 155))

private def mockCecFdCheckBytesFn : Fn :=
  tqbe $cec_fd_check_bytes(%p1:l, %l1:l, %p2:l, %l2:l, %po:l, %n:l) -> l {
    %z1:b = ceql %p1, 0
    jnz %z1, { ret 999 }, {
      %zpo:b = ceql %po, 0
      jnz %zpo, { ret 998 }, {
        %a:l = add %p1, %l1
        %b:l = add %a, %p2
        %c:l = add %b, %l2
        %d:l = add %c, %po
        %e:l = add %d, %n
        ret %e
      }
    }
  }

private def mockCecFdFiMod : Module :=
  cecFdFiModOf { fns := [mockCecFdCheckBytesFn], externs := [], exits := [] }

#guard mockCecFdFiMod.fiSupported == true
#guard (compile mockCecFdFiMod).isOk == true

private def runMockCecFdFi (bs1 bs2 : List UInt8) (n : Nat) : Option (BitVec 64) :=
  match interpFn mockCecFdFiMod 64 cec_fd_check_fi
      (fiCanonArgs bs1.length bs2.length n) ((fiInitBytes bs1 bs2 n).At 0#64) with
  | .ok (r, ()) _ => some r
  | _ => none

#guard runMockCecFdFi [1, 2, 3] [] 128 == some 0#64
#guard runMockCecFdFi (cecFdFiInput1List [10, 20, 30, 40]) [50, 60] 128 ==
  some (BitVec.ofNat 64 (16 + 4 + 20 + 2 + 22 + 128))

/-! ## 4. Real Base-0 `lratBytesModule` Execution (`accept = 1`, `reject = 0`) -/

private def lratEntryFn : Fn :=
  ⟨"lrat_check_bytes", [i64, i64, i64, i64, i64, i64], [i64], lratCheckBytes⟩

private def runLratBase0 (cnf prf : List UInt8) (n : Nat) : Option (BitVec 64) :=
  match interpFn lratBytesModule 10000 lratEntryFn
      (fiCanonArgs cnf.length prf.length n) ((fiInitBytes cnf prf n).At 0#64) with
  | .ok (r, ()) _ => some r
  | _ => none

#guard runLratBase0 nvDimacsBytes nvLratAcceptBytes 512 == some 1#64
#guard runLratBase0 nvDimacsBytes nvLratRejectBytes 512 == some 0#64

/-! ## 5. Single-Line Axiom Audit (`<= std3`) -/

#print axioms LeanQbe.T.Examples.FastInterp.arisca_check_fi_sig
#print axioms LeanQbe.T.Examples.FastInterp.arisca_check_fi_wf
#print axioms LeanQbe.T.Examples.FastInterp.arisca_check_fi_callsOk
#print axioms LeanQbe.T.Examples.FastInterp.ariscaFiWrapMod_checkAcyclic
#print axioms LeanQbe.T.Examples.FastInterp.ariscaModule_rc_ok
#print axioms LeanQbe.T.Examples.FastInterp.ariscaRcEnv_noExit
#print axioms LeanQbe.T.Examples.FastInterp.arisca_check_fi_wp
#print axioms LeanQbe.T.Examples.FastInterp.ariscaFiMod_moduleOk
#print axioms LeanQbe.T.Examples.FastInterp.ariscaFiEnv_noExit
#print axioms LeanQbe.T.Examples.FastInterp.arisca_check_fi_base0_wp
#print axioms LeanQbe.T.Examples.FastInterp.arisca_check_fi_base0_detOutcome

#print axioms LeanQbe.T.Examples.FastInterp.cec_check_fi_sig
#print axioms LeanQbe.T.Examples.FastInterp.cec_check_fi_wf
#print axioms LeanQbe.T.Examples.FastInterp.cec_check_fi_callsOk
#print axioms LeanQbe.T.Examples.FastInterp.cecFiWrapMod_checkAcyclic
#print axioms LeanQbe.T.Examples.FastInterp.cec_fd_check_fi_sig
#print axioms LeanQbe.T.Examples.FastInterp.cec_fd_check_fi_wf
#print axioms LeanQbe.T.Examples.FastInterp.cec_fd_check_fi_callsOk
#print axioms LeanQbe.T.Examples.FastInterp.cecFdFiWrapMod_checkAcyclic
#print axioms LeanQbe.T.Examples.FastInterp.fiAlign64Bv_mod8
#print axioms LeanQbe.T.Examples.FastInterp.cec_check_fi_wp
#print axioms LeanQbe.T.Examples.FastInterp.cecFiModOf_moduleOk
#print axioms LeanQbe.T.Examples.FastInterp.cecPlanFiMod_moduleOk
#print axioms LeanQbe.T.Examples.FastInterp.cecUninlFiMod_moduleOk
#print axioms LeanQbe.T.Examples.FastInterp.cecFiEnvOf_noExit
#print axioms LeanQbe.T.Examples.FastInterp.cec_check_fi_base0_wp_of
#print axioms LeanQbe.T.Examples.FastInterp.cec_check_fi_base0_wp
#print axioms LeanQbe.T.Examples.FastInterp.cec_check_fi_base0_detOutcome
#print axioms LeanQbe.T.Examples.FastInterp.cec_fd_check_fi_wp
#print axioms LeanQbe.T.Examples.FastInterp.cecFdFiMod_moduleOk
#print axioms LeanQbe.T.Examples.FastInterp.cecFdEnv_noExit
#print axioms LeanQbe.T.Examples.FastInterp.cecFdFiEnv_noExit
#print axioms LeanQbe.T.Examples.FastInterp.cec_fd_check_fi_base0_wp
#print axioms LeanQbe.T.Examples.FastInterp.cec_fd_check_fi_base0_detOutcome

#print axioms LeanQbe.T.Examples.FastInterp.lratBytesModule_externs
#print axioms LeanQbe.T.Examples.FastInterp.lratBytesModule_exits
#print axioms LeanQbe.T.Examples.FastInterp.lratCheckBytes_mem_module
#print axioms LeanQbe.T.Examples.FastInterp.lratBytesExactEnv_noExit
#print axioms LeanQbe.T.Examples.FastInterp.lrat_check_bytes_base0_wp
#print axioms LeanQbe.T.Examples.FastInterp.lrat_check_bytes_base0_unsat_wp
#print axioms LeanQbe.T.Examples.FastInterp.lrat_check_bytes_base0_detOutcome
#print axioms LeanQbe.T.Examples.FastInterp.lrat_check_bytes_base0_detOutcome_unsat
#print axioms LeanQbe.T.Examples.FastInterp.lrat_check_bytes_base0_encoded_unsat

end LeanQbeTest.T.FastInterpCheckersTest
