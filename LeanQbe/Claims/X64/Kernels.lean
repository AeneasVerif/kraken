module

public import Kraken.Separation
public import LeanQbe.T.Amd64.ChaCha
public import LeanQbe.T.Amd64.Bignum
public import LeanQbe.T.Amd64.UnionFind

/-!
# Verified Native x86-64 Algorithmic Kernels (`LeanQbe/Claims/X64/Kernels.lean`)

## Plain-English Claim
1. **ChaCha20 (`chacha20Block_x64_correct`, `rfc8439_vector_x64_nonvacuous`):** Overwrites `out`
   with `(rfcChaCha20Core init).toRows`, preserving `inp`/regs/stack; matches RFC 8439 §2.3.2.
2. **Curve25519 (`{mul4x4, addMod25519, subMod25519}_x64_correct`, `mul4x4_x64_nonvacuous`):**
   Exact 4×4→8 limb multiplication and mod `p25519 = 2^255 - 19` add/sub (`limbsVal rs < p25519`).
3. **Union-Find (`{find, union, unionInline}_x64_correct`):** Representative lookup (`%rax = rep x`)
   and union (`merge rep x y`), both multi-function (`union` calls `find`) and inlined.

## Trusted Definitions (TCB)
* `rfcChaCha20Core`, `limbsVal`, `p25519`, `uf`, `merge`, `x64Target`, `Host`, `step1`.

## Explicit Non-Claims / Known Gaps (at `7b775244`)
* **Functional I/O only (`O6`)**: Constant-time/side-channel timing is out of scope.
* **Host placement**: `[hh : Host]` assumes `IsInfixAt Host.prog k₀` + `LabelsUnique`; NV runs fix
  `compiled.host`. Binary/JIT emission lives in `AsmAndJit`. `std3` axioms only.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.X64.Kernels

open Std.ExtHashMap Kraken LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.BenchmarkCertKit
open LeanQbe.T.Examples.ChaCha (State Row rfcChaCha20Core rfc8439_expected_bytes
  rfc8439_expected_words rfc8439_test_init)
open LeanQbe.T.Examples.Bignum (p25519)
open LeanQbe.T.Amd64.Bignum (mul4x4Compiled addMod25519Compiled subMod25519Compiled
  mul4x4State0)
open LeanQbe.T.Examples.UnionFind (uf merge Forest)

public section

section KeyDefinitions

/-- RFC 8439 §2.3 ChaCha20 inner double-round: column quarter rounds then diagonal rounds. -/
public theorem rfcInnerBlock_def (s : State) :
    Examples.ChaCha.rfcInnerBlock s =
      Examples.ChaCha.rfcDiagonalRound (Examples.ChaCha.rfcColumnRound s) := rfl

/-- RFC 8439 §2.3 ChaCha20 core block function: 10 double rounds (20 rounds) + feedforward add. -/
public theorem rfcChaCha20Core_def (init : State) :
    rfcChaCha20Core init = (Examples.ChaCha.rfcRounds 10 init).add init := rfl

/-- Curve25519 prime modulus (`2^255 - 19`). -/
public theorem p25519_def : p25519 = 2 ^ 255 - 19 := rfl

/-- Empty 64-bit limb list evaluates to `0`. -/
public theorem limbsVal_nil : limbsVal ([] : List (BitVec 64)) = 0 := rfl

/-- Little-endian `2^64`-radix value of multi-precision 64-bit limbs. -/
public theorem limbsVal_cons (x : BitVec 64) (xs : List (BitVec 64)) :
    limbsVal (x :: xs) = x.toNat + 2 ^ 64 * limbsVal xs := rfl

/-- Union-Find separation predicate: an `n`-element valid parent/rank forest laid out at `p`. -/
public theorem uf_def (p : BitVec 64) (n : Nat) (rep : BitVec 64 → BitVec 64) :
    uf p n rep = (fun m => ∃ parent rank, Forest n parent rep rank ∧ array64 p parent m) := rfl

/-- Disjoint-set `merge` specification: maps every element in `x`'s class to `y`'s root. -/
public theorem merge_def (rep : BitVec 64 → BitVec 64) (x y : BitVec 64) :
    merge rep x y = (fun i => if rep i = rep x then rep y else rep i) := rfl

end KeyDefinitions

/-- Arbitrary-`Host` ChaCha20 block function correctness (RFC 8439 spec). -/
theorem chacha20Block_x64_correct [hh : Host] (k₀ : Nat) (out inp : BitVec 64)
    (hc : ChaCha.compiled.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (init : State) (old : List Row) (hold : old.length = 4) (s : MachineData)
    (ra : Int64) (R : Mem 64 → Prop) (hout : s.regs.get64 .rdi = out)
    (hinp : s.regs.get64 .rsi = inp) (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆ (array (t := v4i32) out old ⋆ array (t := v4i32) inp init.toRows) ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (ChaCha.compiled.bound "chacha20Block"))
        (ChaCha.compiled.bound "chacha20Block") ⋆ cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe) (fun st => st.pc = ra ∧ (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14,
          .r15], st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧ (st.data.dmem =⋆ (array (t := v4i32)
            out (rfcChaCha20Core init).toRows ⋆ array (t := v4i32) inp init.toRows) ⋆
          region (s.regs.get64 .rsp - BitVec.ofNat 64 (ChaCha.compiled.bound "chacha20Block"))
            (ChaCha.compiled.bound "chacha20Block" + 8) ⋆ R))
      ⟨s, Labels.label "chacha20Block"⟩ :=
  ChaCha.chacha20Block_x64_correct k₀ hc hu out inp init old hold s ra R hout hinp hsp hmem
/-- Unconditional concrete RFC 8439 §2.3.2 execution witness on `ChaCha.compiled.host`. -/
theorem rfc8439_vector_x64_nonvacuous :
    letI : Host := ChaCha.compiled.host
    Eventually (step1 Host.exe) (fun st => st.pc = 0x1234 ∧
        st.data.dmem.loadBytes 0x1000#64 64 = some rfc8439_expected_bytes ∧
        ∃ res : State, res.toWords = rfc8439_expected_words ∧
          res.toBytes = rfc8439_expected_bytes ∧ (st.data.dmem =⋆ (array (t := v4i32)
              0x1000#64 res.toRows ⋆ array (t := v4i32) 0x1040#64 rfc8439_test_init.toRows) ⋆
            region (0x0ff8#64 - BitVec.ofNat 64 (ChaCha.compiled.bound "chacha20Block"))
              (ChaCha.compiled.bound "chacha20Block" + 8) ⋆ emp))
      ⟨ChaCha.chachaState0, Labels.label "chacha20Block"⟩ := ChaCha.rfc8439_vector_x64_nonvacuous
/-- Arbitrary-`Host` correctness of 4×4→8 limb multiplication `mul4x4`. -/
theorem mul4x4_x64_correct [hh : Host] (k₀ : Nat)
    (hc : mul4x4Compiled.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (out pa pb : BitVec 64) (as bs out0 : List (BitVec 64)) (has : as.length = 4)
    (hbs : bs.length = 4) (hout : out0.length = 8) (s : MachineData) (ra : Int64)
    (R : Mem 64 → Prop) (hout_reg : s.regs.get64 .rdi = out) (hpa : s.regs.get64 .rsi = pa)
    (hpb : s.regs.get64 .rdx = pb) (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆ (array64 out out0 ⋆ array64 pa as ⋆ array64 pb bs) ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (mul4x4Compiled.bound "mul4x4"))
        (mul4x4Compiled.bound "mul4x4") ⋆ cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe) (fun st => st.pc = ra ∧ (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14,
          .r15], st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧ (st.data.dmem =⋆ (fun m' =>
          ∃ rs : List (BitVec 64), rs.length = 8 ∧ limbsVal rs = limbsVal as * limbsVal bs ∧
            (array64 out rs ⋆ array64 pa as ⋆ array64 pb bs) m') ⋆
          region (s.regs.get64 .rsp - BitVec.ofNat 64 (mul4x4Compiled.bound "mul4x4"))
            (mul4x4Compiled.bound "mul4x4" + 8) ⋆ R)) ⟨s, Labels.label "mul4x4"⟩ :=
  Bignum.mul4x4_x64_correct k₀ hc hu out pa pb as bs out0 has hbs hout s ra R hout_reg hpa hpb
    hsp hmem
/-- Arbitrary-`Host` correctness of Curve25519 addition `addMod25519` (mod `2^255 - 19`). -/
theorem addMod25519_x64_correct [hh : Host] (k₀ : Nat)
    (hc : addMod25519Compiled.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (out pa pb : BitVec 64) (as bs out0 : List (BitVec 64)) (has : as.length = 4)
    (hbs : bs.length = 4) (hout : out0.length = 4) (ha_lt : limbsVal as < p25519)
    (hb_lt : limbsVal bs < p25519) (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hout_reg : s.regs.get64 .rdi = out) (hpa : s.regs.get64 .rsi = pa)
    (hpb : s.regs.get64 .rdx = pb) (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆ (array64 out out0 ⋆ array64 pa as ⋆ array64 pb bs) ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (addMod25519Compiled.bound "addMod25519"))
        (addMod25519Compiled.bound "addMod25519") ⋆ cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe) (fun st => st.pc = ra ∧ (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14,
          .r15], st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧ (st.data.dmem =⋆ (fun m' =>
          ∃ rs : List (BitVec 64), rs.length = 4 ∧ limbsVal rs = (limbsVal as + limbsVal bs) %
            p25519 ∧ limbsVal rs < p25519 ∧ (array64 out rs ⋆ array64 pa as ⋆ array64 pb bs) m') ⋆
          region (s.regs.get64 .rsp - BitVec.ofNat 64 (addMod25519Compiled.bound "addMod25519"))
            (addMod25519Compiled.bound "addMod25519" + 8) ⋆ R)) ⟨s, Labels.label "addMod25519"⟩ :=
  Bignum.addMod25519_x64_correct k₀ hc hu out pa pb as bs out0 has hbs hout ha_lt hb_lt s ra R
    hout_reg hpa hpb hsp hmem
/-- Arbitrary-`Host` correctness of Curve25519 subtraction `subMod25519` (mod `2^255 - 19`). -/
theorem subMod25519_x64_correct [hh : Host] (k₀ : Nat)
    (hc : subMod25519Compiled.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (out pa pb : BitVec 64) (as bs out0 : List (BitVec 64)) (has : as.length = 4)
    (hbs : bs.length = 4) (hout : out0.length = 4) (ha_lt : limbsVal as < p25519)
    (hb_lt : limbsVal bs < p25519) (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hout_reg : s.regs.get64 .rdi = out) (hpa : s.regs.get64 .rsi = pa)
    (hpb : s.regs.get64 .rdx = pb) (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆ (array64 out out0 ⋆ array64 pa as ⋆ array64 pb bs) ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (subMod25519Compiled.bound "subMod25519"))
        (subMod25519Compiled.bound "subMod25519") ⋆ cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe) (fun st => st.pc = ra ∧ (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14,
          .r15], st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧ (st.data.dmem =⋆ (fun m' =>
          ∃ rs : List (BitVec 64), rs.length = 4 ∧ limbsVal rs = (if limbsVal bs ≤ limbsVal as then
              limbsVal as - limbsVal bs else limbsVal as + p25519 - limbsVal bs) ∧
            limbsVal rs < p25519 ∧ (array64 out rs ⋆ array64 pa as ⋆ array64 pb bs) m') ⋆
          region (s.regs.get64 .rsp - BitVec.ofNat 64 (subMod25519Compiled.bound "subMod25519"))
            (subMod25519Compiled.bound "subMod25519" + 8) ⋆ R)) ⟨s, Labels.label "subMod25519"⟩ :=
  Bignum.subMod25519_x64_correct k₀ hc hu out pa pb as bs out0 has hbs hout ha_lt hb_lt s ra R
    hout_reg hpa hpb hsp hmem
/-- Unconditional concrete `mul4x4` execution witness on `mul4x4Compiled.host`. -/
theorem mul4x4_x64_nonvacuous :
    letI : Host := mul4x4Compiled.host
    Eventually (step1 Host.exe) (fun st => st.pc = 0x1234 ∧ (st.data.dmem =⋆ (fun m' =>
          ∃ rs : List (BitVec 64), rs.length = 8 ∧ limbsVal rs = limbsVal nvMulA * limbsVal nvMulB ∧
            (array64 0x1000#64 rs ⋆ array64 0x1040#64 nvMulA ⋆ array64 0x1060#64 nvMulB) m') ⋆
        region (0x0ff8#64 - BitVec.ofNat 64 (mul4x4Compiled.bound "mul4x4"))
          (mul4x4Compiled.bound "mul4x4" + 8) ⋆ emp))
      ⟨mul4x4State0, Labels.label "mul4x4"⟩ := Bignum.mul4x4_x64_nonvacuous
/-- Arbitrary-`Host` correctness of Union-Find `find`. -/
theorem find_x64_correct [hh : Host] (k₀ : Nat)
    (hc : UnionFind.compiled.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (p x : BitVec 64) (n : Nat) (rep : BitVec 64 → BitVec 64) (hx : x.toNat < n)
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop) (hp : s.regs.get64 .rdi = p)
    (hxx : s.regs.get64 .rsi = x) (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0)
    (hmem : s.dmem =⋆ uf p n rep ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (UnionFind.compiled.bound "find"))
        (UnionFind.compiled.bound "find") ⋆ cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe) (fun st => st.pc = ra ∧ st.data.regs.get64 .rax = rep x ∧
        (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14, .r15], st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧ (st.data.dmem =⋆ uf p n rep ⋆
          region (s.regs.get64 .rsp - BitVec.ofNat 64 (UnionFind.compiled.bound "find"))
            (UnionFind.compiled.bound "find" + 8) ⋆ R)) ⟨s, Labels.label "find"⟩ :=
  UnionFind.find_x64_correct k₀ hc hu p x n rep hx s ra R hp hxx hsp hmem
/-- Arbitrary-`Host` correctness of multi-function Union-Find `union`. -/
theorem union_x64_correct [hh : Host] (k₀ : Nat) (p x y : BitVec 64)
    (hc : UnionFind.compiled.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (n : Nat) (rep : BitVec 64 → BitVec 64) (hx : x.toNat < n) (hy : y.toNat < n)
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop) (hp : s.regs.get64 .rdi = p)
    (hxx : s.regs.get64 .rsi = x) (hyy : s.regs.get64 .rdx = y)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0) (hmem : s.dmem =⋆ uf p n rep ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (UnionFind.compiled.bound "union"))
        (UnionFind.compiled.bound "union") ⋆ cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe) (fun st => st.pc = ra ∧ (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14,
          .r15], st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧ (st.data.dmem =⋆ uf p n (merge rep x y)
          ⋆ region (s.regs.get64 .rsp - BitVec.ofNat 64 (UnionFind.compiled.bound "union"))
            (UnionFind.compiled.bound "union" + 8) ⋆ R)) ⟨s, Labels.label "union"⟩ :=
  UnionFind.union_x64_correct k₀ hc hu p x y n rep hx hy s ra R hp hxx hyy hsp hmem
/-- Arbitrary-`Host` correctness of inlined Union-Find `unionInline`. -/
theorem unionInline_x64_correct [hh : Host] (k₀ : Nat) (p x y : BitVec 64)
    (hc : UnionFind.compiled.code.IsInfixAt Host.prog k₀) (hu : Host.LabelsUnique)
    (n : Nat) (rep : BitVec 64 → BitVec 64) (hx : x.toNat < n) (hy : y.toNat < n)
    (s : MachineData) (ra : Int64) (R : Mem 64 → Prop) (hp : s.regs.get64 .rdi = p)
    (hxx : s.regs.get64 .rsi = x) (hyy : s.regs.get64 .rdx = y)
    (hsp : (s.regs.get64 .rsp + 8#64).toNat % 16 = 0) (hmem : s.dmem =⋆ uf p n rep ⋆
      (region (s.regs.get64 .rsp - BitVec.ofNat 64 (UnionFind.compiled.bound "unionInline"))
        (UnionFind.compiled.bound "unionInline") ⋆ cell64 (s.regs.get64 .rsp) ra.toBitVec) ⋆ R) :
    Eventually (step1 Host.exe) (fun st => st.pc = ra ∧ (∀ r ∈ [Reg64.rbx, .rbp, .r12, .r13, .r14,
          .r15], st.data.regs.get64 r = s.regs.get64 r) ∧
        st.data.regs.get64 .rsp = s.regs.get64 .rsp + 8#64 ∧ (st.data.dmem =⋆ uf p n (merge rep x y)
          ⋆ region (s.regs.get64 .rsp - BitVec.ofNat 64 (UnionFind.compiled.bound "unionInline"))
            (UnionFind.compiled.bound "unionInline" + 8) ⋆ R)) ⟨s, Labels.label "unionInline"⟩ :=
  UnionFind.unionInline_x64_correct k₀ hc hu p x y n rep hx hy s ra R hp hxx hyy hsp hmem
end

#print axioms rfcInnerBlock_def
#print axioms rfcChaCha20Core_def
#print axioms p25519_def
#print axioms limbsVal_nil
#print axioms limbsVal_cons
#print axioms uf_def
#print axioms merge_def
#print axioms chacha20Block_x64_correct
#print axioms rfc8439_vector_x64_nonvacuous
#print axioms mul4x4_x64_correct
#print axioms addMod25519_x64_correct
#print axioms subMod25519_x64_correct
#print axioms mul4x4_x64_nonvacuous
#print axioms find_x64_correct
#print axioms union_x64_correct
#print axioms unionInline_x64_correct

end LeanQbe.Claims.X64.Kernels
