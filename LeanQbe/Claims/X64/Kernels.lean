module

public import Kraken.Separation
public import LeanQbe.T.Amd64.ChaCha
public import LeanQbe.T.Amd64.Bignum
public import LeanQbe.T.Amd64.UnionFind

/-!
# Verified Native x86-64 Algorithmic Kernels (`LeanQbe/Claims/X64/Kernels.lean`)

**Assurance Level:** **Assembly** (Kraken assembly-level, layout-polymorphic over directives).

## Plain-English Claim
1. **ChaCha20 single-block permutation (`chacha20Block_x64_correct`,
   `rfc8439_vector_x64_nonvacuous`):** Overwrites `out` with `(rfcChaCha20Core init).toRows` on
   a caller-initialized 64-byte state (`out` disjoint from `inp`), preserving `inp`/regs/stack;
   matches RFC 8439 §2.3.2 on one 64-byte block.
2. **Curve25519 primitives (`{mul4x4, addMod25519, subMod25519}_x64_correct`,
   `mul4x4_x64_nonvacuous`):** Per-operation correctness for unreduced 4×4→8 limb multiplication
   and mod `p25519 = 2^255 - 19` add/sub (`limbsVal rs < p25519`), with disjoint operands.
3. **Union-Find per-operation triples (`{find, union, unionInline}_x64_correct`):** Representative
   lookup (`%rax = rep x`) and union (`merge rep x y`), both multi-function and inlined.

## Trusted Definitions (TCB)
* `rfcChaCha20Core`, `limbsVal`, `p25519`, `uf`, `merge`, `x64Target`, `Host`, `step1`.

## Explicit Non-Claims / Known Gaps
* **No constant-time / side-channel claim**: Functional I/O only (`std3`); timing/cache
  side-channels are NOT modeled or proved.
* **Scope of primitives**: ChaCha20 is a 1-block permutation (not full stream/AEAD encryption);
  `mul4x4` produces an unreduced 512-bit product (cannot chain directly; no X25519 scalar
  multiplication); Union-Find proves per-op triples only (no client equivalence-closure driver;
  no NV witnesses here for `addMod25519` or Union-Find).
* **Kraken assembly-level (`step1` over directives)**: `[hh : Host]` assumes `IsInfixAt` +
  `LabelsUnique`; NV runs fix `compiled.host` (`x64UniformLayout`). Static byte-image/JIT lifting
  lives in `AsmV2.lean` / `ByteSem.lean`.
* Standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`) enforced via
  `#guard_msgs in #print axioms`.
-/

set_option autoImplicit false

namespace LeanQbe.Claims.X64.Kernels

open Std.ExtHashMap LeanQbe.T LeanQbe.T.Amd64 LeanQbe.T.Examples.BenchmarkCertKit
open Kraken.X64
open Kraken (Labels)
open LeanQbe.T.Examples.ChaCha (State Row rfcChaCha20Core rfc8439_expected_bytes
  rfc8439_expected_words rfc8439_test_init)
open LeanQbe.T.Examples.Bignum (p25519)
open LeanQbe.T.Amd64.Bignum (mul4x4Compiled addMod25519Compiled subMod25519Compiled
  mul4x4State0)
open LeanQbe.T.Examples.UnionFind (uf merge Forest)

public section

section KeyDefinitions

/-- `chacha20BlockSpec`: ChaCha20 QBE contract reading `init` at `inp` and writing `out`. -/
public theorem chacha20BlockSpec_def (out inp : BitVec 64) (m : Mem 64) (Q : Post []) (X : XPost) :
    Examples.ChaCha.chacha20BlockSpec (out, inp, ()) m Q X ↔
      ∃ (init : State) (old : List Row) (R : Mem 64 → Prop),
        old.length = 4 ∧ (array (t := v4i32) out old ⋆ array (t := v4i32) inp init.toRows ⋆ R) m ∧
        ∀ m', (array (t := v4i32) out (rfcChaCha20Core init).toRows ⋆
          array (t := v4i32) inp init.toRows ⋆ R) m' → Q () m' := Iff.rfl

/-- RFC 8439 §2.3 ChaCha20 inner double-round: column quarter rounds then diagonal rounds. -/
public theorem rfcInnerBlock_def (s : State) :
    Examples.ChaCha.rfcInnerBlock s =
      Examples.ChaCha.rfcDiagonalRound (Examples.ChaCha.rfcColumnRound s) := rfl

/-- RFC 8439 §2.3 ChaCha20 core block function: 10 double rounds (20 rounds) + feedforward add. -/
public theorem rfcChaCha20Core_def (init : State) :
    rfcChaCha20Core init = (Examples.ChaCha.rfcRounds 10 init).add init := rfl

/-- Curve25519 prime modulus (`2^255 - 19`). -/
public theorem p25519_def : p25519 = 2 ^ 255 - 19 := rfl

/-- Base-`2^n` little-endian limb valuation (`limbsVal` base and cons step). -/
public theorem limbsVal_def {n : Nat} (a : BitVec n) (as : List (BitVec n)) :
    limbsVal (n := n) [] = 0 ∧ limbsVal (a :: as) = a.toNat + 2 ^ n * limbsVal as := ⟨rfl, rfl⟩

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
      ⟨s, Labels.label! "chacha20Block"⟩ :=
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
      ⟨ChaCha.chachaState0, Labels.label! "chacha20Block"⟩ := ChaCha.rfc8439_vector_x64_nonvacuous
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
            (mul4x4Compiled.bound "mul4x4" + 8) ⋆ R)) ⟨s, Labels.label! "mul4x4"⟩ :=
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
            (addMod25519Compiled.bound "addMod25519" + 8) ⋆ R)) ⟨s, Labels.label! "addMod25519"⟩ :=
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
            (subMod25519Compiled.bound "subMod25519" + 8) ⋆ R)) ⟨s, Labels.label! "subMod25519"⟩ :=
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
      ⟨mul4x4State0, Labels.label! "mul4x4"⟩ := Bignum.mul4x4_x64_nonvacuous
/-- Concrete execution of `addMod25519` wrapping `(p25519 - 1) + 20 = 19` mod `p25519`. -/
theorem addMod25519_x64_nonvacuous :
    letI : Host := addMod25519Compiled.host
    Eventually (step1 Host.exe) (fun st => st.pc = 0x1234 ∧ (st.data.dmem =⋆ (fun m' =>
          ∃ rs : List (BitVec 64), rs.length = 4 ∧ limbsVal rs = 19 ∧
            (array64 0x1000#64 rs ⋆ array64 0x1020#64 Bignum.nvAddA ⋆
              array64 0x1040#64 Bignum.nvAddB) m') ⋆
        region (0x0ff8#64 - BitVec.ofNat 64 (addMod25519Compiled.bound "addMod25519"))
          (addMod25519Compiled.bound "addMod25519" + 8) ⋆ emp))
      ⟨Bignum.addMod25519State0, Labels.label! "addMod25519"⟩ := Bignum.addMod25519_x64_nonvacuous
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
            (UnionFind.compiled.bound "find" + 8) ⋆ R)) ⟨s, Labels.label! "find"⟩ :=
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
            (UnionFind.compiled.bound "union" + 8) ⋆ R)) ⟨s, Labels.label! "union"⟩ :=
  UnionFind.union_x64_correct k₀ hc hu p x y n rep hx hy s ra R hp hxx hyy hsp hmem
/-- Concrete Union-Find `union(0x1000, 1, 2)` witness on `UnionFind.compiled.host`. -/
theorem union_x64_nonvacuous :
    letI : Host := UnionFind.compiled.host
    Eventually (step1 Host.exe) (fun st => st.pc = 0x1234 ∧
        (st.data.dmem =⋆ uf 0x1000#64 4 (merge id 1 2) ⋆
          region (0x0ff8#64 - BitVec.ofNat 64 (UnionFind.compiled.bound "union"))
            (UnionFind.compiled.bound "union" + 8) ⋆ emp) ∧
        merge id 1 2 1 = merge id 1 2 2 ∧ merge id 1 2 0 ≠ merge id 1 2 1)
      ⟨UnionFind.unionState0, Labels.label! "union"⟩ := UnionFind.union_x64_nonvacuous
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
            (UnionFind.compiled.bound "unionInline" + 8) ⋆ R)) ⟨s, Labels.label! "unionInline"⟩ :=
  UnionFind.unionInline_x64_correct k₀ hc hu p x y n rep hx hy s ra R hp hxx hyy hsp hmem
end

/-- info: 'LeanQbe.Claims.X64.Kernels.rfcInnerBlock_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rfcInnerBlock_def
/-- info: 'LeanQbe.Claims.X64.Kernels.rfcChaCha20Core_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rfcChaCha20Core_def
/-- info: 'LeanQbe.Claims.X64.Kernels.p25519_def' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms p25519_def
/-- info: 'LeanQbe.Claims.X64.Kernels.limbsVal_nil' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms limbsVal_nil
/-- info: 'LeanQbe.Claims.X64.Kernels.limbsVal_cons' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms limbsVal_cons
/-- info: 'LeanQbe.Claims.X64.Kernels.uf_def' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uf_def
/-- info: 'LeanQbe.Claims.X64.Kernels.merge_def' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms merge_def
/-- info: 'LeanQbe.Claims.X64.Kernels.chacha20Block_x64_correct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms chacha20Block_x64_correct
/-- info: 'LeanQbe.Claims.X64.Kernels.rfc8439_vector_x64_nonvacuous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rfc8439_vector_x64_nonvacuous
/-- info: 'LeanQbe.Claims.X64.Kernels.mul4x4_x64_correct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mul4x4_x64_correct
/-- info: 'LeanQbe.Claims.X64.Kernels.addMod25519_x64_correct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms addMod25519_x64_correct
/-- info: 'LeanQbe.Claims.X64.Kernels.subMod25519_x64_correct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms subMod25519_x64_correct
/-- info: 'LeanQbe.Claims.X64.Kernels.mul4x4_x64_nonvacuous' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mul4x4_x64_nonvacuous
/-- info: 'LeanQbe.Claims.X64.Kernels.find_x64_correct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms find_x64_correct
/-- info: 'LeanQbe.Claims.X64.Kernels.union_x64_correct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms union_x64_correct
/-- info: 'LeanQbe.Claims.X64.Kernels.unionInline_x64_correct' depends on axioms:
[propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms unionInline_x64_correct

end LeanQbe.Claims.X64.Kernels
