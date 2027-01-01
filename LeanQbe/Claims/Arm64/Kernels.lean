module
public import LeanQbe.T.Arm64.ChaCha
public import LeanQbe.T.Arm64.Bignum
public import LeanQbe.T.Arm64.UnionFind

/-!
# Verified Algorithmic Kernels on AAPCS64 (`LeanQbe/Claims/Arm64/Kernels.lean`)

**Assurance Level:** **Assembly** (Kraken assembly-level, layout-polymorphic over directives).

## Plain-English Claim
1. **Scalarized ChaCha20 single-block permutation (`chacha20Block_arm64_correct`)**: Computes
   `rfcChaCha20Core init` into `out` (`keepsPacked v4i32 = false`, `out` disjoint from `inp`) on
   any `[hh : Host]`; `rfc8439_vector_arm64_nonvacuous` checks RFC 8439 §2.3.2 on one 64B block.
2. **Curve25519 primitives**: Unreduced 4×4→8 limb multiplication (`mul4x4_arm64_correct`) and
   mod `p25519` add/sub (`addMod25519_arm64_correct`, `subMod25519_arm64_correct`) on `[hh : Host]`
   with disjoint operands, plus witness `addMod25519_arm64_nonvacuous`.
3. **Union-Find per-operation triples**: `find_arm64_correct`, `union_arm64_correct`,
   `unionInline_arm64_correct`, and `union_arm64_nonvacuous`.

## Trusted Definitions (TCB) & Explicit Non-Claims / Known Gaps
* `rfcChaCha20Core`, `limbsVal`, `p25519`, `uf`, `merge`, `Forest`, Kraken AArch64 (`Mem 64`).
* **No constant-time / side-channel claim**: Functional I/O only; timing/cache side-channels
  are NOT modeled or proved (notwithstanding source docstrings in `BignumProg.lean`).
* **Scope of primitives & NV witnesses**: ChaCha20 is 1-block only (not full stream/AEAD);
  `mul4x4` is unreduced (cannot chain directly; no X25519 scalar mult; no `mul4x4` NV here);
  Union-Find proves per-op triples only (`union_arm64_nonvacuous` does not call `find`
  afterwards).
* **Kraken assembly-level (`step1` over directives)**: On AAPCS64 (`VReg := Empty`), `v4i32`
  lowers to GPRs; NV runs fix `*.host`. Standard Lean kernel axioms (`std3`) enforced via
  `#guard_msgs in #print axioms`.
-/
set_option autoImplicit false
namespace LeanQbe.Claims.Arm64.Kernels
open Std.ExtHashMap LeanQbe.T LeanQbe.T.Arm64 LeanQbe.T.Examples
open Kraken.AArch64
open Kraken (Labels)
open LeanQbe.T.Arm64.ChaCha LeanQbe.T.Arm64.Bignum LeanQbe.T.Arm64.UnionFind
open LeanQbe.T.Examples.ChaCha (State Row chacha20BlockSpec rfcRounds rfcChaCha20Core
  rfc8439_expected_bytes rfc8439_expected_words rfc8439_test_init)
open LeanQbe.T.Examples.Bignum (p25519)
open LeanQbe.T.Examples.UnionFind (Forest uf merge)
public section
section KeyDefinitions
/-- `chacha20BlockSpec`: requires 4-row `old` at `out` and `init.toRows` at `inp`, writing
`(rfcChaCha20Core init).toRows` at `out` while framing `inp` and `R`. -/
public theorem chacha20BlockSpec_def (out inp : BitVec 64) (m : Mem 64) (Q : Post []) (X : XPost) :
    chacha20BlockSpec (out, inp, ()) m Q X ↔ ∃ (init : State) (old : List Row) (R : Mem 64 → Prop),
      old.length = 4 ∧ (array (t := v4i32) out old ⋆ array (t := v4i32) inp init.toRows ⋆ R) m ∧
      ∀ m', (array (t := v4i32) out (rfcChaCha20Core init).toRows ⋆
        array (t := v4i32) inp init.toRows ⋆ R) m' → Q () m' := Iff.rfl
/-- RFC 8439 §2.3 ChaCha20 inner double-round: column quarter rounds then diagonal rounds. -/
public theorem rfcInnerBlock_def (s : State) :
    Examples.ChaCha.rfcInnerBlock s =
      Examples.ChaCha.rfcDiagonalRound (Examples.ChaCha.rfcColumnRound s) := rfl
/-- RFC 8439 §2.3 ChaCha20 core: 10 double rounds followed by feedforward word addition. -/
public theorem rfcChaCha20Core_def (init : State) :
    rfcChaCha20Core init = (rfcRounds 10 init).add init := rfl
/-- Curve25519 prime modulus `p = 2^255 - 19`. -/
public theorem p25519_def : p25519 = 2 ^ 255 - 19 := rfl
/-- Base-`2^n` little-endian limb valuation (`limbsVal` base and cons step). -/
public theorem limbsVal_def {n : Nat} (a : BitVec n) (as : List (BitVec n)) :
    limbsVal (n := n) [] = 0 ∧ limbsVal (a :: as) = a.toNat + 2 ^ n * limbsVal as := ⟨rfl, rfl⟩
/-- Empty 64-bit limb list evaluates to `0`. -/
public theorem limbsVal_nil : limbsVal ([] : List (BitVec 64)) = 0 := rfl
/-- Little-endian `2^64`-radix value of multi-precision 64-bit limbs. -/
public theorem limbsVal_cons (x : BitVec 64) (xs : List (BitVec 64)) :
    limbsVal (x :: xs) = x.toNat + 2 ^ 64 * limbsVal xs := rfl
/-- `uf p n rep`: exists parent/rank arrays forming `Forest n` backed by `array64 p parent`. -/
public theorem uf_def (p : BitVec 64) (n : Nat) (rep : BitVec 64 → BitVec 64) (m : Mem 64) :
    uf p n rep m ↔ ∃ parent rank, Forest n parent rep rank ∧ array64 p parent m := Iff.rfl
/-- `merge rep x y`: redirects `x`'s canonical class to `y`'s root (`rep y`). -/
public theorem merge_def (rep : BitVec 64 → BitVec 64) (x y : BitVec 64) :
    merge rep x y = fun i => if rep i = rep x then rep y else rep i := rfl
end KeyDefinitions

/-- Closed arbitrary-host correctness of scalarized `chacha20Block` on AArch64. -/
theorem chacha20Block_arm64_correct [hh : Host] (k₀ : Nat) (hc : ChaCha.compiled.code.IsInfixAt
    Host.prog k₀) (hu : Host.LabelsUnique) (out inp : BitVec 64) (init : State) (old : List Row)
    (hold : old.length = 4) (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hout : (s.regs.getXReg .X0).toBitVec = out) (hinp : (s.regs.getXReg .X1).toBitVec = inp)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : s.dmem =⋆ (array (t := v4i32) out old ⋆ array (t := v4i32) inp init.toRows) ⋆ region
      (s.regs.SP.toBitVec - BitVec.ofNat 64 (ChaCha.compiled.bound "chacha20Block"))
      (ChaCha.compiled.bound "chacha20Block") ⋆ R) : Eventually (step1 Host.exe) (fun st =>
      st.pc = ra ∧ (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
        st.data.regs.getXReg r = s.regs.getXReg r) ∧ st.data.regs.SP = s.regs.SP ∧
      (st.data.dmem =⋆ (array (t := v4i32) out (rfcChaCha20Core init).toRows ⋆
        array (t := v4i32) inp init.toRows) ⋆ region (s.regs.SP.toBitVec - BitVec.ofNat 64
        (ChaCha.compiled.bound "chacha20Block")) (ChaCha.compiled.bound "chacha20Block") ⋆ R))
      ⟨s, Labels.label! "chacha20Block"⟩ :=
  T.Arm64.ChaCha.chacha20Block_arm64_correct k₀ hc hu out inp init old hold s ra R hout hinp hra
    hsp hmem
/-- Concrete RFC 8439 §2.3.2 execution witness checking all 64 output bytes. -/
theorem rfc8439_vector_arm64_nonvacuous : letI : Host := chachaHost
    Eventually (step1 Host.exe) (fun st => st.pc = 0x1234 ∧
      st.data.dmem.loadBytes 0x1000#64 64 = some rfc8439_expected_bytes ∧ ∃ res : State,
      res.toWords = rfc8439_expected_words ∧ res.toBytes = rfc8439_expected_bytes ∧ (st.data.dmem =⋆
        (array (t := v4i32) 0x1000#64 res.toRows ⋆ array (t := v4i32) 0x1040#64
          rfc8439_test_init.toRows) ⋆ region (0x1000#64 - BitVec.ofNat 64
          (ChaCha.compiled.bound "chacha20Block")) (ChaCha.compiled.bound "chacha20Block") ⋆ emp))
      ⟨chachaState0, Labels.label! "chacha20Block"⟩ :=
  T.Arm64.ChaCha.rfc8439_vector_arm64_nonvacuous
/-- Arbitrary-host 4×4-limb schoolbook multiplication (`mul4x4`) on AArch64. -/
theorem mul4x4_arm64_correct [hh : Host] (k₀ : Nat) (hc : mul4x4Compiled.code.IsInfixAt Host.prog
    k₀) (hu : Host.LabelsUnique) (out pa pb : BitVec 64) (as bs out0 : List (BitVec 64))
    (has : as.length = 4) (hbs : bs.length = 4) (hout : out0.length = 8) (s : MachineData)
    (ra : Int64) (R : Mem 64 → Prop) (hout_reg : (s.regs.getXReg .X0).toBitVec = out)
    (hpa : (s.regs.getXReg .X1).toBitVec = pa) (hpb : (s.regs.getXReg .X2).toBitVec = pb)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0) (hmem : s.dmem =⋆
      (array64 out out0 ⋆ array64 pa as ⋆ array64 pb bs) ⋆ region (s.regs.SP.toBitVec -
      BitVec.ofNat 64 (mul4x4Compiled.bound "mul4x4")) (mul4x4Compiled.bound "mul4x4") ⋆ R) :
    Eventually (step1 Host.exe) (fun st => st.pc = ra ∧ (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23,
      .X24, .X25, .X26, .X27, .X28, .X29], st.data.regs.getXReg r = s.regs.getXReg r) ∧
      st.data.regs.SP = s.regs.SP ∧ (st.data.dmem =⋆ (fun m' => ∃ rs : List (BitVec 64),
        rs.length = 8 ∧ limbsVal rs = limbsVal as * limbsVal bs ∧ (array64 out rs ⋆ array64 pa as ⋆
        array64 pb bs) m') ⋆ region (s.regs.SP.toBitVec - BitVec.ofNat 64
        (mul4x4Compiled.bound "mul4x4")) (mul4x4Compiled.bound "mul4x4") ⋆ R))
      ⟨s, Labels.label! "mul4x4"⟩ := Bignum.mul4x4_arm64_correct k₀ hc hu out pa pb as bs out0 has
    hbs hout s ra R hout_reg hpa hpb hra hsp hmem
/-- Concrete execution of `mul4x4` on `p25519 * (2^192 + 2)` in `mul4x4Compiled.host`. -/
theorem mul4x4_arm64_nonvacuous : letI : Host := Bignum.mul4x4Host
    Eventually (step1 Host.exe) (fun st => st.pc = 0x1234 ∧ (st.data.dmem =⋆ (fun m' =>
        ∃ rs : List (BitVec 64), rs.length = 8 ∧
          limbsVal rs = limbsVal Bignum.nvMulA * limbsVal Bignum.nvMulB ∧
          (array64 0x1000#64 rs ⋆ array64 0x1040#64 Bignum.nvMulA ⋆
            array64 0x1060#64 Bignum.nvMulB) m') ⋆
      region (0x1000#64 - BitVec.ofNat 64 (mul4x4Compiled.bound "mul4x4"))
        (mul4x4Compiled.bound "mul4x4") ⋆ emp))
      ⟨Bignum.mul4x4State0, Labels.label! "mul4x4"⟩ := Bignum.mul4x4_arm64_nonvacuous
/-- Arbitrary-host Curve25519 modular addition (`addMod25519`) on AArch64. -/
theorem addMod25519_arm64_correct [hh : Host] (k₀ : Nat) (hc : addMod25519Compiled.code.IsInfixAt
    Host.prog k₀) (hu : Host.LabelsUnique) (out pa pb : BitVec 64) (as bs out0 : List (BitVec 64))
    (has : as.length = 4) (hbs : bs.length = 4) (hout : out0.length = 4)
    (ha_lt : limbsVal as < p25519) (hb_lt : limbsVal bs < p25519) (s : MachineData) (ra : Int64)
    (R : Mem 64 → Prop) (hout_reg : (s.regs.getXReg .X0).toBitVec = out)
    (hpa : (s.regs.getXReg .X1).toBitVec = pa) (hpb : (s.regs.getXReg .X2).toBitVec = pb)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0) (hmem : s.dmem =⋆
      (array64 out out0 ⋆ array64 pa as ⋆ array64 pb bs) ⋆ region (s.regs.SP.toBitVec -
      BitVec.ofNat 64 (addMod25519Compiled.bound "addMod25519"))
      (addMod25519Compiled.bound "addMod25519") ⋆ R) : Eventually (step1 Host.exe) (fun st =>
      st.pc = ra ∧ (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
        st.data.regs.getXReg r = s.regs.getXReg r) ∧ st.data.regs.SP = s.regs.SP ∧
      (st.data.dmem =⋆ (fun m' => ∃ rs : List (BitVec 64), rs.length = 4 ∧
        limbsVal rs = (limbsVal as + limbsVal bs) % p25519 ∧ limbsVal rs < p25519 ∧ (array64 out
        rs ⋆ array64 pa as ⋆ array64 pb bs) m') ⋆ region (s.regs.SP.toBitVec - BitVec.ofNat 64
        (addMod25519Compiled.bound "addMod25519")) (addMod25519Compiled.bound "addMod25519") ⋆ R))
      ⟨s, Labels.label! "addMod25519"⟩ := Bignum.addMod25519_arm64_correct k₀ hc hu out pa pb as bs
    out0 has hbs hout ha_lt hb_lt s ra R hout_reg hpa hpb hra hsp hmem
/-- Arbitrary-host Curve25519 modular subtraction (`subMod25519`) on AArch64. -/
theorem subMod25519_arm64_correct [hh : Host] (k₀ : Nat) (hc : subMod25519Compiled.code.IsInfixAt
    Host.prog k₀) (hu : Host.LabelsUnique) (out pa pb : BitVec 64) (as bs out0 : List (BitVec 64))
    (has : as.length = 4) (hbs : bs.length = 4) (hout : out0.length = 4)
    (ha_lt : limbsVal as < p25519) (hb_lt : limbsVal bs < p25519) (s : MachineData) (ra : Int64)
    (R : Mem 64 → Prop) (hout_reg : (s.regs.getXReg .X0).toBitVec = out)
    (hpa : (s.regs.getXReg .X1).toBitVec = pa) (hpb : (s.regs.getXReg .X2).toBitVec = pb)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0) (hmem : s.dmem =⋆
      (array64 out out0 ⋆ array64 pa as ⋆ array64 pb bs) ⋆ region (s.regs.SP.toBitVec -
      BitVec.ofNat 64 (subMod25519Compiled.bound "subMod25519"))
      (subMod25519Compiled.bound "subMod25519") ⋆ R) : Eventually (step1 Host.exe) (fun st =>
      st.pc = ra ∧ (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
        st.data.regs.getXReg r = s.regs.getXReg r) ∧ st.data.regs.SP = s.regs.SP ∧
      (st.data.dmem =⋆ (fun m' => ∃ rs : List (BitVec 64), rs.length = 4 ∧ limbsVal rs =
        (if limbsVal bs ≤ limbsVal as then limbsVal as - limbsVal bs else limbsVal as + p25519 -
        limbsVal bs) ∧ limbsVal rs < p25519 ∧ (array64 out rs ⋆ array64 pa as ⋆ array64 pb bs) m') ⋆
        region (s.regs.SP.toBitVec - BitVec.ofNat 64 (subMod25519Compiled.bound "subMod25519"))
        (subMod25519Compiled.bound "subMod25519") ⋆ R)) ⟨s, Labels.label! "subMod25519"⟩ :=
  Bignum.subMod25519_arm64_correct k₀ hc hu out pa pb as bs out0 has hbs hout ha_lt hb_lt s ra R
    hout_reg hpa hpb hra hsp hmem
/-- Concrete bignum wrapping execution (`(p25519 - 1) + 20 = 19`) in `addMod25519Host`. -/
theorem addMod25519_arm64_nonvacuous : letI : Host := addMod25519Host
    Eventually (step1 Host.exe) (fun st => st.pc = 0x1234 ∧ (st.data.dmem =⋆ (fun m' => ∃ rs :
      List (BitVec 64), rs.length = 4 ∧ limbsVal rs = 19 ∧ (array64 0x1000#64 rs ⋆
      array64 0x1020#64 nvAddA ⋆ array64 0x1040#64 nvAddB) m') ⋆ region (0x1000#64 - BitVec.ofNat
      64 (addMod25519Compiled.bound "addMod25519")) (addMod25519Compiled.bound "addMod25519") ⋆
      emp)) ⟨addMod25519State0, Labels.label! "addMod25519"⟩ := Bignum.addMod25519_arm64_nonvacuous
/-- Arbitrary-host Union-Find `find` correctness on AArch64. -/
theorem find_arm64_correct [hh : Host] (k₀ : Nat) (hc : UnionFind.compiled.code.IsInfixAt Host.prog
    k₀) (hu : Host.LabelsUnique) (p x : BitVec 64) (n : Nat) (rep : BitVec 64 → BitVec 64)
    (hx : x.toNat < n) (s : MachineData) (ra : Int64) (R : Mem 64 → Prop)
    (hp : (s.regs.getXReg .X0).toBitVec = p) (hxx : (s.regs.getXReg .X1).toBitVec = x)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0)
    (hmem : s.dmem =⋆ uf p n rep ⋆ region (s.regs.SP.toBitVec - BitVec.ofNat 64
      (UnionFind.compiled.bound "find")) (UnionFind.compiled.bound "find") ⋆ R) :
    Eventually (step1 Host.exe) (fun st => st.pc = ra ∧ (st.data.regs.getXReg .X0).toBitVec =
      rep x ∧ (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
      st.data.regs.getXReg r = s.regs.getXReg r) ∧ st.data.regs.SP = s.regs.SP ∧
      (st.data.dmem =⋆ uf p n rep ⋆ region (s.regs.SP.toBitVec - BitVec.ofNat 64
      (UnionFind.compiled.bound "find")) (UnionFind.compiled.bound "find") ⋆ R))
      ⟨s, Labels.label! "find"⟩ :=
  T.Arm64.UnionFind.find_arm64_correct k₀ hc hu p x n rep hx s ra R hp hxx hra hsp hmem
/-- Arbitrary-host Union-Find `union` (calling `find` twice) on AArch64. -/
theorem union_arm64_correct [hh : Host] (k₀ : Nat) (hc : UnionFind.compiled.code.IsInfixAt
    Host.prog k₀) (hu : Host.LabelsUnique) (p x y : BitVec 64) (n : Nat)
    (rep : BitVec 64 → BitVec 64) (hx : x.toNat < n) (hy : y.toNat < n) (s : MachineData)
    (ra : Int64) (R : Mem 64 → Prop) (hp : (s.regs.getXReg .X0).toBitVec = p)
    (hxx : (s.regs.getXReg .X1).toBitVec = x) (hyy : (s.regs.getXReg .X2).toBitVec = y)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0) (hmem : s.dmem =⋆
      uf p n rep ⋆ region (s.regs.SP.toBitVec - BitVec.ofNat 64 (UnionFind.compiled.bound "union"))
      (UnionFind.compiled.bound "union") ⋆ R) : Eventually (step1 Host.exe) (fun st => st.pc = ra ∧
      (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
      st.data.regs.getXReg r = s.regs.getXReg r) ∧ st.data.regs.SP = s.regs.SP ∧
      (st.data.dmem =⋆ uf p n (merge rep x y) ⋆ region (s.regs.SP.toBitVec - BitVec.ofNat 64
      (UnionFind.compiled.bound "union")) (UnionFind.compiled.bound "union") ⋆ R))
      ⟨s, Labels.label! "union"⟩ :=
  T.Arm64.UnionFind.union_arm64_correct k₀ hc hu p x y n rep hx hy s ra R hp hxx hyy hra hsp hmem
/-- Concrete Union-Find `union(0x1000, 1, 2)` witness on `ufHost`. -/
theorem union_arm64_nonvacuous : letI : Host := ufHost
    Eventually (step1 Host.exe) (fun st => st.pc = 0x1234 ∧ (st.data.dmem =⋆ uf 0x1000#64 4
      (merge id 1 2) ⋆ region (0x1000#64 - BitVec.ofNat 64 (UnionFind.compiled.bound "union"))
      (UnionFind.compiled.bound "union") ⋆ emp) ∧ merge id 1 2 1 = merge id 1 2 2 ∧
      merge id 1 2 0 ≠ merge id 1 2 1) ⟨unionState0, Labels.label! "union"⟩ :=
  T.Arm64.UnionFind.union_arm64_nonvacuous
/-- Arbitrary-host correctness of inlined Union-Find `unionInline` on AArch64. -/
theorem unionInline_arm64_correct [hh : Host] (k₀ : Nat) (hc : UnionFind.compiled.code.IsInfixAt
    Host.prog k₀) (hu : Host.LabelsUnique) (p x y : BitVec 64) (n : Nat)
    (rep : BitVec 64 → BitVec 64) (hx : x.toNat < n) (hy : y.toNat < n) (s : MachineData)
    (ra : Int64) (R : Mem 64 → Prop) (hp : (s.regs.getXReg .X0).toBitVec = p)
    (hxx : (s.regs.getXReg .X1).toBitVec = x) (hyy : (s.regs.getXReg .X2).toBitVec = y)
    (hra : s.regs.X30 = ra.toUInt64) (hsp : s.regs.SP.toNat % 16 = 0) (hmem : s.dmem =⋆
      uf p n rep ⋆ region (s.regs.SP.toBitVec - BitVec.ofNat 64
        (UnionFind.compiled.bound "unionInline")) (UnionFind.compiled.bound "unionInline") ⋆ R) :
    Eventually (step1 Host.exe) (fun st => st.pc = ra ∧
      (∀ r ∈ [XReg.X19, .X20, .X21, .X22, .X23, .X24, .X25, .X26, .X27, .X28, .X29],
        st.data.regs.getXReg r = s.regs.getXReg r) ∧ st.data.regs.SP = s.regs.SP ∧
      (st.data.dmem =⋆ uf p n (merge rep x y) ⋆ region (s.regs.SP.toBitVec - BitVec.ofNat 64
        (UnionFind.compiled.bound "unionInline")) (UnionFind.compiled.bound "unionInline") ⋆ R))
      ⟨s, Labels.label! "unionInline"⟩ :=
  T.Arm64.UnionFind.unionInline_arm64_correct k₀ hc hu p x y n rep hx hy s ra R hp hxx hyy hra
    hsp hmem
end

/-- info: 'LeanQbe.Claims.Arm64.Kernels.chacha20BlockSpec_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Kernels.chacha20BlockSpec_def
/-- info: 'LeanQbe.Claims.Arm64.Kernels.rfcChaCha20Core_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Kernels.rfcChaCha20Core_def
/-- info: 'LeanQbe.Claims.Arm64.Kernels.p25519_def' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Kernels.p25519_def
/-- info: 'LeanQbe.Claims.Arm64.Kernels.limbsVal_def' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Kernels.limbsVal_def
/-- info: 'LeanQbe.Claims.Arm64.Kernels.uf_def'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Kernels.uf_def
/-- info: 'LeanQbe.Claims.Arm64.Kernels.merge_def' does not depend on any axioms -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Kernels.merge_def
/-- info: 'LeanQbe.Claims.Arm64.Kernels.chacha20Block_arm64_correct'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Kernels.chacha20Block_arm64_correct
/-- info: 'LeanQbe.Claims.Arm64.Kernels.rfc8439_vector_arm64_nonvacuous'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Kernels.rfc8439_vector_arm64_nonvacuous
/-- info: 'LeanQbe.Claims.Arm64.Kernels.mul4x4_arm64_correct'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Kernels.mul4x4_arm64_correct
/-- info: 'LeanQbe.Claims.Arm64.Kernels.addMod25519_arm64_correct'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Kernels.addMod25519_arm64_correct
/-- info: 'LeanQbe.Claims.Arm64.Kernels.subMod25519_arm64_correct'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Kernels.subMod25519_arm64_correct
/-- info: 'LeanQbe.Claims.Arm64.Kernels.addMod25519_arm64_nonvacuous'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Kernels.addMod25519_arm64_nonvacuous
/-- info: 'LeanQbe.Claims.Arm64.Kernels.find_arm64_correct'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Kernels.find_arm64_correct
/-- info: 'LeanQbe.Claims.Arm64.Kernels.union_arm64_correct'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Kernels.union_arm64_correct
/-- info: 'LeanQbe.Claims.Arm64.Kernels.union_arm64_nonvacuous'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Kernels.union_arm64_nonvacuous
/-- info: 'LeanQbe.Claims.Arm64.Kernels.unionInline_arm64_correct'
depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms LeanQbe.Claims.Arm64.Kernels.unionInline_arm64_correct
end LeanQbe.Claims.Arm64.Kernels
