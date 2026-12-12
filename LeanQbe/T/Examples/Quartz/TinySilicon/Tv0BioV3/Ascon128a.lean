/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Transform
public import LeanQbe.T.Examples.Quartz.Wf
public import LeanQbe.T.Examples.Quartz.DbWf
public import LeanQbe.T.Examples.Quartz.Backend.ModularFlatten
public import LeanQbe.T.Examples.Quartz.TinySilicon.Emit.Verilog2001
public import LeanQbe.T.Native.Std3Guard
import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab
meta import LeanQbe.T.Native.Std3Guard

/-!
# `TV0Bio v3` Formally Verified Constant-Time `Ascon-128a` Accelerator (`Ascon128a`)
(`LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.Ascon128a`)

Pure Tier-0 (`<= std3`, `0` `sorry`, `0` warnings, `#assert_std3` on every public theorem)
NIST SP 800-232 **`Ascon-p` 320-bit permutation** (`p^12` and `p^8`, supporting `Ascon-128a` /
`Ascon-AEAD128` and `Ascon-Hash256` / `Ascon-XOF128`) with a modular synthesizable Quartz `QFns`
hardware accelerator executing **1 full round per clock cycle**:
- **State (`325` FFs, zero padding, 0 constant-folded FFs):** five 64-bit state words
  `x0..x4 : BitVec 64` (`320` FFs), `busy : BitVec 1` (`1` FF), and `remRounds : BitVec 4`
  (`4` FFs, counting down `12 → 0` for `p^12` or `8 → 0` for `p^8`).
- **MMIO-friendly 32-bit interface:** 10 word slots (`wordIdx = 0..9` selecting low/high 32-bit
  halves of `x0..x4`) with overwrite or absorb-XOR write mode (`xorMode`), `start(is12)` trigger,
  and level-held `busy`/`done` status flags.
- **Zero-LUT round-constant generator:** For remaining rounds `k ∈ [1, 12]` (round index
  `r = 12 - k`), `hi := remRounds + 3#4` and `lo := ~~~hi` produces exact NIST SP 800-232 round
  constants `0xf0, 0xe1, …, 0xb4, …, 0x4b`.
- **Machine-Checked Guarantees (`<= std3`, `#assert_std3`):**
  - `ascon_layout`: exact `325` FFs (`AsconState`), `41`b `AsconIn`, `34`b `AsconOut`, zero padding.
  - `qAscon128a_wf`, `qAscon128aMod_wf`, `ascon128aModPkg_calleesOk`: PHOAS well-formedness and
    modular `W2AG` v1 soundness.
  - `qAscon128a_round_refines_spec`: every single busy cycle matches `asconRoundSpec` bit-for-bit
    across all `2^320` states.
  - `qAscon128a_perm_refines_spec`: full multi-cycle `p^12` / `p^8` refinement to `asconPermSpec`.
  - `qAscon128a_ct_noninterference` (**T6 digital constant-time**): `busy`, `done`, and `remRounds`
    depend ONLY on `(rstN, start, is12, busy, remRounds)`, NEVER on secret key/state `x0..x4` or
    write data.
  - `ascon_sbox_matches_nist_lut`, `ascon_p12_zero_vector`, `ascon_p8_zero_vector`, and
    `ascon_hash256_init_vector`: concrete NIST SP 800-232 conformance vectors proved by kernel
    reduction (`decide`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.Ascon128a

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.TinySilicon.Emit.Verilog2001

public section

/-! ## 1. Hardware Struct Schemas (`quartz_struct!`, Zero Padding) -/

-- 320-bit internal state word bundle (`5 × 64`-bit words, zero padding).
quartz_struct! AsconWords where
  x0 : BitVec 64
  x1 : BitVec 64
  x2 : BitVec 64
  x3 : BitVec 64
  x4 : BitVec 64

-- MMIO-friendly 32-bit accelerator input bundle (`41` bits, zero padding).
-- `wordIdx`: `0..9` (`2*i` = low 32 bits of `x_i`, `2*i+1` = high 32 bits of `x_i`).
-- `xorMode`: `0` = overwrite 32-bit word, `1` = XOR `wdata` into 32-bit word (absorb/key-XOR).
-- `is12`: `1` = `Ascon-p^12` (12 rounds), `0` = `Ascon-p^8` (8 rounds).
quartz_struct! AsconIn where
  rstN    : BitVec 1
  we      : BitVec 1
  xorMode : BitVec 1
  wordIdx : BitVec 4
  wdata   : BitVec 32
  start   : BitVec 1
  is12    : BitVec 1

-- Sequential flip-flop state (`325` FFs, zero padding, 0 constant-folded FFs).
quartz_struct! AsconState where
  x0        : BitVec 64
  x1        : BitVec 64
  x2        : BitVec 64
  x3        : BitVec 64
  x4        : BitVec 64
  busy      : BitVec 1
  remRounds : BitVec 4

-- Output bundle (`34` bits, zero padding).
quartz_struct! AsconOut where
  rdata : BitVec 32
  busy  : BitVec 1
  done  : BitVec 1

end

@[expose] public section

/-! ## 2. Pure NIST SP 800-232 `Ascon-p` Functional Specification (`<= std3`) -/

/-- Extract the 320-bit `AsconWords` tuple from hardware `AsconState`. -/
def AsconState.words (st : AsconState) : AsconWords :=
  { x0 := st.x0, x1 := st.x1, x2 := st.x2, x3 := st.x3, x4 := st.x4 }

/-- NIST SP 800-232 round constant `c_r = ((0xf - r) << 4) | r` for round index `r ∈ [0, 11]`.
`p^12` executes `r = 0..11` (`0xf0..0x4b`); `p^8` executes `r = 4..11` (`0xb4..0x4b`). -/
def asconRoundConst (r : Nat) : BitVec 64 :=
  BitVec.ofNat 64 (((15 - (r % 16)) <<< 4) ||| (r % 16))

/-- NIST SP 800-232 5-bit bitsliced substitution layer `p_S` across all 64 bit columns. -/
def asconSboxSpec (s : AsconWords) : AsconWords :=
  let a0 := s.x0 ^^^ s.x4
  let a4 := s.x4 ^^^ s.x3
  let a2 := s.x2 ^^^ s.x1
  let t0 := (~~~a0) &&& s.x1
  let t1 := (~~~s.x1) &&& a2
  let t2 := (~~~a2) &&& s.x3
  let t3 := (~~~s.x3) &&& a4
  let t4 := (~~~a4) &&& a0
  let b0 := a0 ^^^ t1
  let b1 := s.x1 ^^^ t2
  let b2 := a2 ^^^ t3
  let b3 := s.x3 ^^^ t4
  let b4 := a4 ^^^ t0
  let s1 := b1 ^^^ b0
  let s0 := b0 ^^^ b4
  let s3 := b3 ^^^ b2
  let s2 := ~~~b2
  { x0 := s0, x1 := s1, x2 := s2, x3 := s3, x4 := b4 }

/-- NIST SP 800-232 linear diffusion layer `p_L` (`Σ_0..Σ_4`). -/
def asconLinearSpec (s : AsconWords) : AsconWords :=
  { x0 := (s.x0 ^^^ s.x0.rotateRight 19) ^^^ s.x0.rotateRight 28
  , x1 := (s.x1 ^^^ s.x1.rotateRight 61) ^^^ s.x1.rotateRight 39
  , x2 := (s.x2 ^^^ s.x2.rotateRight 1)  ^^^ s.x2.rotateRight 6
  , x3 := (s.x3 ^^^ s.x3.rotateRight 10) ^^^ s.x3.rotateRight 17
  , x4 := (s.x4 ^^^ s.x4.rotateRight 7)  ^^^ s.x4.rotateRight 41 }

/-- Single NIST SP 800-232 `Ascon-p` round `p_L ∘ p_S ∘ p_C(r)` at round index `r ∈ [0, 11]`. -/
def asconRoundSpec (s : AsconWords) (r : Nat) : AsconWords :=
  asconLinearSpec (asconSboxSpec { s with x2 := s.x2 ^^^ asconRoundConst r })

/-- Execute `rem` remaining rounds ending at round 11 (`r = 12 - rem, …, 11`). -/
def asconPermRem (s : AsconWords) : Nat → AsconWords
  | 0 => s
  | k + 1 => asconPermRem (asconRoundSpec s (12 - (k + 1))) k

/-- NIST SP 800-232 `Ascon-p^n` permutation (`n = 12` for `p^12`, `n = 8` for `p^8`). -/
def asconPermSpec (n : Nat) (s : AsconWords) : AsconWords :=
  asconPermRem s n

/-! ## 3. Modular Synthesizable Quartz `Ascon-128a` Accelerator (`qAscon128a`) -/

/-- Combinational 64-way bitsliced 5-bit Ascon S-box layer (`p_S`). -/
def qAsconSbox {var fn} : QFns var fn AsconWords.qtype AsconWords.qtype :=
  (quartz|
    fn ascon_sbox (s) :=
      let a0 := s.x0 ^^^ s.x4
      let a4 := s.x4 ^^^ s.x3
      let a2 := s.x2 ^^^ s.x1
      let t0 := (~~~a0) &&& s.x1
      let t1 := (~~~s.x1) &&& a2
      let t2 := (~~~a2) &&& s.x3
      let t3 := (~~~s.x3) &&& a4
      let t4 := (~~~a4) &&& a0
      let b0 := a0 ^^^ t1
      let b1 := s.x1 ^^^ t2
      let b2 := a2 ^^^ t3
      let b3 := s.x3 ^^^ t4
      let b4 := a4 ^^^ t0
      let s1 := b1 ^^^ b0
      let s0 := b0 ^^^ b4
      let s3 := b3 ^^^ b2
      let s2 := ~~~b2
      { x0 := s0, x1 := s1, x2 := s2, x3 := s3, x4 := b4 : AsconWords.qtype })

/-- Combinational Ascon linear diffusion layer (`p_L`: pure wire right-rotations + XOR). -/
def qAsconLinear {var fn} : QFns var fn AsconWords.qtype AsconWords.qtype :=
  (quartz|
    fn ascon_linear (s) :=
      let r0 := (s.x0 ^^^ (s.x0[18:0] ++ s.x0[63:19])) ^^^ (s.x0[27:0] ++ s.x0[63:28])
      let r1 := (s.x1 ^^^ (s.x1[60:0] ++ s.x1[63:61])) ^^^ (s.x1[38:0] ++ s.x1[63:39])
      let r2 := (s.x2 ^^^ (s.x2[0]    ++ s.x2[63:1]))  ^^^ (s.x2[5:0]  ++ s.x2[63:6])
      let r3 := (s.x3 ^^^ (s.x3[9:0]  ++ s.x3[63:10])) ^^^ (s.x3[16:0] ++ s.x3[63:17])
      let r4 := (s.x4 ^^^ (s.x4[6:0]  ++ s.x4[63:7]))  ^^^ (s.x4[40:0] ++ s.x4[63:41])
      { x0 := r0, x1 := r1, x2 := r2, x3 := r3, x4 := r4 : AsconWords.qtype })

/-- Combinational step body of `qAscon128a` calling `sboxFn` and `linFn` once each. -/
def qAscon128aBody {var fn}
    (arg : var (.pair AsconState.qtype AsconIn.qtype))
    (sboxFn : fn AsconWords.qtype AsconWords.qtype)
    (linFn  : fn AsconWords.qtype AsconWords.qtype) :
    QEExpr var fn (.pair AsconState.qtype AsconOut.qtype) :=
  (quartz|
    let st  := arg.1
    let inp := arg.2
    -- 1. Zero-LUT round constant generator: for remRounds = k ∈ [1,12], r = 12 - k,
    --    c_r = ((k + 3) << 4) | ~(k + 3).
    let rcHi := st.remRounds + 3#4
    let rcLo := ~~~rcHi
    let rc64 : QType.bits 64 := 0#56 ++ (rcHi ++ rcLo)
    -- 2. Constant addition (p_C) -> S-box (p_S) -> Linear diffusion (p_L)
    let cWords : AsconWords.qtype :=
      { x0 := st.x0, x1 := st.x1, x2 := st.x2 ^^^ rc64, x3 := st.x3, x4 := st.x4 }
    let sWords := sboxFn(cWords)
    let rWords := linFn(sWords)
    -- 3. MMIO 32-bit word readback mux (wordIdx 0..9 -> x0..x4 lo/hi)
    let rdataOut : QType.bits 32 :=
      if inp.wordIdx == 0#4 then st.x0[31:0]
      else if inp.wordIdx == 1#4 then st.x0[63:32]
      else if inp.wordIdx == 2#4 then st.x1[31:0]
      else if inp.wordIdx == 3#4 then st.x1[63:32]
      else if inp.wordIdx == 4#4 then st.x2[31:0]
      else if inp.wordIdx == 5#4 then st.x2[63:32]
      else if inp.wordIdx == 6#4 then st.x3[31:0]
      else if inp.wordIdx == 7#4 then st.x3[63:32]
      else if inp.wordIdx == 8#4 then st.x4[31:0]
      else if inp.wordIdx == 9#4 then st.x4[63:32]
      else 0#32
    -- 4. MMIO 32-bit word write / XOR-absorb update (active only when idle)
    let wrEn := (!st.busy) && inp.we
    let w0Lo := if inp.xorMode then (st.x0[31:0]  ^^^ inp.wdata) else inp.wdata
    let w0Hi := if inp.xorMode then (st.x0[63:32] ^^^ inp.wdata) else inp.wdata
    let w1Lo := if inp.xorMode then (st.x1[31:0]  ^^^ inp.wdata) else inp.wdata
    let w1Hi := if inp.xorMode then (st.x1[63:32] ^^^ inp.wdata) else inp.wdata
    let w2Lo := if inp.xorMode then (st.x2[31:0]  ^^^ inp.wdata) else inp.wdata
    let w2Hi := if inp.xorMode then (st.x2[63:32] ^^^ inp.wdata) else inp.wdata
    let w3Lo := if inp.xorMode then (st.x3[31:0]  ^^^ inp.wdata) else inp.wdata
    let w3Hi := if inp.xorMode then (st.x3[63:32] ^^^ inp.wdata) else inp.wdata
    let w4Lo := if inp.xorMode then (st.x4[31:0]  ^^^ inp.wdata) else inp.wdata
    let w4Hi := if inp.xorMode then (st.x4[63:32] ^^^ inp.wdata) else inp.wdata
    let m0 : QType.bits 64 :=
      (if wrEn && (inp.wordIdx == 1#4) then w0Hi else st.x0[63:32]) ++
      (if wrEn && (inp.wordIdx == 0#4) then w0Lo else st.x0[31:0])
    let m1 : QType.bits 64 :=
      (if wrEn && (inp.wordIdx == 3#4) then w1Hi else st.x1[63:32]) ++
      (if wrEn && (inp.wordIdx == 2#4) then w1Lo else st.x1[31:0])
    let m2 : QType.bits 64 :=
      (if wrEn && (inp.wordIdx == 5#4) then w2Hi else st.x2[63:32]) ++
      (if wrEn && (inp.wordIdx == 4#4) then w2Lo else st.x2[31:0])
    let m3 : QType.bits 64 :=
      (if wrEn && (inp.wordIdx == 7#4) then w3Hi else st.x3[63:32]) ++
      (if wrEn && (inp.wordIdx == 6#4) then w3Lo else st.x3[31:0])
    let m4 : QType.bits 64 :=
      (if wrEn && (inp.wordIdx == 9#4) then w4Hi else st.x4[63:32]) ++
      (if wrEn && (inp.wordIdx == 8#4) then w4Lo else st.x4[31:0])
    -- 5. Next-state registers (synchronous active-low reset)
    let x0N := if !inp.rstN then 0#64 else if st.busy then rWords.x0 else m0
    let x1N := if !inp.rstN then 0#64 else if st.busy then rWords.x1 else m1
    let x2N := if !inp.rstN then 0#64 else if st.busy then rWords.x2 else m2
    let x3N := if !inp.rstN then 0#64 else if st.busy then rWords.x3 else m3
    let x4N := if !inp.rstN then 0#64 else if st.busy then rWords.x4 else m4
    -- 6. Constant-time round counter & busy FSM (depends ONLY on rstN, start, is12, busy, rem)
    let stopNow := (st.remRounds == 1#4) || (st.remRounds == 0#4)
    let busyN :=
      if !inp.rstN then 0#1
      else if st.busy then (if stopNow then 0#1 else 1#1)
      else if inp.start then 1#1
      else 0#1
    let remRoundsN :=
      if !inp.rstN then 0#4
      else if st.busy then (if stopNow then 0#4 else st.remRounds - 1#4)
      else if inp.start then (if inp.is12 then 12#4 else 8#4)
      else 0#4
    let nxt : AsconState.qtype :=
      { x0 := x0N, x1 := x1N, x2 := x2N, x3 := x3N, x4 := x4N
      , busy := busyN, remRounds := remRoundsN }
    let out : AsconOut.qtype :=
      { rdata := rdataOut
      , busy  := inp.rstN && st.busy
      , done  := inp.rstN && (!st.busy) && (st.remRounds == 0#4) }
    (nxt, out))

/-- Closed modular `QFns` for the 1-round/cycle constant-time `Ascon-128a` accelerator (`325` FFs,
zero padding, 0 constant-folded FFs). -/
def qAscon128a {var fn} :
    QFns var fn (.pair AsconState.qtype AsconIn.qtype) (.pair AsconState.qtype AsconOut.qtype) :=
  bindQFns qAsconSbox fun sboxFn =>
  bindQFns qAsconLinear fun linFn =>
  .retFn "tv0bio_ascon128a" "arg" fun arg =>
    qAscon128aBody arg sboxFn linFn

/-- Standalone sequential `QSeqModule` wrapper for `qAscon128a`. -/
def qAscon128aMod : QSeqModule AsconIn.qtype AsconState.qtype AsconOut.qtype where
  name := "tv0bio_ascon128a"
  initState := .undef AsconState.qtype
  step := fun {_var _fn} => qAscon128a

/-- Modular `W2AG` v1 callee bindings (`0`=sbox, `1`=linear, `2`=top step). -/
def ascon128aCallees : List (Option Nat) :=
  bindCallee (fun var fn => qAsconSbox (var := var) (fn := fn)) 0 ++
  bindCallee (fun var fn => qAsconLinear (var := var) (fn := fn)) 1

def ascon128aFnSbox   : ModWordFn :=
  flattenModQFns [] (fun var fn => qAsconSbox (var := var) (fn := fn))
def ascon128aFnLinear : ModWordFn :=
  flattenModQFns [] (fun var fn => qAsconLinear (var := var) (fn := fn))
def ascon128aFnTop    : ModWordFn :=
  flattenModQSeq ascon128aCallees qAscon128aMod

/-- Flattened 3-function `W2AG` v1 `ModWordPkg` for standalone Verilog-2001 emission and CEC. -/
def ascon128aModPkg : ModWordPkg where
  fns := #[ascon128aFnSbox, ascon128aFnLinear, ascon128aFnTop]

def ascon128aInSlices : List PortSlice := structPortSlices AsconIn.qtype "in_bus"
def ascon128aOutSlices : List PortSlice := structPortSlices AsconOut.qtype "out_bus"

/-- Synthesizable, Verilator-lint-clean Verilog-2001 source for `tv0bio_ascon128a`. -/
def ascon128aVerilog2001 : String :=
  emitModWordPkgSeqVerilog "tv0bio_ascon128a" ascon128aModPkg
    AsconIn.qtype.size AsconState.qtype.size AsconOut.qtype.size
    ascon128aInSlices ascon128aOutSlices

/-- Direct single-cycle functional step of `qAscon128a` on typed structs. -/
def asconHwStep (st : AsconState) (inp : AsconIn) : AsconState × AsconOut :=
  let res := (qAscon128a (var := QType.interp) (fn := QType.interpFn)).interp (st.toQ, inp.toQ)
  (AsconState.ofQ res.1, AsconOut.ofQ res.2)

/-- Multi-cycle execution of `qAscon128a` driven by an input schedule. -/
def asconHwRun (st : AsconState) (inp : Nat → AsconIn) : Nat → AsconState
  | 0 => st
  | n + 1 => (asconHwStep (asconHwRun st inp n) (inp n)).1

/-! ## 4. Layout, Well-Formedness, & Modular `W2AG` v1 Soundness (`<= std3`) -/

/-- Exact bit-width & zero-padding audit: `325` FFs (`320` state + `1` busy + `4` remRounds),
`41`-bit input, `34`-bit output, zero padding. -/
theorem ascon_layout :
    AsconState.qtype.size = 325 ∧
    AsconState.qtype.hasNoPadding = true ∧
    AsconIn.qtype.size = 41 ∧
    AsconIn.qtype.hasNoPadding = true ∧
    AsconOut.qtype.size = 34 ∧
    AsconOut.qtype.hasNoPadding = true :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem qAsconSbox_wf : QFns.Wf (fun var fn => qAsconSbox (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

theorem qAsconLinear_wf : QFns.Wf (fun var fn => qAsconLinear (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

/-- PHOAS parametric well-formedness of `qAscon128a`. -/
theorem qAscon128a_wf : QFns.Wf (fun var fn => qAscon128a (var := var) (fn := fn)) :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

/-- Sequential module well-formedness of `qAscon128aMod`. -/
theorem qAscon128aMod_wf : qAscon128aMod.Wf :=
  QSeqModule.wf_of_roundtrip qAscon128aMod rfl (fun _ _ => rfl)

/-- Modular `W2AG` v1 callee soundness for `ascon128aModPkg`. -/
theorem ascon128aModPkg_calleesOk :
    CalleesOk ascon128aModPkg 2 ascon128aCallees
      (qAscon128aMod.step QType.interp QType.interpFn) := by
  have h0 : ∀ v, ascon128aModPkg.evalFnW 0 AsconWords.qtype.size AsconWords.qtype.size
      (AsconWords.qtype.pack v) = AsconWords.qtype.pack (qAsconSbox.interp v) :=
    flattenModQFns_sound ascon128aModPkg 0 [] (fun var fn => qAsconSbox (var := var) (fn := fn))
      rfl qAsconSbox_wf (by simp [CalleesOk, qAsconSbox])
  have h1 : ∀ v, ascon128aModPkg.evalFnW 1 AsconWords.qtype.size AsconWords.qtype.size
      (AsconWords.qtype.pack v) = AsconWords.qtype.pack (qAsconLinear.interp v) :=
    flattenModQFns_sound ascon128aModPkg 1 [] (fun var fn => qAsconLinear (var := var) (fn := fn))
      rfl qAsconLinear_wf (by simp [CalleesOk, qAsconLinear])
  dsimp only [qAscon128aMod, qAscon128a, ascon128aCallees]
  refine calleesOk_bindQFns qAsconSbox_wf _ _ (by decide) ⟨ascon128aFnSbox, rfl, rfl, rfl⟩ h0 ?_
  refine calleesOk_bindQFns qAsconLinear_wf _ _ (by decide) ⟨ascon128aFnLinear, rfl, rfl, rfl⟩ h1 ?_
  simp [CalleesOk]

/-! ## 5. Submodule Refinement Lemmas (`<= std3`) -/

private theorem bv_cast_eq {n : Nat} {h : n = n} (x : BitVec n) : x.cast h = x := rfl

private theorem bv64_rotr_split (x : BitVec 64) (r : Nat) (hr64 : r < 64) :
    (BitVec.extractLsb' 0 r x ++ BitVec.extractLsb' r (64 - r) x).cast (by omega) =
    x.rotateRight r := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have hrMod : r % 64 = r := Nat.mod_eq_of_lt hr64
  simp only [BitVec.getLsbD_cast, BitVec.getLsbD_append, BitVec.getLsbD_extractLsb',
    BitVec.getLsbD_rotateRight, hrMod]
  by_cases hlt : i < 64 - r
  · simp [hlt]
  · simp [hlt, show i - (64 - r) < r by omega, hi]

private theorem bv64_rotr_19 (x : BitVec 64) :
    (x.extractLsb' 0 19 ++ x.extractLsb' 19 45 : BitVec 64) = x.rotateRight 19 :=
  bv64_rotr_split x 19 (by omega)

private theorem bv64_rotr_28 (x : BitVec 64) :
    (x.extractLsb' 0 28 ++ x.extractLsb' 28 36 : BitVec 64) = x.rotateRight 28 :=
  bv64_rotr_split x 28 (by omega)

private theorem bv64_rotr_61 (x : BitVec 64) :
    (x.extractLsb' 0 61 ++ x.extractLsb' 61 3 : BitVec 64) = x.rotateRight 61 :=
  bv64_rotr_split x 61 (by omega)

private theorem bv64_rotr_39 (x : BitVec 64) :
    (x.extractLsb' 0 39 ++ x.extractLsb' 39 25 : BitVec 64) = x.rotateRight 39 :=
  bv64_rotr_split x 39 (by omega)

private theorem bv64_rotr_1 (x : BitVec 64) :
    (x.extractLsb' 0 1 ++ x.extractLsb' 1 63 : BitVec 64) = x.rotateRight 1 :=
  bv64_rotr_split x 1 (by omega)

private theorem bv64_rotr_6 (x : BitVec 64) :
    (x.extractLsb' 0 6 ++ x.extractLsb' 6 58 : BitVec 64) = x.rotateRight 6 :=
  bv64_rotr_split x 6 (by omega)

private theorem bv64_rotr_10 (x : BitVec 64) :
    (x.extractLsb' 0 10 ++ x.extractLsb' 10 54 : BitVec 64) = x.rotateRight 10 :=
  bv64_rotr_split x 10 (by omega)

private theorem bv64_rotr_17 (x : BitVec 64) :
    (x.extractLsb' 0 17 ++ x.extractLsb' 17 47 : BitVec 64) = x.rotateRight 17 :=
  bv64_rotr_split x 17 (by omega)

private theorem bv64_rotr_7 (x : BitVec 64) :
    (x.extractLsb' 0 7 ++ x.extractLsb' 7 57 : BitVec 64) = x.rotateRight 7 :=
  bv64_rotr_split x 7 (by omega)

private theorem bv64_rotr_41 (x : BitVec 64) :
    (x.extractLsb' 0 41 ++ x.extractLsb' 41 23 : BitVec 64) = x.rotateRight 41 :=
  bv64_rotr_split x 41 (by omega)

private theorem qAsconSbox_refines (w : AsconWords) :
    AsconWords.ofQ (qAsconSbox.interp w.toQ) = asconSboxSpec w := by
  rcases w with ⟨x0, x1, x2, x3, x4⟩
  dsimp only [qAsconSbox, QFns.interp, AsconWords.toQ, AsconWords.ofQ, AsconWords.qtype,
    QType.default, QType.defaultStruct, QEExpr.interp, QExpr.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QUnop.interp, QBinop.interp, asconSboxSpec]

private theorem qAsconLinear_refines (w : AsconWords) :
    AsconWords.ofQ (qAsconLinear.interp w.toQ) = asconLinearSpec w := by
  rcases w with ⟨x0, x1, x2, x3, x4⟩
  dsimp only [qAsconLinear, QFns.interp, AsconWords.toQ, AsconWords.ofQ, AsconWords.qtype,
    QType.default, QType.defaultStruct, QEExpr.interp, QExpr.interp,
    QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
    QUnop.interp, QBinop.interp, asconLinearSpec]
  simp only [bv_cast_eq, bv64_rotr_19, bv64_rotr_28, bv64_rotr_61, bv64_rotr_39,
    bv64_rotr_1, bv64_rotr_6, bv64_rotr_10, bv64_rotr_17, bv64_rotr_7, bv64_rotr_41]

private theorem rc_gen_exact (rem : BitVec 4) (hLo : 1 ≤ rem.toNat) (hHi : rem.toNat ≤ 12) :
    ((0#56 ++ ((rem + 3#4) ++ (~~~(rem + 3#4)))) : BitVec 64) =
    asconRoundConst (12 - rem.toNat) := by
  revert rem hLo hHi
  decide

private theorem rem_fsm_busy_step (rem : BitVec 4) (hLo : 1 ≤ rem.toNat) (hHi : rem.toNat ≤ 12) :
    (if ((BitVec.ofBool (rem == 1#4) ||| BitVec.ofBool (rem == 0#4)) != 0#1) = true
     then 0#1 else 1#1) = (if rem == 1#4 then 0#1 else 1#1) ∧
    (if ((BitVec.ofBool (rem == 1#4) ||| BitVec.ofBool (rem == 0#4)) != 0#1) = true
     then 0#4 else rem - 1#4) = rem - 1#4 := by
  revert rem hLo hHi
  decide

/-- Modular step unfolding keeping `qAsconSbox` and `qAsconLinear` completely opaque. -/
private theorem asconHwStep_body (st : AsconState) (inp : AsconIn) :
    asconHwStep st inp =
      let res := (qAscon128aBody (var := QType.interp) (fn := QType.interpFn)
        (st.toQ, inp.toQ) qAsconSbox.interp qAsconLinear.interp).interp
      (AsconState.ofQ res.1, AsconOut.ofQ res.2) := by
  dsimp only [asconHwStep, qAscon128a]
  rw [bindQFns_interp, bindQFns_interp]
  rfl

/-! ## 6. Single-Cycle & Multi-Cycle Refinement Theorems (`<= std3`) -/

/-- **Bit-exact single-cycle refinement (`qAscon128a_round_refines_spec`):**
Whenever `rstN = 1#1`, `st.busy = 1#1`, and `1 ≤ st.remRounds.toNat ≤ 12`, one clock cycle of
`qAscon128a` computes the exact NIST SP 800-232 round `asconRoundSpec st.words (12 - remRounds)`
across all `2^320` states, decrements `remRounds` by `1`, and clears `busy` iff `remRounds = 1`. -/
theorem qAscon128a_round_refines_spec (st : AsconState) (inp : AsconIn)
    (hRst : inp.rstN = 1#1) (hBusy : st.busy = 1#1)
    (hLo : 1 ≤ st.remRounds.toNat) (hHi : st.remRounds.toNat ≤ 12) :
    let step := asconHwStep st inp
    step.1.words = asconRoundSpec st.words (12 - st.remRounds.toNat) ∧
    step.1.remRounds = st.remRounds - 1#4 ∧
    step.1.busy = (if st.remRounds == 1#4 then 0#1 else 1#1) ∧
    step.2.busy = 1#1 ∧
    step.2.done = 0#1 := by
  rcases st with ⟨x0, x1, x2, x3, x4, bsy, rem⟩
  rcases inp with ⟨rn, we, xm, wi, wd, stt, i12⟩
  dsimp only at hRst hBusy hLo hHi ⊢
  subst hRst; subst hBusy
  rw [asconHwStep_body]
  have hAbs : ∀ (sF lF : AsconWords.qtype.interp → AsconWords.qtype.interp),
      let res := (qAscon128aBody (var := QType.interp) (fn := QType.interpFn)
        ((AsconState.mk x0 x1 x2 x3 x4 1#1 rem).toQ,
         (AsconIn.mk 1#1 we xm wi wd stt i12).toQ) sF lF).interp
      (AsconState.ofQ res.1).words =
        AsconWords.ofQ (lF (sF (AsconWords.mk x0 x1
          (x2 ^^^ (0#56 ++ ((rem + 3#4) ++ (~~~(rem + 3#4))))) x3 x4).toQ)) ∧
      (AsconState.ofQ res.1).remRounds = rem - 1#4 ∧
      (AsconState.ofQ res.1).busy = (if rem == 1#4 then 0#1 else 1#1) ∧
      (AsconOut.ofQ res.2).busy = 1#1 ∧
      (AsconOut.ofQ res.2).done = 0#1 := by
    intro sF lF
    have hFsm := rem_fsm_busy_step rem hLo hHi
    have hDone : (1#1 &&& (BitVec.ofBool ((1#1 : BitVec 1) == 0#1) &&&
        BitVec.ofBool (rem == 0#4))) = 0#1 := by
      revert rem; decide
    dsimp only [qAscon128aBody, AsconState.toQ, AsconState.ofQ, AsconState.words,
      AsconIn.toQ, AsconOut.ofQ, AsconWords.toQ, AsconWords.ofQ,
      AsconState.qtype, AsconOut.qtype, AsconIn.qtype, AsconWords.qtype,
      QType.default, QType.defaultStruct, QEExpr.interp, QExpr.interp,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QUnop.interp, QBinop.interp]
    simp only [show (BitVec.ofBool ((1#1 : BitVec 1) == 0#1) != 0#1) = false by decide,
      show ((1#1 : BitVec 1) != 0#1) = true by decide,
      Bool.false_eq_true, ↓reduceIte, bv_cast_eq]
    exact ⟨rfl, hFsm.2, hFsm.1, rfl, hDone⟩
  rcases hAbs qAsconSbox.interp qAsconLinear.interp with ⟨hW, hR, hB, hOB, hOD⟩
  refine ⟨?_, hR, hB, hOB, hOD⟩
  dsimp only
  rw [hW]
  have hS : qAsconSbox.interp (AsconWords.mk x0 x1
      (x2 ^^^ (0#56 ++ ((rem + 3#4) ++ (~~~(rem + 3#4))))) x3 x4).toQ =
      (asconSboxSpec (AsconWords.mk x0 x1
        (x2 ^^^ (0#56 ++ ((rem + 3#4) ++ (~~~(rem + 3#4))))) x3 x4)).toQ := by
    rw [← qAsconSbox_refines, AsconWords.toQ_ofQ]
  rw [hS, qAsconLinear_refines, rc_gen_exact rem hLo hHi]
  rfl

/-- **Multi-cycle permutation refinement (`qAscon128a_perm_refines_spec`):**
Starting from any `320`-bit state with `busy = 1#1` and `remRounds = k` (`1 ≤ k ≤ 12`, covering
both `p^12` and `p^8`), running `k` cycles with `rstN = 1#1` yields the exact NIST SP 800-232
`asconPermSpec k` output state and transitions cleanly to idle (`busy = 0#1`, `remRounds = 0#4`). -/
theorem qAscon128a_perm_refines_spec (k : Nat) (hkLo : 1 ≤ k) (hkHi : k ≤ 12)
    (st : AsconState) (inp : Nat → AsconIn)
    (hRst : ∀ t, t < k → (inp t).rstN = 1#1)
    (hBusy : st.busy = 1#1)
    (hRem : st.remRounds = BitVec.ofNat 4 k) :
    let fin := asconHwRun st inp k
    fin.words = asconPermSpec k st.words ∧
    fin.busy = 0#1 ∧
    fin.remRounds = 0#4 := by
  induction k generalizing st inp with
  | zero => omega
  | succ m ih =>
    have hStepEq : asconHwRun st inp (m + 1) =
        asconHwRun (asconHwStep st (inp 0)).1 (fun t => inp (t + 1)) m := by
      have hShift : ∀ n s f, asconHwRun s f (n + 1) =
          asconHwRun (asconHwStep s (f 0)).1 (fun t => f (t + 1)) n := by
        intro n
        induction n with
        | zero => intro s f; rfl
        | succ j ihj =>
          intro s f
          change (asconHwStep (asconHwRun s f (j + 1)) (f (j + 1))).1 = _
          rw [ihj s f]
          rfl
      exact hShift m st inp
    dsimp only
    rw [hStepEq]
    have hRemNat : st.remRounds.toNat = m + 1 := by
      rw [hRem, BitVec.toNat_ofNat]
      exact Nat.mod_eq_of_lt (by omega)
    have hRound := qAscon128a_round_refines_spec st (inp 0) (hRst 0 (by omega)) hBusy
      (by omega) (by omega)
    rcases hRound with ⟨hW, hRemN, hBusyN, _, _⟩
    cases m with
    | zero =>
      dsimp only [asconHwRun, asconPermSpec, asconPermRem]
      have hRem1 : st.remRounds = 1#4 := hRem
      rw [hRem1] at hBusyN hRemN
      have hW' : (asconHwStep st (inp 0)).1.words = asconRoundSpec st.words (12 - 1) := by
        simpa [hRemNat] using hW
      exact ⟨hW', by simpa using hBusyN, by simpa using hRemN⟩
    | succ m' =>
      have hNe1 : (st.remRounds == 1#4) = false := by
        rw [hRem]
        have hlt : m' + 2 < 16 := by omega
        apply beq_false_of_ne
        intro hEq
        have := congrArg BitVec.toNat hEq
        simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt] at this
        omega
      have hBusy1 : (asconHwStep st (inp 0)).1.busy = 1#1 := by
        simpa [hNe1] using hBusyN
      have hRemNext : (asconHwStep st (inp 0)).1.remRounds = BitVec.ofNat 4 (m' + 1) := by
        rw [hRemN, hRem]
        apply BitVec.eq_of_toNat_eq
        simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
        omega
      have hIH := ih (by omega) (by omega) (asconHwStep st (inp 0)).1 (fun t => inp (t + 1))
        (fun t ht => hRst (t + 1) (by omega)) hBusy1 hRemNext
      dsimp only [asconPermSpec, asconPermRem] at hIH ⊢
      have hW' : (asconHwStep st (inp 0)).1.words = asconRoundSpec st.words (12 - (m' + 2)) := by
        simpa [hRemNat] using hW
      rw [← hW']
      exact hIH

/-! ## 7. T6 Digital Constant-Time Noninterference & Reset (`<= std3`) -/

/-- **Theorem T6 (`qAscon128a_ct_noninterference`):**
Control outputs (`out.busy`, `out.done`) and next control registers (`nxt.busy`, `nxt.remRounds`)
depend STRICTLY on public control inputs `(rstN, start, is12)` and public control state
`(busy, remRounds)`, and NEVER on secret key/state words `x0..x4` or write operands
`(we, xorMode, wordIdx, wdata)`. -/
theorem qAscon128a_ct_noninterference (s1 s2 : AsconState) (i1 i2 : AsconIn)
    (hBusy : s1.busy = s2.busy) (hRem : s1.remRounds = s2.remRounds)
    (hRst : i1.rstN = i2.rstN) (hStart : i1.start = i2.start) (hIs12 : i1.is12 = i2.is12) :
    let step1 := asconHwStep s1 i1
    let step2 := asconHwStep s2 i2
    step1.2.busy = step2.2.busy ∧ step1.2.done = step2.2.done ∧
    step1.1.busy = step2.1.busy ∧ step1.1.remRounds = step2.1.remRounds := by
  rcases s1 with ⟨x01, x11, x21, x31, x41, b1, r1⟩
  rcases s2 with ⟨x02, x12, x22, x32, x42, b2, r2⟩
  rcases i1 with ⟨rn1, we1, xm1, wi1, wd1, st1, m1⟩
  rcases i2 with ⟨rn2, we2, xm2, wi2, wd2, st2, m2⟩
  dsimp only at hBusy hRem hRst hStart hIs12 ⊢
  subst hBusy; subst hRem; subst hRst; subst hStart; subst hIs12
  rw [asconHwStep_body, asconHwStep_body]
  have hAbs : ∀ (sF lF : AsconWords.qtype.interp → AsconWords.qtype.interp),
      let res1 := (qAscon128aBody (var := QType.interp) (fn := QType.interpFn)
        ((AsconState.mk x01 x11 x21 x31 x41 b1 r1).toQ,
         (AsconIn.mk rn1 we1 xm1 wi1 wd1 st1 m1).toQ) sF lF).interp
      let res2 := (qAscon128aBody (var := QType.interp) (fn := QType.interpFn)
        ((AsconState.mk x02 x12 x22 x32 x42 b1 r1).toQ,
         (AsconIn.mk rn1 we2 xm2 wi2 wd2 st1 m1).toQ) sF lF).interp
      (AsconOut.ofQ res1.2).busy = (AsconOut.ofQ res2.2).busy ∧
      (AsconOut.ofQ res1.2).done = (AsconOut.ofQ res2.2).done ∧
      (AsconState.ofQ res1.1).busy = (AsconState.ofQ res2.1).busy ∧
      (AsconState.ofQ res1.1).remRounds = (AsconState.ofQ res2.1).remRounds := by
    intro sF lF
    dsimp only [qAscon128aBody, AsconState.toQ, AsconState.ofQ, AsconIn.toQ, AsconOut.ofQ,
      AsconState.qtype, AsconOut.qtype, AsconIn.qtype, AsconWords.qtype,
      QType.default, QType.defaultStruct, QEExpr.interp, QExpr.interp,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QUnop.interp, QBinop.interp]
    exact ⟨rfl, rfl, rfl, rfl⟩
  exact hAbs qAsconSbox.interp qAsconLinear.interp

/-- Active-low reset unconditionally zeroes all 325 FFs and deasserts `busy`/`done`. -/
theorem qAscon128a_reset_clears (st : AsconState) (inp : AsconIn) (hRst : inp.rstN = 0#1) :
    let step := asconHwStep st inp
    step.1.x0 = 0#64 ∧ step.1.x1 = 0#64 ∧ step.1.x2 = 0#64 ∧ step.1.x3 = 0#64 ∧
    step.1.x4 = 0#64 ∧ step.1.busy = 0#1 ∧ step.1.remRounds = 0#4 ∧
    step.2.busy = 0#1 ∧ step.2.done = 0#1 := by
  rcases st with ⟨x0, x1, x2, x3, x4, bsy, rem⟩
  rcases inp with ⟨rn, we, xm, wi, wd, stt, i12⟩
  dsimp only at hRst ⊢
  subst hRst
  rw [asconHwStep_body]
  have hAbs : ∀ (sF lF : AsconWords.qtype.interp → AsconWords.qtype.interp),
      let res := (qAscon128aBody (var := QType.interp) (fn := QType.interpFn)
        ((AsconState.mk x0 x1 x2 x3 x4 bsy rem).toQ,
         (AsconIn.mk 0#1 we xm wi wd stt i12).toQ) sF lF).interp
      (AsconState.ofQ res.1).x0 = 0#64 ∧ (AsconState.ofQ res.1).x1 = 0#64 ∧
      (AsconState.ofQ res.1).x2 = 0#64 ∧ (AsconState.ofQ res.1).x3 = 0#64 ∧
      (AsconState.ofQ res.1).x4 = 0#64 ∧ (AsconState.ofQ res.1).busy = 0#1 ∧
      (AsconState.ofQ res.1).remRounds = 0#4 ∧ (AsconOut.ofQ res.2).busy = 0#1 ∧
      (AsconOut.ofQ res.2).done = 0#1 := by
    intro sF lF
    have h0a : ∀ x : BitVec 1, (0#1 &&& x) = 0#1 := by decide
    dsimp only [qAscon128aBody, AsconState.toQ, AsconState.ofQ, AsconIn.toQ, AsconOut.ofQ,
      AsconState.qtype, AsconOut.qtype, AsconIn.qtype, AsconWords.qtype,
      QType.default, QType.defaultStruct, QEExpr.interp, QExpr.interp,
      QPath.get, QPath.upd, QType.structGetAt, QType.structUpdAt,
      QUnop.interp, QBinop.interp]
    simp only [show (BitVec.ofBool ((0#1 : BitVec 1) == 0#1) != 0#1) = true by decide,
      ↓reduceIte, h0a, and_self]
  exact hAbs qAsconSbox.interp qAsconLinear.interp

/-! ## 8. Concrete NIST SP 800-232 Test Vectors (Kernel-Checked `decide`) -/

/-- NIST SP 800-232 Table 1 5-bit S-box reference lookup table (32 entries). -/
def nistAsconSboxLut : Array (BitVec 5) :=
  #[ 0x04#5, 0x0b#5, 0x1f#5, 0x14#5, 0x1a#5, 0x15#5, 0x09#5, 0x02#5
   , 0x1b#5, 0x05#5, 0x08#5, 0x12#5, 0x1d#5, 0x03#5, 0x06#5, 0x1c#5
   , 0x1e#5, 0x13#5, 0x07#5, 0x0e#5, 0x00#5, 0x0d#5, 0x11#5, 0x18#5
   , 0x10#5, 0x0c#5, 0x01#5, 0x19#5, 0x16#5, 0x0a#5, 0x0f#5, 0x17#5 ]

/-- All 32 input columns of `asconSboxSpec` match NIST SP 800-232 Table 1 bit-for-bit. -/
theorem ascon_sbox_matches_nist_lut :
    ∀ v : Fin 32,
      let b0 : BitVec 64 := if (v.val >>> 4) &&& 1 == 1 then 1#64 else 0#64
      let b1 : BitVec 64 := if (v.val >>> 3) &&& 1 == 1 then 1#64 else 0#64
      let b2 : BitVec 64 := if (v.val >>> 2) &&& 1 == 1 then 1#64 else 0#64
      let b3 : BitVec 64 := if (v.val >>> 1) &&& 1 == 1 then 1#64 else 0#64
      let b4 : BitVec 64 := if v.val &&& 1 == 1 then 1#64 else 0#64
      let y := asconSboxSpec ⟨b0, b1, b2, b3, b4⟩
      let out : BitVec 5 :=
        (((y.x0.extractLsb' 0 1 ++ y.x1.extractLsb' 0 1) ++ y.x2.extractLsb' 0 1) ++
          y.x3.extractLsb' 0 1) ++ y.x4.extractLsb' 0 1
      out = nistAsconSboxLut[v.val]! := by
  decide

/-- Concrete NIST SP 800-232 `Ascon-p^12(0)` reference vector verified by kernel reduction. -/
theorem ascon_p12_zero_vector :
    asconPermSpec 12 ⟨0#64, 0#64, 0#64, 0#64, 0#64⟩ =
      { x0 := 0x78ea7ae5cfebb108#64
      , x1 := 0x9b9bfb8513b560f7#64
      , x2 := 0x6937f83e03d11a50#64
      , x3 := 0x3fe53f36f2c1178c#64
      , x4 := 0x045d648e4def12c9#64 } := rfl

/-- Concrete NIST SP 800-232 `Ascon-p^8(0)` reference vector verified by kernel reduction. -/
theorem ascon_p8_zero_vector :
    asconPermSpec 8 ⟨0#64, 0#64, 0#64, 0#64, 0#64⟩ =
      { x0 := 0x1418f8af721aa830#64
      , x1 := 0xa5425f1f8cb31388#64
      , x2 := 0xa01ef761bf8e1652#64
      , x3 := 0xf01fdabf8c8a82b4#64
      , x4 := 0x0168260badf76a06#64 } := rfl

/-- Concrete NIST SP 800-232 `Ascon-Hash256` precomputed initial state vector
(`p^12(0x0000080100cc0002, 0, 0, 0, 0)`) verified by kernel reduction. -/
theorem ascon_hash256_init_vector :
    asconPermSpec 12 ⟨0x0000080100cc0002#64, 0#64, 0#64, 0#64, 0#64⟩ =
      { x0 := 0x9b1e5494e934d681#64
      , x1 := 0x4bc3a01e333751d2#64
      , x2 := 0xae65396c6b34b81a#64
      , x3 := 0x3c7fd4a4d56a4db3#64
      , x4 := 0x1a5c464906c5976d#64 } := rfl

#assert_std3 ascon_layout
#assert_std3 qAsconSbox_wf
#assert_std3 qAsconLinear_wf
#assert_std3 qAscon128a_wf
#assert_std3 qAscon128aMod_wf
#assert_std3 ascon128aModPkg_calleesOk
#assert_std3 qAscon128a_round_refines_spec
#assert_std3 qAscon128a_perm_refines_spec
#assert_std3 qAscon128a_ct_noninterference
#assert_std3 qAscon128a_reset_clears
#assert_std3 ascon_sbox_matches_nist_lut
#assert_std3 ascon_p12_zero_vector
#assert_std3 ascon_p8_zero_vector
#assert_std3 ascon_hash256_init_vector

end

end LeanQbe.T.Examples.Quartz.TinySilicon.Tv0BioV3.Ascon128a
