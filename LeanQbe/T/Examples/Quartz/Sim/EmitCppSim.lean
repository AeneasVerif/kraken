/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Sim.SimIR
public import LeanQbe.T.Native.Std3Guard
meta import LeanQbe.T.Native.Std3Guard

/-!
# QuartzSim Fast C++23 `_BitInt(N)` & `Bits4X` Emitter (`Quartz.Sim.EmitCppSim`)

Pure Tier-0 (`<= std3`, `0` `sorry`, `0` warnings) code generator lowering any `SimModule`
into high-performance, zero-UB C++23 implementing `qz_sim_abi.h`:
- `ValuePolicy.bitInt23`: native `unsigned _BitInt(W)` (`1 <= W <= 128`) + `QBits<W>` (`W > 128`).
- `ValuePolicy.bits4X`: dual-rail `Bits4<W>{v, x}` with IEEE 1364 bit-merging `ite(X, a, b)`,
  including 4-state X-propagation through ICG clock-enable and async-reset controls and `.undef`
  `m.latchReset` power-on initialization.
- Compact padding-deterministic `QzModelState` (`std::memset`, `nr_*` staging in `QzModelCtx`),
  rewind-safe `QzScheduler`, C-string-escaped reflection tables, `O(1)` `Array Bool` cone sets,
  `constexpr` wide constants (`u_from_u128` / `QBits`), and split-TU emission (`> 4,000` ops).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Sim

open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Quartz.Backend

@[expose] public section

/-! ## 1. Configuration & Output Bundle Types -/

/-- Value representation policy for emitted C++ code. -/
inductive ValuePolicy where
  | bitInt23
  | bits4X
  deriving DecidableEq, Repr, Inhabited

/-- Configuration for `emitCppSim`. -/
structure EmitConfig where
  policy           : ValuePolicy := .bitInt23
  enableCdcFuzz    : Bool := false
  splitTuThreshold : Nat := 4000
  deriving DecidableEq, Repr, Inhabited

/-- Generated C++ translation unit bundle (single-TU or split-TU for large designs). -/
structure CppSimBundle where
  headerName : String
  headerCode : String
  mainName   : String
  mainCode   : String
  extraTUs   : Array (String × String) := #[]
  deriving DecidableEq, Repr

/-! ## 2. Low-Level Formatting & C-String Escaping Helpers -/

/-- Sanitize an arbitrary signal/module name into a safe C++ identifier. -/
def sanitizeCppIdent (s : String) : String :=
  if s.isEmpty then "unnamed"
  else
    let cs := s.toList.map fun c =>
      if c.isAlphanum || c == '_' then c else '_'
    match cs with
    | [] => "unnamed"
    | c :: _ => if c.isDigit then "_" ++ String.ofList cs else String.ofList cs

/-- Format a byte `< 0x20` or `>= 0x7F` as a fixed 3-digit C++ octal escape `\ooo`. -/
def octalEscapeByte (n : Nat) : List Char :=
  let d2 := Char.ofNat ('0'.toNat + (n / 64) % 8)
  let d1 := Char.ofNat ('0'.toNat + (n / 8) % 8)
  let d0 := Char.ofNat ('0'.toNat + n % 8)
  ['\\', d2, d1, d0]

/-- Escape arbitrary RTL/Yosys identifiers (`\u_core.alu$1`) for C++ string literals, encoding
control characters (`< 0x20`) and non-ASCII bytes (`>= 0x7F`) as 3-digit octal `\ooo`. -/
def escapeCppString (s : String) : String :=
  let rec go : List UInt8 → List Char
    | [] => []
    | b :: bs =>
      let n := b.toNat
      if n == 0x5C then '\\' :: '\\' :: go bs
      else if n == 0x22 then '\\' :: '"' :: go bs
      else if n == 0x0A then '\\' :: 'n' :: go bs
      else if n == 0x0D then '\\' :: 'r' :: go bs
      else if n == 0x09 then '\\' :: 't' :: go bs
      else if n < 0x20 || n >= 0x7F then octalEscapeByte n ++ go bs
      else Char.ofNat n :: go bs
  String.ofList (go s.toUTF8.toList)

/-- Per-module C++ namespace isolating internal structs and helpers against ELF/ODR collisions. -/
def modNamespace (name : String) : String :=
  s!"qz_mod_{sanitizeCppIdent name}"

/-- Map `SignalKind` to its `qz_signal_kind_t` C enumerator name. -/
def signalKindCpp : SignalKind → String
  | .input    => "QZ_SIG_INPUT"
  | .output   => "QZ_SIG_OUTPUT"
  | .reg      => "QZ_SIG_REG"
  | .wire     => "QZ_SIG_WIRE"
  | .blackbox => "QZ_SIG_BLACKBOX"

/-- Whether `debugSignals[i]` refers to a combinational wire slot needing a `dbg_<i>` field. -/
def debugSignalNeedsField (nIn nReg : Nat) (widths : Array Nat) (ds : SignalDesc) : Bool :=
  ds.width > 0 && ds.slot >= nIn + nReg && widths[ds.slot]? == some ds.width

/-- Resolve the `QzModelState` field name for `debugSignals[idx]` (read-only reflection). -/
def debugSignalField? (nIn nReg : Nat) (widths : Array Nat) (idx : Nat)
    (ds : SignalDesc) : Option String :=
  if ds.width == 0 || widths[ds.slot]? != some ds.width then none
  else if ds.slot < nIn then some s!"in_{ds.slot}"
  else if ds.slot < nIn + nReg then some s!"r_{ds.slot - nIn}"
  else some s!"dbg_{idx}"

/-- Effective port/register name with fallback `pfx_idx` when empty. -/
def effName (name pfx : String) (idx : Nat) : String :=
  if name.isEmpty then s!"{pfx}_{idx}" else name

/-- Number of 64-bit limbs required for width `w`. -/
def numLimbs (w : Nat) : Nat :=
  if w == 0 then 0 else (w + 63) / 64

/-- Format a pure 2-state `UVal<w>` constant expression with zero IIFE lambdas. -/
def emitUValConst (w : Nat) (val : Nat) : String :=
  if w == 0 then "0"
  else if w <= 64 then
    let masked := val % (1 <<< w)
    s!"qz::u_from_u64<{w}>({masked}ULL)"
  else if w <= 128 then
    let masked := val % (1 <<< w)
    let lo := masked &&& 0xFFFFFFFFFFFFFFFF
    let hi := masked >>> 64
    s!"qz::u_from_u128<{w}>({lo}ULL, {hi}ULL)"
  else
    let masked := val % (1 <<< w)
    let nl := numLimbs w
    let limbs := (List.range nl).map fun i =>
      let limb := (masked >>> (64 * i)) &&& 0xFFFFFFFFFFFFFFFF
      s!"{limb}ULL"
    let body := String.intercalate ", " limbs
    s!"qz::QBits<{w}>::of_words({body})"

/-- Format a `Nat` literal as C++ `UVal<w>` or known `Bits4<w>` constant expression. -/
def emitConstExpr (pol : ValuePolicy) (w : Nat) (val : Nat) : String :=
  if w == 0 then "0"
  else
    let uExpr := emitUValConst w val
    match pol with
    | .bitInt23 => uExpr
    | .bits4X => s!"qz::Bits4<{w}>::known({uExpr})"

/-- Extract `(initVal, initXMask)` for `w` bits starting at `bitOff` in `latchReset`. -/
def decodeLatchResetSlice (lr : Array LatchReset) (bitOff w : Nat) : Nat × Nat :=
  Id.run do
    let mut v : Nat := 0
    let mut x : Nat := 0
    for j in [:w] do
      match lr.getD (bitOff + j) .zero with
      | .zero  => pure ()
      | .one   => v := v ||| (1 <<< j)
      | .undef => x := x ||| (1 <<< j)
    return (v, x)

/-- Render the C++ value type for width `w` under `pol`. -/
def emitValType (pol : ValuePolicy) (w : Nat) : String :=
  match pol with
  | .bitInt23 => s!"qz::UVal<{w}>"
  | .bits4X => s!"qz::Bits4<{w}>"

/-- Compute the width table for all slots (`In ++ Reg ++ stmts`). -/
def computeSlotWidths {In Reg Out : List Nat} (m : SimModule In Reg Out) : Array Nat :=
  let base := (In ++ Reg).toArray
  m.stmts.foldl (init := base) fun acc op => acc.push op.outWidth

/-- Return the C++ expression referencing slot `slotIdx` inside an evaluation function. -/
def slotExpr {In Reg Out : List Nat} (_m : SimModule In Reg Out) (slotIdx : Nat) : String :=
  if slotIdx < In.length then s!"c->st.in_{slotIdx}"
  else if slotIdx < In.length + Reg.length then s!"c->st.r_{slotIdx - In.length}"
  else s!"s_{slotIdx}"

/-! ## 3. WordOp Straight-Line SSA Emission -/

/-- Emit one `WordOp` statement binding `const auto s_<slot> = ...;`. -/
def emitWordOpStmt {In Reg Out : List Nat} (m : SimModule In Reg Out) (pol : ValuePolicy)
    (_widths : Array Nat) (stmtIdx : Nat) (op : WordOp) : String :=
  let baseSlot := In.length + Reg.length
  let dst := s!"s_{baseSlot + stmtIdx}"
  let ref (s : Nat) : String := slotExpr m s
  let rhs : String :=
    match op with
    | .const w val => emitConstExpr pol w val.toNat
    | .not w a =>
      if w == 0 then "0"
      else match pol with
        | .bitInt23 => s!"(qz::UVal<{w}>)(~({ref a}))"
        | .bits4X => s!"qz::b4_not<{w}>({ref a})"
    | .and w a b =>
      if w == 0 then "0"
      else match pol with
        | .bitInt23 => s!"(qz::UVal<{w}>)(({ref a}) & ({ref b}))"
        | .bits4X => s!"qz::b4_and<{w}>({ref a}, {ref b})"
    | .or w a b =>
      if w == 0 then "0"
      else match pol with
        | .bitInt23 => s!"(qz::UVal<{w}>)(({ref a}) | ({ref b}))"
        | .bits4X => s!"qz::b4_or<{w}>({ref a}, {ref b})"
    | .xor w a b =>
      if w == 0 then "0"
      else match pol with
        | .bitInt23 => s!"(qz::UVal<{w}>)(({ref a}) ^ ({ref b}))"
        | .bits4X => s!"qz::b4_xor<{w}>({ref a}, {ref b})"
    | .add w a b =>
      if w == 0 then "0"
      else match pol with
        | .bitInt23 => s!"(qz::UVal<{w}>)(({ref a}) + ({ref b}))"
        | .bits4X => s!"qz::b4_add<{w}>({ref a}, {ref b})"
    | .sub w a b =>
      if w == 0 then "0"
      else match pol with
        | .bitInt23 => s!"(qz::UVal<{w}>)(({ref a}) - ({ref b}))"
        | .bits4X => s!"qz::b4_sub<{w}>({ref a}, {ref b})"
    | .mul w a b =>
      if w == 0 then "0"
      else match pol with
        | .bitInt23 => s!"(qz::UVal<{w}>)(({ref a}) * ({ref b}))"
        | .bits4X => s!"qz::b4_mul<{w}>({ref a}, {ref b})"
    | .shl w nw a s =>
      if w == 0 then "0"
      else if nw == 0 then ref a
      else match pol with
        | .bitInt23 => s!"qz::u_shl<{w}, {nw}>({ref a}, {ref s})"
        | .bits4X => s!"qz::b4_shl<{w}, {nw}>({ref a}, {ref s})"
    | .lshr w nw a s =>
      if w == 0 then "0"
      else if nw == 0 then ref a
      else match pol with
        | .bitInt23 => s!"qz::u_lshr<{w}, {nw}>({ref a}, {ref s})"
        | .bits4X => s!"qz::b4_lshr<{w}, {nw}>({ref a}, {ref s})"
    | .ashr w nw a s =>
      if w == 0 then "0"
      else if nw == 0 then ref a
      else match pol with
        | .bitInt23 => s!"qz::u_ashr<{w}, {nw}>({ref a}, {ref s})"
        | .bits4X => s!"qz::b4_ashr<{w}, {nw}>({ref a}, {ref s})"
    | .eq w a b =>
      if w == 0 then emitConstExpr pol 1 1
      else match pol with
        | .bitInt23 => s!"qz::u_eq<{w}>({ref a}, {ref b})"
        | .bits4X => s!"qz::b4_eq<{w}>({ref a}, {ref b})"
    | .ult w a b =>
      if w == 0 then emitConstExpr pol 1 0
      else match pol with
        | .bitInt23 => s!"qz::u_ult<{w}>({ref a}, {ref b})"
        | .bits4X => s!"qz::b4_ult<{w}>({ref a}, {ref b})"
    | .slt w a b =>
      if w == 0 then emitConstExpr pol 1 0
      else match pol with
        | .bitInt23 => s!"qz::u_slt<{w}>({ref a}, {ref b})"
        | .bits4X => s!"qz::b4_slt<{w}>({ref a}, {ref b})"
    | .extract aw lo len a =>
      if len == 0 then "0"
      else if aw == 0 then emitConstExpr pol len 0
      else match pol with
        | .bitInt23 => s!"qz::u_extract<{aw}, {lo}, {len}>({ref a})"
        | .bits4X => s!"qz::b4_extract<{aw}, {lo}, {len}>({ref a})"
    | .concat w1 w2 hi lo =>
      if w1 + w2 == 0 then "0"
      else if w1 == 0 then ref lo
      else if w2 == 0 then ref hi
      else match pol with
        | .bitInt23 => s!"qz::u_concat<{w1}, {w2}>({ref hi}, {ref lo})"
        | .bits4X => s!"qz::b4_concat<{w1}, {w2}>({ref hi}, {ref lo})"
    | .zext aw w' a =>
      if w' == 0 then "0"
      else if aw == 0 then emitConstExpr pol w' 0
      else match pol with
        | .bitInt23 => s!"qz::u_zext<{aw}, {w'}>({ref a})"
        | .bits4X => s!"qz::b4_zext<{aw}, {w'}>({ref a})"
    | .sext aw w' a =>
      if w' == 0 then "0"
      else if aw == 0 then emitConstExpr pol w' 0
      else match pol with
        | .bitInt23 => s!"qz::u_sext<{aw}, {w'}>({ref a})"
        | .bits4X => s!"qz::b4_sext<{aw}, {w'}>({ref a})"
    | .rep ew n a =>
      if ew * n == 0 then "0"
      else match pol with
        | .bitInt23 => s!"qz::u_rep<{ew}, {n}>({ref a})"
        | .bits4X => s!"qz::b4_rep<{ew}, {n}>({ref a})"
    | .ite w c t f =>
      if w == 0 then "0"
      else match pol with
        | .bitInt23 => s!"qz::u_ite<{w}>({ref c}, {ref t}, {ref f})"
        | .bits4X => s!"qz::b4_ite<{w}>({ref c}, {ref t}, {ref f})"
  if op.outWidth == 0 then
    s!"  [[maybe_unused]] const int {dst} = 0;\n"
  else
    s!"  [[maybe_unused]] const {emitValType pol op.outWidth} {dst} = {rhs};\n"

/-- Emit an active-high 1-bit expression (`UVal<1>` or `Bits4<1>`) representing whether
`ar` is asserted (`activeLow ? ~rst : rst`). -/
def emitRstActiveVal {In Reg Out : List Nat} (m : SimModule In Reg Out) (pol : ValuePolicy)
    (ar : AsyncReset) : String :=
  let e := slotExpr m ar.rstSlot
  match pol, ar.activeLow with
  | .bitInt23, false => e
  | .bitInt23, true  => s!"(qz::UVal<1>)(~({e}))"
  | .bits4X,   false => e
  | .bits4X,   true  => s!"qz::b4_not<1>({e})"

/-- Emit a boolean condition testing whether 1-bit expression `act` is definitively `0`. -/
def emitIsDefZero (pol : ValuePolicy) (act : String) : String :=
  match pol with
  | .bitInt23 => s!"(qz::u_to_u64_sat<1>({act}) == 0ULL)"
  | .bits4X   => s!"(!({act}).has_x() && qz::u_to_u64_sat<1>(({act}).v) == 0ULL)"

/-- Emit a boolean condition testing whether 1-bit expression `act` is definitively `1`. -/
def emitIsDefOne (pol : ValuePolicy) (act : String) : String :=
  match pol with
  | .bitInt23 => s!"(qz::u_to_u64_sat<1>({act}) == 1ULL)"
  | .bits4X   => s!"(!({act}).has_x() && qz::u_to_u64_sat<1>(({act}).v) == 1ULL)"

/-- Emit a 2-state or 4-state mux `ite(cond1b, tExpr, fExpr)` of width `w`. -/
def emitMuxExpr (pol : ValuePolicy) (w : Nat) (cond1b tExpr fExpr : String) : String :=
  match pol with
  | .bitInt23 => s!"qz::u_ite<{w}>({cond1b}, {tExpr}, {fExpr})"
  | .bits4X   => s!"qz::b4_ite<{w}>({cond1b}, {tExpr}, {fExpr})"

/-! ## 4. POD State, Staging Context, Reflection Tables & Function Body Emitters -/

/-- Emit the POD `State` struct (`nr_*` staging moved to `QzModelCtx`!) and header. -/
def emitHeader {In Reg Out : List Nat} (m : SimModule In Reg Out) (cfg : EmitConfig) : String :=
  Id.run do
    let guard := s!"QZ_MODEL_{sanitizeCppIdent m.name}_HPP"
    let ns := modNamespace m.name
    let widths := computeSlotWidths m
    let mut s := s!"#ifndef {guard}\n#define {guard}\n"
    s := s ++ "#include \"qz_sim_rt.hpp\"\n"
    s := s ++ "#include <cstring>\n#include <type_traits>\n\n"
    s := s ++ "#ifndef QZ_INTERNAL\n"
    s := s ++ "#if defined(__GNUC__) || defined(__clang__)\n"
    s := s ++ "#define QZ_INTERNAL __attribute__((visibility(\"hidden\")))\n"
    s := s ++ "#else\n#define QZ_INTERNAL\n#endif\n#endif\n\n"
    s := s ++ s!"namespace {ns} \{\n\n"
    s := s ++ "struct QzModelState {\n"
    for i in [:m.inPorts.size] do
      let p := m.inPorts[i]!
      if p.width > 0 then
        s := s ++ s!"  {emitValType cfg.policy p.width} in_{i}\{};\n"
    for i in [:m.regs.size] do
      let r := m.regs[i]!
      if r.width > 0 then
        s := s ++ s!"  {emitValType cfg.policy r.width} r_{i}\{};\n"
    for i in [:m.outPorts.size] do
      let p := m.outPorts[i]!
      if p.width > 0 then
        s := s ++ s!"  {emitValType cfg.policy p.width} out_{i}\{};\n"
    for i in [:m.badSlots.size] do
      s := s ++ s!"  {emitValType cfg.policy 1} bad_{i}\{};\n"
    for i in [:m.debugSignals.size] do
      let ds := m.debugSignals[i]!
      if debugSignalNeedsField In.length Reg.length widths ds then
        s := s ++ s!"  {emitValType cfg.policy ds.width} dbg_{i}\{};\n"
    s := s ++ "  uint64_t time_fs = 0;\n};\n\n"
    s := s ++ "static_assert(std::is_trivially_copyable_v<QzModelState>, "
    s := s ++ "\"QzModelState must be O(1) memcpy-snapshot POD\");\n\n"
    s := s ++ "struct QzModelStaging {\n"
    for i in [:m.regs.size] do
      let r := m.regs[i]!
      if r.width > 0 then
        s := s ++ s!"  {emitValType cfg.policy r.width} nr_{i}\{};\n"
        if cfg.enableCdcFuzz && r.isCdcSync then
          s := s ++ s!"  {emitValType cfg.policy r.width} cdc_prev_d_{i}\{};\n"
          s := s ++ s!"  {emitValType cfg.policy r.width} cdc_cur_d_{i}\{};\n"
    let nDomArr := Nat.max 1 m.domains.size
    s := s ++ s!"  bool dom_noop[{nDomArr}]\{};\n};\n\n"
    s := s ++ "struct QzBbEntry { qz_bb_fn_t fn = nullptr; void* user = nullptr; };\n\n"
    let nBb := Nat.max 1 m.blackboxes.size
    s := s ++ "struct QzModelCtx {\n"
    s := s ++ "  QzModelState st{};\n"
    s := s ++ "  QzModelStaging stg{};\n"
    s := s ++ s!"  QzBbEntry bbs[{nBb}]\{};\n"
    s := s ++ "  qz::QzScheduler sched{};\n"
    s := s ++ "  qz::QzCdcFuzz cdc_fuzz{};\n"
    s := s ++ "  qz::QzVcdWriter vcd{};\n"
    s := s ++ "};\n\n"
    s := s ++ "QZ_INTERNAL void qz_eval_comb_impl(QzModelCtx* c);\n"
    s := s ++ "QZ_INTERNAL void qz_apply_async_resets_impl("
    s := s ++ "QzModelCtx* c, const uint64_t* mask, uint32_t nw);\n"
    if cfg.enableCdcFuzz then
      s := s ++ "QZ_INTERNAL void qz_refresh_cdc_wires_impl(QzModelCtx* c, bool is_init);\n"
    for d in m.domains do
      s := s ++ s!"QZ_INTERNAL void qz_eval_domain_next_{d.id}(QzModelCtx* c);\n"
    s := s ++ s!"\n}  // namespace {ns}\n"
    s := s ++ s!"\n#endif /* {guard} */\n"
    return s

/-- Emit `qz_eval_comb_impl` evaluating `cones.combOutOps` and writing outputs, `badSlots`,
and staged `debugSignals` wires. -/
def emitEvalCombFn {In Reg Out : List Nat} (m : SimModule In Reg Out) (cfg : EmitConfig)
    (widths : Array Nat) (cones : ConePartition) : String :=
  Id.run do
    let ns := modNamespace m.name
    let mut s := s!"namespace {ns} \{\n"
    s := s ++ "QZ_INTERNAL void qz_eval_comb_impl(QzModelCtx* c) {\n  (void)c;\n"
    for idx in cones.combOutOps do
      let op := m.stmts.getD idx (.const 0 0#0)
      s := s ++ emitWordOpStmt m cfg.policy widths idx op
    for i in [:m.outPorts.size] do
      let p := m.outPorts[i]!
      if p.width > 0 then
        s := s ++ s!"  c->st.out_{i} = {slotExpr m p.slot};\n"
    for i in [:m.badSlots.size] do
      let bs := m.badSlots[i]!
      s := s ++ s!"  c->st.bad_{i} = {slotExpr m bs};\n"
    for i in [:m.debugSignals.size] do
      let ds := m.debugSignals[i]!
      if debugSignalNeedsField In.length Reg.length widths ds then
        s := s ++ s!"  c->st.dbg_{i} = {slotExpr m ds.slot};\n"
    for bb in m.blackboxes do
      if !bb.isSeq then
        s := s ++ s!"  if (c->bbs[{bb.id}].fn) \{\n"
        s := s ++ s!"    c->bbs[{bb.id}].fn(c, {bb.id}U, c->bbs[{bb.id}].user);\n  }\n"
    s := s ++ s!"}\n}  // namespace {ns}\n\n"
    return s

/-- Emit `qz_apply_async_resets_impl` using two-phase NBA staging (all reset predicates read
strictly pre-reset state before any `c->st.r_i` is updated), 4-state `b4_ite` X-prop,
`RST360` `reg_mask`, and a trailing `qz_eval_comb_impl(c)`. -/
def emitAsyncResetFn {In Reg Out : List Nat} (m : SimModule In Reg Out) (cfg : EmitConfig)
    (widths : Array Nat) : String :=
  Id.run do
    let ns := modNamespace m.name
    let baseSlot := In.length + Reg.length
    let rstRoots := m.regs.foldl (init := #[]) fun acc r =>
      match r.asyncReset? with
      | some ar => acc.push ar.rstSlot
      | none => acc
    let rstCone := collectCone baseSlot m.stmts rstRoots
    let mut s := s!"namespace {ns} \{\n"
    s := s ++ "QZ_INTERNAL void qz_apply_async_resets_impl("
    s := s ++ "QzModelCtx* c, const uint64_t* mask, uint32_t nw) {\n"
    s := s ++ "  (void)c; (void)mask; (void)nw;\n"
    for idx in rstCone do
      let op := m.stmts.getD idx (.const 0 0#0)
      s := s ++ emitWordOpStmt m cfg.policy widths idx op
    -- Phase 1: stage all triggered async resets into `c->stg.nr_i` against pre-reset `c->st.r_*`
    for i in [:m.regs.size] do
      let r := m.regs[i]!
      if r.width > 0 then
        if let some ar := r.asyncReset? then
          let actExpr := emitRstActiveVal m cfg.policy ar
          let notZero := s!"!{emitIsDefZero cfg.policy actExpr}"
          let rval := emitConstExpr cfg.policy r.width ar.resetValNat
          let merged := emitMuxExpr cfg.policy r.width actExpr rval s!"c->st.r_{i}"
          let wIdx := i / 64
          let bIdx := i % 64
          s := s ++ s!"  bool rst_hit_{i} = false;\n"
          s := s ++ s!"  if ((!mask || ({wIdx}U < nw && ((mask[{wIdx}U] >> {bIdx}U) & 1ULL)))"
          s := s ++ s!" && {notZero}) \{\n"
          s := s ++ s!"    c->stg.nr_{i} = {merged};\n"
          s := s ++ s!"    rst_hit_{i} = true;\n"
          s := s ++ "  }\n"
    -- Phase 2: commit staged async-reset values into `c->st.r_i`
    for i in [:m.regs.size] do
      let r := m.regs[i]!
      if r.width > 0 && r.asyncReset?.isSome then
        s := s ++ s!"  if (rst_hit_{i}) c->st.r_{i} = c->stg.nr_{i};\n"
    if cfg.enableCdcFuzz then
      s := s ++ "  qz_refresh_cdc_wires_impl(c, true);\n"
    s := s ++ "  qz_eval_comb_impl(c);\n"
    s := s ++ s!"}\n}  // namespace {ns}\n\n"
    return s

/-- Emit `qz_refresh_cdc_wires_impl` tracking `prev_d -> cur_d` transitions on CDC sync flops
so `--cdc-fuzz` perturbs only transitioning bits (preserving valid Gray-coded synchronizers). -/
def emitCdcWiresFn {In Reg Out : List Nat} (m : SimModule In Reg Out) (cfg : EmitConfig)
    (widths : Array Nat) : String :=
  Id.run do
    if !cfg.enableCdcFuzz then return ""
    let ns := modNamespace m.name
    let baseSlot := In.length + Reg.length
    let mut cdcRegs : Array (Nat × RegDesc) := #[]
    let mut roots : Array Nat := #[]
    for i in [:m.regs.size] do
      let r := m.regs[i]!
      if r.isCdcSync && r.width > 0 then
        cdcRegs := cdcRegs.push (i, r)
        roots := roots.push r.nextSlot
    let mut s := s!"namespace {ns} \{\n"
    s := s ++ "QZ_INTERNAL void qz_refresh_cdc_wires_impl(QzModelCtx* c, bool is_init) {\n"
    s := s ++ "  (void)c; (void)is_init;\n"
    if !cdcRegs.isEmpty then
      let cone := collectCone baseSlot m.stmts roots
      for idx in cone do
        let op := m.stmts.getD idx (.const 0 0#0)
        s := s ++ emitWordOpStmt m cfg.policy widths idx op
      for (i, r) in cdcRegs do
        let de := slotExpr m r.nextSlot
        let eqC :=
          match cfg.policy with
          | .bitInt23 => s!"({de} == c->stg.cdc_cur_d_{i})"
          | .bits4X =>
            s!"({de}.v == c->stg.cdc_cur_d_{i}.v && {de}.x == c->stg.cdc_cur_d_{i}.x)"
        s := s ++ "  if (is_init) {\n"
        s := s ++ s!"    c->stg.cdc_cur_d_{i} = {de};\n"
        s := s ++ s!"    c->stg.cdc_prev_d_{i} = {de};\n"
        s := s ++ s!"  } else if (!{eqC}) \{\n"
        s := s ++ s!"    c->stg.cdc_prev_d_{i} = c->stg.cdc_cur_d_{i};\n"
        s := s ++ s!"    c->stg.cdc_cur_d_{i} = {de};\n"
        s := s ++ "  }\n"
    s := s ++ s!"}\n}  // namespace {ns}\n\n"
    return s

/-- Emit `qz_eval_domain_next_<domId>` with `O(1)` `Array Bool` guard dedup, 4-state-exact
ICG skip-cone (`b4_ite` when `icg_en` is `X`), async-reset precedence, and `--cdc-fuzz`. -/
def emitDomainNextFn {In Reg Out : List Nat} (m : SimModule In Reg Out) (cfg : EmitConfig)
    (widths : Array Nat) (cones : ConePartition) (dom : ClockDomain) : String :=
  Id.run do
    let ns := modNamespace m.name
    let baseSlot := In.length + Reg.length
    let mut s := s!"namespace {ns} \{\n"
    s := s ++ s!"QZ_INTERNAL void qz_eval_domain_next_{dom.id}(QzModelCtx* c) \{\n"
    s := s ++ s!"  c->stg.dom_noop[{dom.id}] = false;\n"
    let mut guardRoots : Array Nat := #[]
    if let some enSlot := dom.icgEnSlot? then
      guardRoots := guardRoots.push enSlot
    let mut sharedRst? : Option (Nat × Bool) := none
    let mut firstReg := true
    let mut allSameRst := true
    for r in m.regs do
      if r.domainId == dom.id && r.width > 0 then
        if let some ar := r.asyncReset? then
          guardRoots := guardRoots.push ar.rstSlot
          if firstReg then
            sharedRst? := some (ar.rstSlot, ar.activeLow)
            firstReg := false
          else if sharedRst? != some (ar.rstSlot, ar.activeLow) then
            allSameRst := false
        else
          allSameRst := false
    if !allSameRst then sharedRst? := none
    let guardCone := collectCone baseSlot m.stmts guardRoots
    let mut inGuard : Array Bool := Array.replicate m.stmts.size false
    for idx in guardCone do
      if idx < inGuard.size then
        inGuard := inGuard.set! idx true
      let op := m.stmts.getD idx (.const 0 0#0)
      s := s ++ emitWordOpStmt m cfg.policy widths idx op
    -- Fast shared async-reset check (skips entire cone when domain reset is asserted!)
    if let some (rSlot, actLow) := sharedRst? then
      let shAr : AsyncReset := { rstSlot := rSlot, activeLow := actLow, resetValNat := 0 }
      let act := emitRstActiveVal m cfg.policy shAr
      s := s ++ s!"  [[maybe_unused]] const bool sh_rst_zero = {emitIsDefZero cfg.policy act};\n"
      if cfg.policy == .bitInt23 then
        s := s ++ "  if (!sh_rst_zero) {\n"
        for i in [:m.regs.size] do
          let r := m.regs[i]!
          if r.domainId == dom.id && r.width > 0 then
            let rv := match r.asyncReset? with | some a => a.resetValNat | none => 0
            s := s ++ s!"    c->stg.nr_{i} = {emitConstExpr cfg.policy r.width rv};\n"
        s := s ++ "    return;\n  }\n"
    -- Fast skip when ICG enable is definitively 0 (O(1) zero-copy noop when reset inactive!)
    if let some enSlot := dom.icgEnSlot? then
      let enVal := slotExpr m enSlot
      s := s ++ s!"  const auto icg_val = {enVal};\n"
      s := s ++ s!"  if ({emitIsDefZero cfg.policy "icg_val"}) \{\n"
      if sharedRst?.isSome then
        s := s ++ "    if (sh_rst_zero) {\n"
        s := s ++ s!"      c->stg.dom_noop[{dom.id}] = true;\n      return;\n    }\n"
      else if m.regs.all (fun r => r.domainId != dom.id || r.asyncReset?.isNone) then
        s := s ++ s!"    c->stg.dom_noop[{dom.id}] = true;\n    return;\n"
      for i in [:m.regs.size] do
        let r := m.regs[i]!
        if r.domainId == dom.id && r.width > 0 then
          match r.asyncReset? with
          | some ar =>
            let act := emitRstActiveVal m cfg.policy ar
            let rval := emitConstExpr cfg.policy r.width ar.resetValNat
            let mux := emitMuxExpr cfg.policy r.width act rval s!"c->st.r_{i}"
            s := s ++ s!"    c->stg.nr_{i} = {mux};\n"
          | none =>
            s := s ++ s!"    c->stg.nr_{i} = c->st.r_{i};\n"
      s := s ++ "    return;\n  }\n"
    -- Evaluate remaining ops in this domain's cone
    let domOps := cones.domainOps.getD dom.id #[]
    for idx in domOps do
      if !(inGuard.getD idx false) then
        let op := m.stmts.getD idx (.const 0 0#0)
        s := s ++ emitWordOpStmt m cfg.policy widths idx op
    -- Stage next-state values (zero redundant muxes in 2-state when icg/sh_rst already checked!)
    for i in [:m.regs.size] do
      let r := m.regs[i]!
      if r.domainId == dom.id && r.width > 0 then
        let rawNxt := slotExpr m r.nextSlot
        let gatedNxt :=
          match cfg.policy, dom.icgEnSlot? with
          | .bits4X, some _ => emitMuxExpr cfg.policy r.width "icg_val" rawNxt s!"c->st.r_{i}"
          | _, _ => rawNxt
        let needRstMux := !(cfg.policy == .bitInt23 && sharedRst?.isSome)
        if !(cfg.enableCdcFuzz && r.isCdcSync) && (!needRstMux || r.asyncReset?.isNone) then
          s := s ++ s!"  c->stg.nr_{i} = {gatedNxt};\n"
        else
          s := s ++ "  {\n"
          s := s ++ s!"    auto nxt_v = {gatedNxt};\n"
          if cfg.enableCdcFuzz && r.isCdcSync then
            let rstNotAct :=
              match r.asyncReset? with
              | some ar => emitIsDefZero cfg.policy (emitRstActiveVal m cfg.policy ar)
              | none => "true"
            s := s ++ s!"    if ({rstNotAct}) \{\n"
            s := s ++ "      const auto raw_d = nxt_v;\n"
            s := s ++ s!"      const auto prev_d = c->stg.cdc_prev_d_{i};\n"
            s := s ++ "      uint32_t flt = c->cdc_fuzz.sample_fault();\n"
            s := s ++ "      if (flt == 1U) nxt_v = prev_d;\n"
            if cfg.policy == .bitInt23 then
              s := s ++ "      else if (flt == 2U) "
              s := s ++ s!"nxt_v = c->cdc_fuzz.skew_uval<{r.width}>(prev_d, raw_d);\n"
            else
              s := s ++ "      else if (flt == 2U) "
              s := s ++ s!"nxt_v = c->cdc_fuzz.skew_bits4<{r.width}>(prev_d, raw_d);\n"
            s := s ++ s!"      c->stg.cdc_prev_d_{i} = raw_d;\n"
            s := s ++ s!"      c->stg.cdc_cur_d_{i} = raw_d;\n"
            s := s ++ "    }\n"
          match needRstMux, r.asyncReset? with
          | true, some ar =>
            let act := emitRstActiveVal m cfg.policy ar
            let rval := emitConstExpr cfg.policy r.width ar.resetValNat
            let finalExpr := emitMuxExpr cfg.policy r.width act rval "nxt_v"
            s := s ++ s!"    c->stg.nr_{i} = {finalExpr};\n"
          | _, _ =>
            s := s ++ s!"    c->stg.nr_{i} = nxt_v;\n"
          s := s ++ "  }\n"
    s := s ++ s!"}\n}  // namespace {ns}\n\n"
    return s

/-- Emit the reflection tables and `extern "C"` `qz_*` ABI implementations. -/
def emitAbiBody {In Reg Out : List Nat} (m : SimModule In Reg Out) (cfg : EmitConfig) : String :=
  Id.run do
    let ns := modNamespace m.name
    let widths := computeSlotWidths m
    let mut s := s!"using namespace {ns};\n\n"
    s := s ++ "[[maybe_unused]] static const qz_domain_desc_t kDomains[] = {\n"
    for d in m.domains do
      let edgeN : Nat := match d.edge with | .pos => 0 | .neg => 1
      let icgN : Nat := if d.icgEnSlot?.isSome then 1 else 0
      s := s ++ s!"  \{\"{escapeCppString d.name}\", {d.id}U, {edgeN}U, {icgN}U},\n"
    if m.domains.isEmpty then
      s := s ++ "  {\"clk\", 0U, 0U, 0U},\n"
    s := s ++ "};\n\n"
    let nIn := m.inPorts.size
    let nReg := m.regs.size
    let nOut := m.outPorts.size
    let nBad := m.badSlots.size
    let nDbg := m.debugSignals.size
    let nTot := nIn + nReg + nOut + nBad + nDbg
    s := s ++ "[[maybe_unused]] static const qz_signal_desc_t kSignals[] = {\n"
    for i in [:nIn] do
      let p := m.inPorts[i]!
      let nm := escapeCppString (effName p.name "in" i)
      s := s ++ s!"  \{\"{nm}\", {i}U, {p.width}U, QZ_SIG_INPUT, UINT32_MAX, 0U},\n"
    for i in [:nReg] do
      let r := m.regs[i]!
      let nm := escapeCppString (effName r.name "reg" i)
      let flg : Nat := (if r.isCdcSync then 1 else 0) + (if r.asyncReset?.isSome then 2 else 0)
      s := s ++ s!"  \{\"{nm}\", {nIn + i}U, {r.width}U, QZ_SIG_REG, {r.domainId}U, {flg}U},\n"
    for i in [:nOut] do
      let p := m.outPorts[i]!
      let nm := escapeCppString (effName p.name "out" i)
      s := s ++ s!"  \{\"{nm}\", {nIn + nReg + i}U, {p.width}U, QZ_SIG_OUTPUT, UINT32_MAX, 0U},\n"
    for i in [:nBad] do
      let cid := nIn + nReg + nOut + i
      s := s ++ s!"  \{\"bad_{i}\", {cid}U, 1U, QZ_SIG_OUTPUT, UINT32_MAX, 0U},\n"
    for i in [:nDbg] do
      let ds := m.debugSignals[i]!
      let cid := nIn + nReg + nOut + nBad + i
      let nm := escapeCppString (effName ds.name "dbg" i)
      let kStr := signalKindCpp ds.kind
      let domStr :=
        if ds.kind == .reg && ds.slot >= In.length && ds.slot < In.length + Reg.length then
          s!"{(m.regs.getD (ds.slot - In.length) default).domainId}U"
        else "UINT32_MAX"
      s := s ++ s!"  \{\"{nm}\", {cid}U, {ds.width}U, {kStr}, {domStr}, 0U},\n"
    if nTot == 0 then
      s := s ++ "  {\"_empty\", 0U, 0U, QZ_SIG_WIRE, UINT32_MAX, 0U},\n"
    s := s ++ "};\n\n"
    -- Internal per-domain & lifecycle helpers (zero intra-DSO PLT interposition under RTLD_GLOBAL)
    s := s ++ "static void qz_eval_domain_next_core(QzModelCtx* c, uint32_t dom_id) {\n"
    s := s ++ "  (void)c;\n  switch (dom_id) {\n"
    for d in m.domains do
      s := s ++ s!"    case {d.id}U: qz_eval_domain_next_{d.id}(c); break;\n"
    s := s ++ "    default: break;\n  }\n}\n\n"
    s := s ++ "static void qz_commit_domain_core(QzModelCtx* c, uint32_t dom_id) {\n"
    s := s ++ "  (void)c;\n  switch (dom_id) {\n"
    for d in m.domains do
      s := s ++ s!"    case {d.id}U:\n"
      s := s ++ s!"      if (!c->stg.dom_noop[{d.id}]) \{\n"
      for i in [:nReg] do
        let r := m.regs[i]!
        if r.domainId == d.id && r.width > 0 then
          s := s ++ s!"        c->st.r_{i} = c->stg.nr_{i};\n"
      for bb in m.blackboxes do
        if bb.isSeq && bb.clockDom? == some d.id then
          s := s ++ s!"        if (c->bbs[{bb.id}].fn) \{\n"
          s := s ++ s!"          c->bbs[{bb.id}].fn(c, {bb.id}U, c->bbs[{bb.id}].user);\n"
          s := s ++ "        }\n"
      s := s ++ "      }\n"
      s := s ++ "      break;\n"
    s := s ++ "    default: break;\n  }\n}\n\n"
    -- Padding-deterministic reset decoding `initVal?`, `asyncReset?`, AND `m.latchReset`!
    s := s ++ "static void qz_reset_state_core(QzModelCtx* c) {\n"
    s := s ++ "  std::memset(&c->st, 0, sizeof(QzModelState));\n"
    s := s ++ "  std::memset(&c->stg, 0, sizeof(QzModelStaging));\n"
    s := s ++ "  c->sched.now_fs = 0;\n"
    let mut lrOff : Nat := 0
    for i in [:nReg] do
      let r := m.regs[i]!
      let (lrV, lrX) := decodeLatchResetSlice m.latchReset lrOff r.width
      lrOff := lrOff + r.width
      if r.width > 0 then
        let (initV, initX) : Nat × Nat :=
          match r.initVal? with
          | some iv => (iv, 0)
          | none =>
            if lrV != 0 || lrX != 0 then (lrV, lrX)
            else match r.asyncReset? with
              | some ar => (ar.resetValNat, 0)
              | none => (0, 0)
        match cfg.policy with
        | .bitInt23 =>
          if initV != 0 then
            let vExpr := emitUValConst r.width initV
            s := s ++ s!"  c->st.r_{i} = {vExpr};\n"
            s := s ++ s!"  c->stg.nr_{i} = {vExpr};\n"
        | .bits4X =>
          if initV != 0 || initX != 0 then
            let vClean := initV - (initV &&& initX)
            let vExpr := emitUValConst r.width vClean
            let xExpr := emitUValConst r.width initX
            s := s ++ s!"  c->st.r_{i} = \{{vExpr}, {xExpr}};\n"
            s := s ++ s!"  c->stg.nr_{i} = c->st.r_{i};\n"
    if cfg.enableCdcFuzz then
      s := s ++ "  qz_refresh_cdc_wires_impl(c, true);\n"
    s := s ++ "  qz_eval_comb_impl(c);\n}\n\n"
    let ndCap := Nat.min m.domains.size 64
    s := s ++ "static void qz_tick_domains_mask_core(QzModelCtx* c, uint64_t dom_mask) {\n"
    if ndCap == 0 then
      s := s ++ "  (void)dom_mask;\n"
    else
      s := s ++ s!"  const uint32_t nd = {ndCap}U;\n"
      s := s ++ "  for (uint32_t d = 0; d < nd && d < 64U; ++d) {\n"
      s := s ++ "    if ((dom_mask >> d) & UINT64_C(1)) qz_eval_domain_next_core(c, d);\n  }\n"
      s := s ++ "  for (uint32_t d = 0; d < nd && d < 64U; ++d) {\n"
      s := s ++ "    if ((dom_mask >> d) & UINT64_C(1)) qz_commit_domain_core(c, d);\n  }\n"
      if cfg.enableCdcFuzz then
        s := s ++ "  qz_refresh_cdc_wires_impl(c, false);\n"
    s := s ++ "  qz_eval_comb_impl(c);\n}\n\n"
    s := s ++ "static void qz_run_cycles_mask_core("
    s := s ++ "QzModelCtx* c, uint64_t dom_mask, uint64_t n_cycles) {\n"
    if ndCap == 0 then
      s := s ++ "  (void)dom_mask; (void)n_cycles;\n  qz_eval_comb_impl(c);\n"
    else
      s := s ++ s!"  const uint32_t nd = {ndCap}U;\n"
      if !m.blackboxes.isEmpty then
        s := s ++ "  qz_eval_comb_impl(c);\n"
      s := s ++ "  for (uint64_t k = 0; k < n_cycles; ++k) {\n"
      s := s ++ "    for (uint32_t d = 0; d < nd && d < 64U; ++d) {\n"
      s := s ++ "      if ((dom_mask >> d) & UINT64_C(1)) qz_eval_domain_next_core(c, d);\n"
      s := s ++ "    }\n"
      s := s ++ "    for (uint32_t d = 0; d < nd && d < 64U; ++d) {\n"
      s := s ++ "      if ((dom_mask >> d) & UINT64_C(1)) qz_commit_domain_core(c, d);\n"
      s := s ++ "    }\n"
      if cfg.enableCdcFuzz then
        s := s ++ "    qz_refresh_cdc_wires_impl(c, false);\n"
      if !m.blackboxes.isEmpty then
        s := s ++ "    qz_eval_comb_impl(c);\n"
      s := s ++ "  }\n"
      if m.blackboxes.isEmpty then
        s := s ++ "  qz_eval_comb_impl(c);\n"
    s := s ++ "}\n\n"
    let emitGetCase (cid w : Nat) (fld : String) (isX : Bool) : String :=
      match cfg.policy, isX with
      | .bitInt23, false =>
        s!"    case {cid}U: qz::u_to_limbs<{w}>(c->st.{fld}, dst); break;\n"
      | .bitInt23, true =>
        s!"    case {cid}U: std::memset(dst, 0, {numLimbs w}U * 8U); break;\n"
      | .bits4X, false =>
        s!"    case {cid}U: qz::u_to_limbs<{w}>(c->st.{fld}.v, dst); break;\n"
      | .bits4X, true =>
        s!"    case {cid}U: qz::u_to_limbs<{w}>(c->st.{fld}.x, dst); break;\n"
    let emitFieldGetterCore (fnName : String) (isX : Bool) : String := Id.run do
      let mut g := s!"static void {fnName}("
      g := g ++ "const QzModelCtx* c, uint32_t sig_id, uint64_t* dst) {\n"
      g := g ++ "  (void)c; (void)dst;\n  switch (sig_id) {\n"
      for i in [:nIn] do
        let p := m.inPorts[i]!
        if p.width > 0 then g := g ++ emitGetCase i p.width s!"in_{i}" isX
      for i in [:nReg] do
        let r := m.regs[i]!
        if r.width > 0 then g := g ++ emitGetCase (nIn + i) r.width s!"r_{i}" isX
      for i in [:nOut] do
        let p := m.outPorts[i]!
        if p.width > 0 then g := g ++ emitGetCase (nIn + nReg + i) p.width s!"out_{i}" isX
      for i in [:nBad] do
        g := g ++ emitGetCase (nIn + nReg + nOut + i) 1 s!"bad_{i}" isX
      for i in [:nDbg] do
        let ds := m.debugSignals[i]!
        if let some fld := debugSignalField? In.length Reg.length widths i ds then
          g := g ++ emitGetCase (nIn + nReg + nOut + nBad + i) ds.width fld isX
      g := g ++ "    default: break;\n  }\n}\n\n"
      return g
    s := s ++ emitFieldGetterCore "qz_get_bits_core" false
    s := s ++ emitFieldGetterCore "qz_get_xmask_core" true
    s := s ++ "extern \"C\" {\n\n"
    s := s ++ "QZ_ABI_EXPORT void qz_reset_state(void* ctx) {\n"
    s := s ++ "  qz_reset_state_core(static_cast<QzModelCtx*>(ctx));\n}\n\n"
    s := s ++ "QZ_ABI_EXPORT void* qz_create(void) {\n"
    s := s ++ "  auto* c = new QzModelCtx{};\n"
    s := s ++ "  qz_reset_state_core(c);\n  return c;\n}\n\n"
    s := s ++ "QZ_ABI_EXPORT void qz_destroy(void* ctx) { "
    s := s ++ "delete static_cast<QzModelCtx*>(ctx); }\n"
    s := s ++ "QZ_ABI_EXPORT size_t qz_state_bytes(const void*) { return sizeof(QzModelState); }\n"
    s := s ++ "QZ_ABI_EXPORT void qz_snapshot(const void* ctx, void* dst) {\n"
    s := s ++ "  const auto* c = static_cast<const QzModelCtx*>(ctx);\n"
    s := s ++ "  std::memcpy(dst, &c->st, sizeof(QzModelState));\n}\n"
    s := s ++ "QZ_ABI_EXPORT void qz_restore(void* ctx, const void* src) {\n"
    s := s ++ "  auto* c = static_cast<QzModelCtx*>(ctx);\n"
    s := s ++ "  std::memcpy(&c->st, src, sizeof(QzModelState));\n"
    s := s ++ "  c->sched.now_fs = c->st.time_fs;\n"
    if cfg.enableCdcFuzz then
      s := s ++ "  qz_refresh_cdc_wires_impl(c, true);\n"
    s := s ++ "}\n\n"
    s := s ++ "QZ_ABI_EXPORT void qz_eval_comb(void* ctx) {\n"
    s := s ++ "  qz_eval_comb_impl(static_cast<QzModelCtx*>(ctx));\n}\n"
    s := s ++ "QZ_ABI_EXPORT void qz_apply_async_resets(void* ctx) {\n"
    s := s ++ "  qz_apply_async_resets_impl(static_cast<QzModelCtx*>(ctx), nullptr, 0U);\n}\n"
    s := s ++ "QZ_ABI_EXPORT void qz_apply_async_resets_mask("
    s := s ++ "void* ctx, const uint64_t* m, uint32_t nw) {\n"
    s := s ++ "  qz_apply_async_resets_impl(static_cast<QzModelCtx*>(ctx), m, nw);\n}\n\n"
    s := s ++ "QZ_ABI_EXPORT void qz_eval_domain_next(void* ctx, uint32_t dom_id) {\n"
    s := s ++ "  qz_eval_domain_next_core(static_cast<QzModelCtx*>(ctx), dom_id);\n}\n\n"
    s := s ++ "QZ_ABI_EXPORT void qz_commit_domain(void* ctx, uint32_t dom_id) {\n"
    s := s ++ "  auto* c = static_cast<QzModelCtx*>(ctx);\n"
    s := s ++ "  qz_commit_domain_core(c, dom_id);\n"
    if cfg.enableCdcFuzz then
      s := s ++ "  qz_refresh_cdc_wires_impl(c, false);\n"
    s := s ++ "}\n\n"
    s := s ++ "QZ_ABI_EXPORT void qz_tick_domains_mask(void* ctx, uint64_t dom_mask) {\n"
    s := s ++ "  qz_tick_domains_mask_core(static_cast<QzModelCtx*>(ctx), dom_mask);\n}\n\n"
    s := s ++ "QZ_ABI_EXPORT uint32_t qz_num_domains(const void*) {\n"
    s := s ++ s!"  return {m.domains.size}U;\n}\n"
    s := s ++ "QZ_ABI_EXPORT const qz_domain_desc_t* qz_domain_info(const void*, uint32_t idx) {\n"
    if m.domains.size > 0 then
      s := s ++ s!"  return (idx < {m.domains.size}U) ? &kDomains[idx] : nullptr;\n}\n"
    else
      s := s ++ "  (void)idx;\n  return nullptr;\n}\n"
    s := s ++ s!"QZ_ABI_EXPORT uint32_t qz_num_signals(const void*) \{ return {nTot}U; }\n"
    s := s ++ "QZ_ABI_EXPORT const qz_signal_desc_t* qz_signal_info(const void*, uint32_t idx) {\n"
    if nTot > 0 then
      s := s ++ s!"  return (idx < {nTot}U) ? &kSignals[idx] : nullptr;\n}\n"
    else
      s := s ++ "  (void)idx;\n  return nullptr;\n}\n"
    s := s ++ "QZ_ABI_EXPORT int32_t qz_find_signal(const void*, const char* name) {\n"
    if nTot > 0 then
      s := s ++ s!"  if (!name) return -1;\n  for (uint32_t i = 0; i < {nTot}U; ++i) \{\n"
      s := s ++ "    if (std::strcmp(kSignals[i].name, name) == 0) return (int32_t)i;\n  }\n"
      s := s ++ "  return -1;\n}\n\n"
    else
      s := s ++ "  (void)name;\n  return -1;\n}\n\n"
    let emitSetCase (cid w : Nat) (fld : String) (isX : Bool) : String :=
      match cfg.policy, isX with
      | .bitInt23, false =>
        s!"    case {cid}U: c->st.{fld} = qz::u_from_limbs<{w}>(src); break;\n"
      | .bitInt23, true => ""
      | .bits4X, false =>
        s!"    case {cid}U: c->st.{fld} = qz::Bits4<{w}>::known(" ++
        s!"qz::u_from_limbs<{w}>(src)); break;\n"
      | .bits4X, true =>
        s!"    case {cid}U: c->st.{fld}.x = qz::u_from_limbs<{w}>(src);\n" ++
        s!"      c->st.{fld} = c->st.{fld}.canon(); break;\n"
    let emitFieldSetter (fnName : String) (isX : Bool) : String := Id.run do
      let mut g := s!"QZ_ABI_EXPORT void {fnName}("
      g := g ++ "void* ctx, uint32_t sig_id, const uint64_t* src) {\n"
      g := g ++ "  auto* c = static_cast<QzModelCtx*>(ctx);\n"
      g := g ++ "  (void)c; (void)src;\n  switch (sig_id) {\n"
      for i in [:nIn] do
        let p := m.inPorts[i]!
        if p.width > 0 then g := g ++ emitSetCase i p.width s!"in_{i}" isX
      for i in [:nReg] do
        let r := m.regs[i]!
        if r.width > 0 then g := g ++ emitSetCase (nIn + i) r.width s!"r_{i}" isX
      g := g ++ "    default: break;\n  }\n}\n\n"
      return g
    s := s ++ "QZ_ABI_EXPORT void qz_get_bits("
    s := s ++ "const void* ctx, uint32_t sig_id, uint64_t* dst) {\n"
    s := s ++ "  qz_get_bits_core(static_cast<const QzModelCtx*>(ctx), sig_id, dst);\n}\n\n"
    s := s ++ emitFieldSetter "qz_set_bits" false
    let is4s : Nat := match cfg.policy with | .bitInt23 => 0 | .bits4X => 1
    s := s ++ s!"QZ_ABI_EXPORT int qz_is_4state(const void*) \{ return {is4s}; }\n"
    s := s ++ "QZ_ABI_EXPORT void qz_get_xmask("
    s := s ++ "const void* ctx, uint32_t sig_id, uint64_t* dst) {\n"
    s := s ++ "  qz_get_xmask_core(static_cast<const QzModelCtx*>(ctx), sig_id, dst);\n}\n\n"
    s := s ++ emitFieldSetter "qz_set_xmask" true
    -- Batch cycle runners: refreshes comb inside loop iff sequential blackboxes read outputs
    s := s ++ "QZ_ABI_EXPORT void qz_run_cycles_mask("
    s := s ++ "void* ctx, uint64_t dom_mask, uint64_t n_cycles) {\n"
    s := s ++ "  qz_run_cycles_mask_core(static_cast<QzModelCtx*>(ctx), dom_mask, n_cycles);\n}\n\n"
    s := s ++ "QZ_ABI_EXPORT void qz_run_cycles(void* ctx, uint32_t dom_id, uint64_t n_cycles) {\n"
    s := s ++ "  uint64_t mask = (dom_id < 64U) ? (UINT64_C(1) << dom_id) : 0U;\n"
    s := s ++ "  qz_run_cycles_mask_core(static_cast<QzModelCtx*>(ctx), mask, n_cycles);\n}\n\n"
    s := s ++ "QZ_ABI_EXPORT void qz_register_blackbox("
    s := s ++ "void* ctx, uint32_t bb_id, qz_bb_fn_t cb, void* user) {\n"
    s := s ++ "  auto* c = static_cast<QzModelCtx*>(ctx);\n"
    if m.blackboxes.size > 0 then
      s := s ++ s!"  if (bb_id < {m.blackboxes.size}U) c->bbs[bb_id] = \{cb, user};\n}\n"
    else
      s := s ++ "  (void)c; (void)bb_id; (void)cb; (void)user;\n}\n"
    s := s ++ "QZ_ABI_EXPORT void qz_add_clock("
    s := s ++ "void* ctx, uint32_t d, uint64_t hp, int64_t ph) {\n"
    if m.domains.size > 0 then
      s := s ++ s!"  bool neg = (d < {m.domains.size}U) && (kDomains[d].edge == 1U);\n"
    else
      s := s ++ "  bool neg = false;\n"
    s := s ++ "  static_cast<QzModelCtx*>(ctx)->sched.add_clock(d, hp, ph, neg);\n}\n"
    s := s ++ "QZ_ABI_EXPORT void qz_clear_clocks(void* ctx) { "
    s := s ++ "static_cast<QzModelCtx*>(ctx)->sched.clear(); }\n"
    s := s ++ "QZ_ABI_EXPORT uint64_t qz_get_time_fs(const void* ctx) {\n"
    s := s ++ "  return static_cast<const QzModelCtx*>(ctx)->st.time_fs;\n}\n"
    s := s ++ "QZ_ABI_EXPORT void qz_set_time_fs(void* ctx, uint64_t t_fs) {\n"
    s := s ++ "  auto* c = static_cast<QzModelCtx*>(ctx);\n"
    s := s ++ "  c->st.time_fs = t_fs; c->sched.now_fs = t_fs;\n}\n"
    s := s ++ "QZ_ABI_EXPORT void qz_step_until_fs("
    s := s ++ "void* ctx, uint64_t target, qz_analog_cb_t cb, void* u) {\n"
    s := s ++ "  auto* c = static_cast<QzModelCtx*>(ctx);\n"
    s := s ++ "  c->sched.now_fs = c->st.time_fs;\n"
    s := s ++ "  c->sched.step_until(target, ctx, cb, u,\n"
    s := s ++ "    [&](uint64_t mask) {\n"
    s := s ++ "      c->st.time_fs = c->sched.now_fs;\n"
    s := s ++ "      qz_tick_domains_mask_core(c, mask);\n    },\n"
    s := s ++ "    [&]() { c->st.time_fs = c->sched.now_fs; qz_eval_comb_impl(c); });\n"
    s := s ++ "  c->st.time_fs = c->sched.now_fs;\n}\n"
    s := s ++ "QZ_ABI_EXPORT void qz_set_cdc_fuzz("
    s := s ++ "void* ctx, uint64_t seed, uint64_t ap, uint32_t ppm) {\n"
    s := s ++ "  static_cast<QzModelCtx*>(ctx)->cdc_fuzz.configure(seed, ap, ppm);\n}\n"
    let modEsc := escapeCppString m.name
    let is4sBool := if cfg.policy == .bits4X then "true" else "false"
    s := s ++ "QZ_ABI_EXPORT int qz_vcd_open(void* ctx, const char* path) {\n"
    s := s ++ "  auto* c = static_cast<QzModelCtx*>(ctx);\n"
    s := s ++ s!"  return c->vcd.open(path, \"{modEsc}\", kSignals, {nTot}U);\n}\n"
    s := s ++ "QZ_ABI_EXPORT void qz_vcd_dump(void* ctx, uint64_t t_fs) {\n"
    s := s ++ "  auto* c = static_cast<QzModelCtx*>(ctx);\n"
    s := s ++ s!"  c->vcd.dump(t_fs, kSignals, {nTot}U, {is4sBool},\n"
    s := s ++ "    [&](uint32_t id, uint64_t* dst) { qz_get_bits_core(c, id, dst); },\n"
    s := s ++ "    [&](uint32_t id, uint64_t* dst) { qz_get_xmask_core(c, id, dst); });\n}\n"
    s := s ++ "QZ_ABI_EXPORT void qz_vcd_close(void* ctx) { "
    s := s ++ "static_cast<QzModelCtx*>(ctx)->vcd.close(); }\n\n"
    s := s ++ "}  // extern \"C\"\n"
    return s

/-! ## 5. Top-Level Emitter (`emitCppSim`, with Split-TU Support) -/

/-- Emit a complete C++23 simulator bundle for `m` under `cfg`. Automatically splits
`eval_comb` and per-domain evaluation into separate `.cpp` TUs when
`m.stmts.size > cfg.splitTuThreshold` (`4,000` by default). -/
def emitCppSim {In Reg Out : List Nat} (m : SimModule In Reg Out)
    (cfg : EmitConfig := {}) : CppSimBundle :=
  Id.run do
    let modId := sanitizeCppIdent m.name
    let hdrName := s!"{modId}_sim.hpp"
    let hdrCode := emitHeader m cfg
    let widths := computeSlotWidths m
    let cones := m.computeCones
    let combCode := emitEvalCombFn m cfg widths cones
    let rstCode := emitAsyncResetFn m cfg widths
    let cdcCode := emitCdcWiresFn m cfg widths
    let abiCode := emitAbiBody m cfg
    let inc := s!"#include \"{hdrName}\"\n\n"
    if m.stmts.size <= cfg.splitTuThreshold then
      let mut body := inc ++ combCode ++ rstCode ++ cdcCode
      for d in m.domains do
        body := body ++ emitDomainNextFn m cfg widths cones d
      body := body ++ abiCode
      return {
        headerName := hdrName
        headerCode := hdrCode
        mainName := s!"{modId}_sim.cpp"
        mainCode := body
        extraTUs := #[]
      }
    else
      let mut extras : Array (String × String) := #[]
      extras := extras.push (s!"{modId}_comb.cpp", inc ++ combCode ++ rstCode ++ cdcCode)
      for d in m.domains do
        let dCode := emitDomainNextFn m cfg widths cones d
        extras := extras.push (s!"{modId}_dom_{d.id}.cpp", inc ++ dCode)
      return {
        headerName := hdrName
        headerCode := hdrCode
        mainName := s!"{modId}_abi.cpp"
        mainCode := inc ++ abiCode
        extraTUs := extras
      }

end

end LeanQbe.T.Examples.Quartz.Sim
