module

public import KrakenASL.Step

/-!
# Running the translated spec on test cases

`lake exe kraken_asl_run` reads test cases from standard input, one per line, runs each through the
Lean translation of Arm's ASL from `St.init` with the test's registers and memory, and prints the
outcome in the format the `aslref` harness of `translate/difftest.py` prints, so that the two can
be compared line by line. A test line is

  `<id> <function> <word> <pc> <sp_el0> <nzcv> <membase> <memhex> <features> <impdefs> <x0> ... <x30> <sysregs>`

A function written `step:<class>` runs the word through `KrakenASL.step` (the trusted step glue:
the word checked against the class's encodings, the class run, the PC advanced unless the
instruction branched) instead of calling the class function directly.

with hexadecimal numbers (no prefix); `memhex` gives the memory window's bytes in address order;
`features` is a comma-separated list of the features `IsFeatureImplemented` reports; `impdefs` is a
`;`-separated list of `<kind>=<key>=<value>` (kind `I`, `B` or `b` for `ImpDefInt`, `ImpDefBool`
and `ImpDefBit`; spaces in the key written `_`); `sysregs` is a `,`-separated list of
`<register>=<value>` setting system registers from their `St.init` value (zero), or `-` for none.
`ARBITRARY` takes `aslref`'s choices: zero for a bitvector, the lowest allowed value for an
integer, the first label for an enumeration.
-/

open KrakenASL KrakenASL.Spec

def hexNat (s : String) : Nat :=
  s.foldl (fun n c => n * 16 + (if c.isDigit then c.toNat - '0'.toNat
    else c.toLower.toNat - 'a'.toNat + 10)) 0

def hexBits (b : Asl.Bits) : String :=
  let digits := (b.w + 3) / 4
  let s := String.ofList (Nat.toDigits 16 b.v.toNat)
  "0x" ++ String.ofList (List.replicate (digits - s.length) '0') ++ s

def memBytes (m : Asl.Mem) (base : Nat) (n : Nat) : Asl.Bits :=
  -- The window as one bitvector, byte `i` at bits `[8i +: 8]`.
  let v := (List.range n).foldr (fun i acc =>
    acc * 256 + ((m.get? (BitVec.ofNat 64 (base + i))).map UInt8.toNat).getD 0) 0
  ⟨8 * n, BitVec.ofNat (8 * n) v⟩

/-- A value no bounded `integer{...}` contains, so that `ARBITRARY : integer{...}` takes its lowest
allowed value, as `aslref` does. -/
def pickInt : Int := -(2 ^ 100)

/-- The system registers a test line may set (`SYSREGS` in `translate/difftest.py`), by name
without the leading `_`. -/
def sysregs : List (String × (St → Nat → St)) := [
  ("BRBCR_EL1", fun s v => { s with «_BRBCR_EL1» := BitVec.ofNat _ v }),
  ("BRBCR_EL2", fun s v => { s with «_BRBCR_EL2» := BitVec.ofNat _ v }),
  ("BRBFCR_EL1", fun s v => { s with «_BRBFCR_EL1» := BitVec.ofNat _ v }),
  ("CPACR_EL1", fun s v => { s with «_CPACR_EL1» := BitVec.ofNat _ v }),
  ("CPTR_EL2", fun s v => { s with «_CPTR_EL2» := BitVec.ofNat _ v }),
  ("CPTR_EL3", fun s v => { s with «_CPTR_EL3» := BitVec.ofNat _ v }),
  ("DBGPRCR_EL1", fun s v => { s with «_DBGPRCR_EL1» := BitVec.ofNat _ v }),
  ("GCSCRE0_EL1", fun s v => { s with «_GCSCRE0_EL1» := BitVec.ofNat _ v }),
  ("GCSCR_EL1", fun s v => { s with «_GCSCR_EL1» := BitVec.ofNat _ v }),
  ("GCSCR_EL2", fun s v => { s with «_GCSCR_EL2» := BitVec.ofNat _ v }),
  ("GCSCR_EL3", fun s v => { s with «_GCSCR_EL3» := BitVec.ofNat _ v }),
  ("GCSPR_EL0", fun s v => { s with «_GCSPR_EL0» := BitVec.ofNat _ v }),
  ("HCRX_EL2", fun s v => { s with «_HCRX_EL2» := BitVec.ofNat _ v }),
  ("HCR_EL2", fun s v => { s with «_HCR_EL2» := BitVec.ofNat _ v }),
  ("MDCR_EL2", fun s v => { s with «_MDCR_EL2» := BitVec.ofNat _ v }),
  ("MDCR_EL3", fun s v => { s with «_MDCR_EL3» := BitVec.ofNat _ v }),
  ("OSDLR_EL1", fun s v => { s with «_OSDLR_EL1» := BitVec.ofNat _ v }),
  ("OSLSR_EL1", fun s v => { s with «_OSLSR_EL1» := BitVec.ofNat _ v }),
  ("PMBLIMITR_EL1", fun s v => { s with «_PMBLIMITR_EL1» := BitVec.ofNat _ v }),
  ("PMBSR_EL1", fun s v => { s with «_PMBSR_EL1» := BitVec.ofNat _ v }),
  ("PMBSR_EL2", fun s v => { s with «_PMBSR_EL2» := BitVec.ofNat _ v }),
  ("PMBSR_EL3", fun s v => { s with «_PMBSR_EL3» := BitVec.ofNat _ v }),
  ("PMSCR_EL1", fun s v => { s with «_PMSCR_EL1» := BitVec.ofNat _ v }),
  ("PMSCR_EL2", fun s v => { s with «_PMSCR_EL2» := BitVec.ofNat _ v }),
  ("SCR_EL3", fun s v => { s with «_SCR_EL3» := BitVec.ofNat _ v }),
  ("SCTLR2_EL1", fun s v => { s with «_SCTLR2_EL1» := BitVec.ofNat _ v }),
  ("SCTLR2_EL2", fun s v => { s with «_SCTLR2_EL2» := BitVec.ofNat _ v }),
  ("SCTLR2_EL3", fun s v => { s with «_SCTLR2_EL3» := BitVec.ofNat _ v }),
  ("SCTLR_EL1", fun s v => { s with «_SCTLR_EL1» := BitVec.ofNat _ v }),
  ("SCTLR_EL2", fun s v => { s with «_SCTLR_EL2» := BitVec.ofNat _ v }),
  ("SCTLR_EL3", fun s v => { s with «_SCTLR_EL3» := BitVec.ofNat _ v }),
  ("SMCR_EL1", fun s v => { s with «_SMCR_EL1» := BitVec.ofNat _ v }),
  ("SMCR_EL2", fun s v => { s with «_SMCR_EL2» := BitVec.ofNat _ v }),
  ("SMCR_EL3", fun s v => { s with «_SMCR_EL3» := BitVec.ofNat _ v }),
  ("TCR_EL1", fun s v => { s with «_TCR_EL1» := BitVec.ofNat _ v }),
  ("TCR_EL2", fun s v => { s with «_TCR_EL2» := BitVec.ofNat _ v }),
  ("TCR_EL3", fun s v => { s with «_TCR_EL3» := BitVec.ofNat _ v }),
  ("ZCR_EL1", fun s v => { s with «_ZCR_EL1» := BitVec.ofNat _ v }),
  ("ZCR_EL2", fun s v => { s with «_ZCR_EL2» := BitVec.ofNat _ v }),
  ("ZCR_EL3", fun s v => { s with «_ZCR_EL3» := BitVec.ofNat _ v }),
  ("DBGOSDLR", fun s v => { s with «_DBGOSDLR» := BitVec.ofNat _ v }),
  ("DBGPRCR", fun s v => { s with «_DBGPRCR» := BitVec.ofNat _ v }),
  ("EDSCR", fun s v => { s with «_EDSCR» := BitVec.ofNat _ v }),
  ("HCR", fun s v => { s with «_HCR» := BitVec.ofNat _ v }),
  ("HCR2", fun s v => { s with «_HCR2» := BitVec.ofNat _ v }),
  ("HSCTLR", fun s v => { s with «_HSCTLR» := BitVec.ofNat _ v }),
  ("SCR", fun s v => { s with «_SCR» := BitVec.ofNat _ v }),
  ("SCTLR", fun s v => { s with «_SCTLR» := BitVec.ofNat _ v })]

/-- `s` with the system registers of a test line's `sysregs` field (`NAME=hex,...`, or `-`), or
the first name `sysregs` does not know. -/
def setSysregs (s : St) (field : String) : Except String St :=
  ((field.splitOn ",").filter (· ∉ ["", "-"])).foldlM (fun s e => do
    let (name, v) := match e.splitOn "=" with
      | [n, v] => (n, v)
      | _ => (e, "")
    let some set := sysregs.lookup name | throw name
    return set s (hexNat v)) s

def runTest (line : String) : String := Id.run do
  let ws := (line.splitOn " ").filter (· ≠ "")
  let get (i : Nat) := hexNat (ws.getD i "0")
  let fn := ws.getD 1 ""
  let some f := (if fn.startsWith "step:" then
      (Cls.all.find? (·.name == (fn.drop 5).toString)).map fun c =>
        fun (w : Asl.Bits) => KrakenASL.step ⟨c, w.v.setWidth 32⟩
    else instrTable.lookup fn) | return s!"{ws.getD 0 "?"} unknown function"
  let base := get 6
  let memhex := ws.getD 7 ""
  let nmem := memhex.length / 2
  let mem : Asl.Mem := (List.range nmem).foldl (fun m i =>
    m.insert (BitVec.ofNat 64 (base + i)) (UInt8.ofNat (hexNat ((memhex.drop (2 * i)).take 2).toString))) ∅
  let nzcv := get 5
  let feats := (ws.getD 8 "").splitOn ","
  let impdefs := ((ws.getD 9 "").splitOn ";").filterMap fun e =>
    match e.splitOn "=" with
    | [k, key, v] => some (k, key.replace "_" " ", v)
    | _ => none
  let impdef (k key : String) : Option String :=
    (impdefs.find? fun (k', key', _) => k' = k ∧ key' = key).map (·.2.2)
  let s0 : St := { St.init with
    oracle_IsFeatureImplemented := fun f => ((toString (repr f)).splitOn ".").getLast! ∈ feats,
    oracle_ImpDefInt := fun key => ((impdef "I" key).bind String.toInt?).getD 0,
    oracle_ImpDefBool := fun key => impdef "B" key == some "1",
    oracle_ImpDefBit := fun key => Asl.Bits.lit 1 (if impdef "b" key == some "1" then 1 else 0),
    _R := fun i => Asl.Bits.lit 64 (get (10 + i.toNat)),
    _PC := Asl.Bits.lit 64 (get 3),
    _SP_EL0 := Asl.Bits.lit 64 (get 4),
    PSTATE := { St.init.PSTATE with
      N := Asl.Bits.lit 1 (nzcv / 8 % 2), Z := Asl.Bits.lit 1 (nzcv / 4 % 2),
      C := Asl.Bits.lit 1 (nzcv / 2 % 2), V := Asl.Bits.lit 1 (nzcv % 2) },
    mem := mem }
  let .ok s0 := setSysregs s0 (ws.getD 41 "") | return s!"{ws.getD 0 "?"} unknown register"
  let res := ((f (Asl.Bits.lit 32 (get 2))).run s0).eval (fun _ => 0) pickInt
  let (status, s) := match res with
    | .ok (.ok ((), s)) => ("ok", some s)
    | .ok (.error (Exn.KrakenException e, s)) => (s!"exception {repr e.exc.exceptype}", some s)
    | .ok (.error (_, s)) => ("other exception", some s)
    | .error m => (s!"failure #{m.replace " " "_"}", none)
  match s with
  | none => return s!"{ws.getD 0 "?"} {status}"
  | some s =>
    let regs := (List.range 31).map fun i => hexBits (s._R (Int.ofNat i))
    let nzcvOut := Asl.Bits.concat (Asl.Bits.concat (Asl.Bits.concat s.PSTATE.N s.PSTATE.Z) s.PSTATE.C) s.PSTATE.V
    return String.intercalate " " ([ws.getD 0 "?", status] ++ regs ++
      [hexBits s._SP_EL0, hexBits nzcvOut, hexBits s._PC, hexBits (memBytes s.mem base nmem)])

public def main : IO Unit := do
  let stdin ← IO.getStdin
  repeat
    let line ← stdin.getLine
    if line.isEmpty then break
    IO.println (runTest (String.ofList (line.toList.filter (· ≠ '\n'))))
