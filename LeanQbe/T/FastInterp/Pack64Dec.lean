/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.Pack64

/-!
# Per-Opcode Decode Projection Lemmas for `Pack64` (`0..126`, `128..130`, `136..142`, `255`)

Declaratively generates all `143` O(1) per-opcode decode projection theorems (`dec_op*`,
`dec_op*_align`, `dec_op*_bound`, `decodeWord_{cold,limb,natDiv,stdKernel}_{bound,ins}`) plus
`decodeBaseWord_of_decodeWord` and `decodeBaseWord_tgt_align`.
-/

set_option autoImplicit false

namespace LeanQbe.T.FastInterp

private theorem decC_map_bound {consts : ByteArray} {idx : UInt8} {f : UInt64 → Instr} {ins : Instr}
    (h : (decC consts idx).map f = some ins) : idx.toNat * 8 + 8 ≤ consts.size := by
  cases hc : decC consts idx with
  | none => rw [hc] at h; cases h
  | some _ => exact (decC_eq_some hc).1

private theorem decC_map_eq {consts : ByteArray} {idx : UInt8} {f : UInt64 → Instr} {ins : Instr}
    (h : (decC consts idx).map f = some ins) :
    ins = f (consts.ugetUInt64LE (idx.toUSize * 8) (pack_u8_mul8_le (decC_map_bound h))) := by
  cases hc : decC consts idx with
  | none => rw [hc] at h; cases h
  | some _ => rw [hc] at h; cases h; exact congrArg f (decC_eq_some hc).2.symm

private theorem decC16_map_bound {consts : ByteArray} {idx : UInt16} {f : UInt64 → Instr}
    {ins : Instr} (h : (decC16 consts idx).map f = some ins) :
    idx.toNat * 8 + 8 ≤ consts.size := by
  cases hc : decC16 consts idx with
  | none => rw [hc] at h; cases h
  | some _ => exact (decC16_eq_some hc).1

private theorem decC16_map_eq {consts : ByteArray} {idx : UInt16} {f : UInt64 → Instr}
    {ins : Instr} (h : (decC16 consts idx).map f = some ins) :
    ins = f (consts.ugetUInt64LE (idx.toUSize * 8) (pack_u16_mul8_le (decC16_map_bound h))) := by
  cases hc : decC16 consts idx with
  | none => rw [hc] at h; cases h
  | some _ => rw [hc] at h; cases h; exact congrArg f (decC16_eq_some hc).2.symm

private theorem decTgt_align {imm32 : UInt32} {f : UInt32 → Instr} {ins : Instr}
    (h : decTgt imm32 f = some ins) : (imm32 &&& 7) = 0 := by
  unfold decTgt at h; split at h
  · next heq => exact beq_iff_eq.mp heq
  · cases h

private theorem decTgt_eq {imm32 : UInt32} {f : UInt32 → Instr} {ins : Instr}
    (h : decTgt imm32 f = some ins) : ins = f (imm32 >>> 3) := by
  unfold decTgt at h; split at h <;> cases h; rfl

public theorem decCTgt_align {consts : ByteArray} {idx : UInt8} {imm32 : UInt32}
    {f : UInt64 → UInt32 → Instr} {ins : Instr}
    (h : decCTgt consts idx imm32 f = some ins) : (imm32 &&& 7) = 0 := by
  unfold decCTgt at h; split at h
  · next heq => exact beq_iff_eq.mp heq
  · cases h

public theorem decCTgt_bound {consts : ByteArray} {idx : UInt8} {imm32 : UInt32}
    {f : UInt64 → UInt32 → Instr} {ins : Instr}
    (h : decCTgt consts idx imm32 f = some ins) : idx.toNat * 8 + 8 ≤ consts.size := by
  unfold decCTgt at h; split at h
  · exact decC_map_bound h
  · cases h

public theorem decCTgt_eq {consts : ByteArray} {idx : UInt8} {imm32 : UInt32}
    {f : UInt64 → UInt32 → Instr} {ins : Instr}
    (h : decCTgt consts idx imm32 f = some ins) :
    ins = f (consts.ugetUInt64LE (idx.toUSize * 8) (pack_u8_mul8_le (decCTgt_bound h)))
      (imm32 >>> 3) := by
  unfold decCTgt at h; split at h
  · exact decC_map_eq h
  · cases h

/-! ## Single Declarative Generator (`dec!`) -/

private meta def substField (stx : Lean.Syntax)
  (cTerm? : Option (Lean.TSyntax `term) := none) : Lean.MacroM Lean.Syntax := do
  match stx with
  | .node info kind args => return .node info kind (← args.mapM (substField · cTerm?))
  | .ident _ _ nm _ =>
    let w := Lean.mkIdent `words
    let o := Lean.mkIdent `off
    let ho := Lean.mkIdent `hoff
    let hz := Lean.mkIdent `hsz
    match nm with
    | `s1 => `(ps1 $w $o $ho $hz) | `s2 => `(ps2 $w $o $ho $hz) | `s3 => `(ps3 $w $o $ho $hz)
    | `s4 => `(ps4 $w $o $ho $hz) | `s5 => `(ps5 $w $o $ho $hz) | `b2 => `(pb2 $w $o $ho $hz)
    | `b3 => `(pb3 $w $o $ho $hz) | `b4 => `(pb4 $w $o $ho $hz) | `imm => `(pimm $w $o $ho $hz)
    | `imm.toUInt64 => `((pimm $w $o $ho $hz).toUInt64) | `b2.toUInt64 =>
      `((pb2 $w $o $ho $hz).toUInt64)
    | `c => match cTerm? with | some ct => pure ct.raw | none => pure stx
    | _ => pure stx
  | _ => pure stx

private meta def mkDecThm (name : Lean.Ident) (op ty prf : Lean.TSyntax `term) : Lean.MacroM
  (Lean.TSyntax `command) := do
  let w := Lean.mkIdent `words; let cs := Lean.mkIdent `consts; let cl := Lean.mkIdent `cold
  let o := Lean.mkIdent `off; let ho := Lean.mkIdent `hoff; let hz := Lean.mkIdent `hsz
  let i := Lean.mkIdent `ins; let hp := Lean.mkIdent `hop; let hd := Lean.mkIdent `hdec
  `(public theorem $name {$w $cs : ByteArray} {$cl : Array Instr}
      {$o : USize} {$ho : ($o).toNat + 8 ≤ ($w).size} {$hz : ($w).size < packWordsLimit}
      {$i : Instr} ($hp : pb0 $w $ho = $op) ($hd : decodeWord $w $cs $cl $o $ho $hz =
        some $i) : $ty := $prf)

local macro "dec!" k:ident n:term:max rhs:term : command => do
  let w := Lean.mkIdent `words; let cs := Lean.mkIdent `consts; let cl := Lean.mkIdent `cold
  let o := Lean.mkIdent `off; let ho := Lean.mkIdent `hoff; let hz := Lean.mkIdent `hsz
  let i := Lean.mkIdent `ins; let hp := Lean.mkIdent `hop; let hd := Lean.mkIdent `hdec
  let prf ← `(by
    have hd_ := $hd; have ho_ := $hp; unfold decodeWord at hd_; rw [ho_] at hd_
    first
      | exact Option.some.inj (by rw [← hd_]; rfl)
      | exact decTgt_eq hd_ | exact decTgt_align hd_
      | exact decCTgt_eq hd_ | exact decCTgt_bound hd_ | exact decCTgt_align hd_
      | exact decC_map_eq hd_ | exact decC_map_bound hd_)
  let kStr := k.getId.toString
  if kStr == "cold" || kStr == "limb" || kStr == "natDiv" || kStr == "stdKernel" then
    let bnd := Lean.mkIdent (.mkSimple s!"decodeWord_{kStr}_bound")
    let insThm := Lean.mkIdent (.mkSimple s!"decodeWord_{kStr}_ins")
    return ⟨Lean.mkNullNode #[
      ← mkDecThm bnd n (← `((pimm $w $o $ho $hz).toNat < ($cl).size)) (← `(($rhs $hp $hd).1)),
      ← mkDecThm insThm n (← `(($cl)[(pimm $w $o $ho $hz).toNat]'($bnd $hp $hd) =
        $i)) (← `(($rhs $hp $hd).2))]⟩
  if kStr == "cmps" then
    let mut cmds : Array (Lean.TSyntax `command) := #[]
    for (opN, cc) in #[(100, 0), (111, 1), (110, 2), (106, 3), (105, 4), (104, 5)] do
      let opS := Lean.Syntax.mkNatLit opN; let ccS := Lean.Syntax.mkNatLit cc
      cmds := cmds.push (← mkDecThm (Lean.mkIdent (.mkSimple s!"dec_op{opN}")) opS
        (← `($i = Instr.cmp $ccS (ps1 $w $o $ho $hz) (ps2 $w $o $ho $hz) (ps3 $w $o $ho $hz) (pb4 $w
          $o $ho $hz))) prf)
    for (opN, cc) in #[(90, 0), (94, 1), (78, 2), (74, 5), (123, 6), (126, 9)] do
      let opS := Lean.Syntax.mkNatLit opN; let ccS := Lean.Syntax.mkNatLit cc
      cmds := cmds.push (← mkDecThm (Lean.mkIdent (.mkSimple s!"dec_op{opN}")) opS
        (← `($i = Instr.cmpI $ccS (ps1 $w $o $ho $hz) (ps2 $w $o $ho $hz) (pimm $w $o $ho
          $hz).toUInt64 (pb3 $w $o $ho $hz))) prf)
    return ⟨Lean.mkNullNode cmds⟩
  let numStr := n.raw.isNatLit?.getD 0
  let aln := Lean.mkIdent (.mkSimple s!"dec_op{numStr}_align")
  let bnd := Lean.mkIdent (.mkSimple s!"dec_op{numStr}_bound")
  let thm := Lean.mkIdent (.mkSimple s!"dec_op{numStr}")
  let mut cmds : Array (Lean.TSyntax `command) := #[]
  if kStr == "tgt" || kStr == "c8tgt" then
    cmds := cmds.push (← mkDecThm aln n (← `((pimm $w $o $ho $hz &&& 7) = 0)) prf)
  match kStr with
  | "op" | "tgt" =>
    let rhs' : Lean.TSyntax `term := ⟨← substField rhs.raw⟩
    cmds := cmds.push (← mkDecThm thm n (← `($i = $rhs')) prf)
  | "c8tgt" | "c8" =>
    let pb := if kStr == "c8tgt" then Lean.mkIdent `pb2 else Lean.mkIdent `pb3
    cmds := cmds.push (← mkDecThm bnd n (← `(($pb $w $o $ho $hz).toNat * 8 + 8 ≤ ($cs).size)) prf)
    let cT ← `(($cs).ugetUInt64LE (($pb $w $o $ho $hz).toUSize * 8) (pack_u8_mul8_le ($bnd $hp
      $hd)))
    let rhs' : Lean.TSyntax `term := ⟨← substField rhs.raw (some cT)⟩
    cmds := cmds.push (← mkDecThm thm n (← `($i = $rhs')) prf)
  | "c16" =>
    let cVar := Lean.mkIdent `c
    let rhsFn : Lean.TSyntax `term := ⟨← substField rhs.raw (some cVar)⟩
    let cT ← `(($cs).ugetUInt64LE ((pimm $w $o $ho $hz).toUInt16.toUSize * 8) (pack_u16_mul8_le
      ($bnd $hp $hd)))
    let rhs' : Lean.TSyntax `term := ⟨← substField rhs.raw (some cT)⟩
    let pBnd ← `(by
      have hd_ := $hd; have ho_ := $hp; unfold decodeWord at hd_; rw [ho_] at hd_
      change Option.map (fun $cVar => $rhsFn) (decC16 $cs (pimm $w $o $ho $hz).toUInt16) =
        some $i at hd_
      exact decC16_map_bound hd_)
    let pEq ← `(by
      have hd_ := $hd; have ho_ := $hp; unfold decodeWord at hd_; rw [ho_] at hd_
      change Option.map (fun $cVar => $rhsFn) (decC16 $cs (pimm $w $o $ho $hz).toUInt16) =
        some $i at hd_
      exact decC16_map_eq hd_)
    cmds := cmds.push (← mkDecThm bnd n (← `((pimm $w $o $ho $hz).toUInt16.toNat * 8 + 8 ≤
      ($cs).size)) pBnd)
    cmds := cmds.push (← mkDecThm thm n (← `($i = $rhs')) pEq)
  | _ => Lean.Macro.throwUnsupported
  return ⟨Lean.mkNullNode cmds⟩

/-! ## Cold, Macro-Kernel, & Per-Opcode Decode Projections (`141` theorems) -/

dec! cold      255             decodeWord_cold_eq
dec! stdKernel stdKernelOpcode decodeWord_stdKernel_eq
dec! cmps      0               0

dec! tgt   0   (Instr.jult s1 s2 (imm >>> 3))
dec! tgt   1   (Instr.jeqI s1 b2.toUInt64 (imm >>> 3))
dec! tgt   3   (Instr.juge s1 s2 (imm >>> 3))
dec! op    4   (Instr.ld4x s1 s2 s3 imm.toUInt64 0xffffffff)
dec! op    6   (Instr.st4 s1 s2)
dec! op    9   (Instr.addM s1 s2 s3 0xffffffffffffffff)
dec! op    10  (Instr.movI s1 imm.toUInt64)
dec! op    11  (Instr.addI s1 s2 imm.toUInt64 0xffffffffffffffff)
dec! op    12  (Instr.lshrI s1 s2 b3)
dec! tgt   13  (Instr.jnz s1 (imm >>> 3))
dec! op    16  (Instr.mov s1 s2)
dec! op    17  (Instr.addI s1 s2 imm.toUInt64 0xffffffff)
dec! op    18  (Instr.ld8d s1 s2 imm.toUInt64 0xffffffffffffffff)
dec! op    21  (Instr.shlI s1 s2 b3 0xffffffff)
dec! op    22  (Instr.st4x s1 s2 s3 imm.toUInt64)
dec! op    25  (Instr.ld4 s1 s2 0xffffffff)
dec! op    26  (Instr.andI s1 s2 imm.toUInt64)
dec! tgt   27  (Instr.jneI s1 b2.toUInt64 (imm >>> 3))
dec! op    28  (Instr.ld8 s1 s2 0xffffffffffffffff)
dec! op    29  (Instr.shlI s1 s2 b3 0xffffffffffffffff)
dec! op    31  (Instr.xorI s1 s2 imm.toUInt64)
dec! op    32  (Instr.or s1 s2 s3)
dec! c8tgt 34  (Instr.jneI s1 c (imm >>> 3))
dec! tgt   35  (Instr.jeq s1 s2 (imm >>> 3))
dec! op    37  (Instr.trunc s1 s2 0xffffffff)
dec! op    39  (Instr.subI s1 s2 imm.toUInt64 0xffffffffffffffff)
dec! op    41  (Instr.ld1 s1 s2 0xff)
dec! op    42  (Instr.st8 s1 s2)
dec! op    44  (Instr.xor s1 s2 s3)
dec! tgt   45  (Instr.jmp (imm >>> 3))
dec! tgt   46  (Instr.jne s1 s2 (imm >>> 3))
dec! op    47  (Instr.mulI s1 s2 imm.toUInt64 0xffffffff)
dec! op    48  (Instr.and s1 s2 s3)
dec! c8tgt 50  (Instr.jtst s1 c (imm >>> 3))
dec! op    51  (Instr.addM s1 s2 s3 0xffffffff)
dec! op    57  (Instr.mulI s1 s2 imm.toUInt64 0xffffffffffffffff)
dec! op    58  (Instr.subI s1 s2 imm.toUInt64 0xffffffff)
dec! tgt   61  (Instr.jtst s1 b2.toUInt64 (imm >>> 3))
dec! op    65  (Instr.subM s1 s2 s3 0xffffffffffffffff)
dec! op    66  (Instr.ld1x s1 s2 s3 imm.toUInt64 0xff)
dec! c8tgt 67  (Instr.jeqI s1 c (imm >>> 3))
dec! op    68  (Instr.ret s1)
dec! op    70  (Instr.call imm s1 s2)
dec! tgt   72  (Instr.jntst s1 b2.toUInt64 (imm >>> 3))
dec! op    75  (Instr.orI s1 s2 imm.toUInt64)
dec! op    77  (Instr.st1 s1 s2)
dec! op    80  (Instr.mulM s1 s2 s3 0xffffffffffffffff)
dec! op    81  (Instr.lshr s1 s2 s3 64)
dec! c16   82  (Instr.andI s1 s2 c)
dec! op    83  (Instr.shlM s1 s2 s3 64 0xffffffffffffffff)
dec! op    84  (Instr.subM s1 s2 s3 0xffffffff)
dec! op    85  (Instr.addc s1 s2 s3 s4 s5 64 0xffffffffffffffff)
dec! c8    86  (Instr.cmpI 5 s1 s2 c b4)
dec! c16   87  (Instr.movI s1 c)
dec! op    88  (Instr.cmpI 9 s1 s2 imm.toUInt64 56)
dec! op    89  (Instr.umulw s1 s2 s3 s4 64 0xffffffffffffffff)
dec! tgt   91  (Instr.jvge s1 s2 (imm >>> 3))
dec! c16   92  (Instr.orI s1 s2 c)
dec! op    93  (Instr.notM s1 s2 0xffffffffffffffff)
dec! op    95  (Instr.st8d s1 s2 imm.toUInt64)
dec! op    96  (Instr.trunc s1 s2 0xff)
dec! c8tgt 97  (Instr.jntst s1 c (imm >>> 3))
dec! tgt   98  (Instr.jslt8 s1 (imm >>> 3))
dec! c8    99  (Instr.cmpI 2 s1 s2 c b4)
dec! op    102 (Instr.st1x s1 s2 s3 imm.toUInt64)
dec! tgt   103 (Instr.incjlt s1 s2 (imm >>> 3))
dec! op    107 (Instr.subb s1 s2 s3 s4 s5 0xffffffffffffffff)
dec! tgt   112 (Instr.jvgt s1 s2 (imm >>> 3))
dec! tgt   113 (Instr.jsgt8 s1 (imm >>> 3))
dec! c16   114 (Instr.addI s1 s2 c 0xffffffffffffffff)
dec! c16   115 (Instr.mulI s1 s2 c 0xffffffffffffffff)
dec! c16   116 (Instr.subI s1 s2 c 0xffffffffffffffff)
dec! op    117 (Instr.sext s1 s2 b3 0xffffffffffffffff)
dec! op    118 (Instr.ashrI s1 s2 b3 b4 0xffffffffffffffff)
dec! op    119 (Instr.negM s1 s2 0xffffffffffffffff)
dec! op    120 (Instr.shlM s1 s2 s3 32 0xffffffff)
dec! op    121 (Instr.lshr s1 s2 s3 32)
dec! op    131
  (Instr.callTable (imm &&& 0xffff) s1 s2 s3 ((imm >>> 16) &&& 0xff).toUInt16 (imm >>> 24).toUInt16)
dec! op    132 (Instr.stackAddr s1 imm)
dec! op    136 (Instr.select s1 s2 s3 s4)
dec! op    137 (Instr.ld8x s1 s2 s3 imm.toUInt64 0xffffffffffffffff)
dec! op    138 (Instr.st8x s1 s2 s3 imm.toUInt64)
dec! op    139 (Instr.ld4d s1 s2 imm.toUInt64 0xffffffff)
dec! op    140 (Instr.st4d s1 s2 imm.toUInt64)
dec! op    141 (Instr.ld1d s1 s2 imm.toUInt64 0xff)
dec! op    142 (Instr.st1d s1 s2 imm.toUInt64)

/-! ## `SuperOpSpec.decodeBaseWord` Bridge Lemmas -/

public theorem decodeBaseWord_of_decodeWord {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {k : BaseKind} {ins : Instr} (hop : pb0 words hoff = k.opcode)
    (hdec : decodeWord words consts cold off hoff hsz = some ins)
    (hnc : k.usesConsts = false := by decide) :
    ins = decodeBaseWord k words off hoff hsz := by
  cases k <;> (dsimp only [BaseKind.opcode] at hop; first
    | exact absurd hnc (by decide)
    | exact dec_op0 hop hdec | exact dec_op1 hop hdec | exact dec_op3 hop hdec
    | exact dec_op4 hop hdec | exact dec_op6 hop hdec | exact dec_op9 hop hdec
    | exact dec_op10 hop hdec | exact dec_op11 hop hdec | exact dec_op12 hop hdec
    | exact dec_op13 hop hdec | exact dec_op16 hop hdec | exact dec_op17 hop hdec
    | exact dec_op18 hop hdec | exact dec_op21 hop hdec | exact dec_op22 hop hdec
    | exact dec_op25 hop hdec | exact dec_op26 hop hdec | exact dec_op27 hop hdec
    | exact dec_op28 hop hdec | exact dec_op29 hop hdec | exact dec_op32 hop hdec
    | exact dec_op39 hop hdec | exact dec_op41 hop hdec | exact dec_op42 hop hdec
    | exact dec_op45 hop hdec | exact dec_op46 hop hdec | exact dec_op61 hop hdec
    | exact dec_op66 hop hdec | exact dec_op72 hop hdec | exact dec_op74 hop hdec
    | exact dec_op75 hop hdec | exact dec_op77 hop hdec | exact dec_op78 hop hdec
    | exact dec_op88 hop hdec | exact dec_op90 hop hdec | exact dec_op94 hop hdec
    | exact dec_op100 hop hdec | exact dec_op104 hop hdec | exact dec_op105 hop hdec
    | exact dec_op107 hop hdec | exact dec_op110 hop hdec | exact dec_op113 hop hdec
    | exact dec_op136 hop hdec)

public theorem decodeBaseWord_tgt_align {words consts : ByteArray} {cold : Array Instr}
    {off : USize} {hoff : off.toNat + 8 ≤ words.size} {hsz : words.size < packWordsLimit}
    {k : BaseKind} {ins : Instr} (hop : pb0 words hoff = k.opcode)
    (hdec : decodeWord words consts cold off hoff hsz = some ins) (hbr : k.isFallthrough = false) :
    (simm words off hoff hsz &&& 7) = 0 := by
  cases k <;> (first | exact absurd hbr (by decide) | (dsimp only [BaseKind.opcode] at hop; first
    | exact dec_op0_align hop hdec | exact dec_op1_align hop hdec | exact dec_op3_align hop hdec
    | exact dec_op13_align hop hdec | exact dec_op27_align hop hdec
    | exact dec_op45_align hop hdec | exact dec_op46_align hop hdec
    | exact dec_op50_align hop hdec | exact dec_op61_align hop hdec
    | exact dec_op72_align hop hdec | exact dec_op113_align hop hdec))

end LeanQbe.T.FastInterp
