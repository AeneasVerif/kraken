module

public import LeanQbe.T.Amd64.Native.ByteSemDecode
public import LeanQbe.T.Amd64.Native.AbiClean

/-!
# x86-64 Constructive Operand & SIMD/AVX Decoder (`LeanQbe.T.Amd64.Native.ByteSemInterpVec`)

Shared constructive operand decoders, `DecodedX64Step`, and SIMD-0 SSE4.2 / SHA / AVX / AVX2
decoder (`decodeAvxBody`) with semantic-equivalence proof (`decodeAvxBody_of_xedMatches`), split
out of `ByteSemInterp.lean` to keep both modules well below the 2,500-LOC ceiling and eliminate
match-splitter `.olean` bloat (`<= std3`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Native

open Std
open Kraken (Labels)
open Kraken.X64
open LeanQbe.T
open LeanQbe.T.Amd64.AsmV2

/-! ## 1. Shared Constructive Decoder Definitions -/

/-- Decoded Kraken x86-64 step produced purely from `XedDecodedInst` (zero `Host`/`Labels`). -/
public structure DecodedX64Step where
  len : Nat
  instr : Instr
  jccRel? : Option Int64 := none
  deriving DecidableEq, Repr

@[expose] public def allRegs64 : List Reg64 :=
  [.rax, .rcx, .rdx, .rbx, .rsp, .rbp, .rsi, .rdi,
   .r8, .r9, .r10, .r11, .r12, .r13, .r14, .r15]

@[expose] public def decodeReg64? (nm : String) : Option Reg64 :=
  allRegs64.find? (fun r => regName .W64 r == nm)
@[expose] public def decodeRegAny? (nm : String) : Option (Σ w : Width, Reg w) :=
  [Width.W64, .W32, .W16, .W8].findSome? fun w =>
    (allRegs64.find? (fun r => regName w r == nm)).map fun r => ⟨w, .low r w⟩
@[expose] public def decodeRegW? (w : Width) (nm : String) : Option (Reg w) :=
  match decodeRegAny? nm with
  | some ⟨w', r⟩ => if h : w' = w then some (h ▸ r) else none
  | none => none
@[expose] public def allCondCodes : List CondCode :=
  [.o, .no, .c, .nc, .z, .nz, .be, .a, .s, .ns, .p, .np, .l, .ge, .le, .g]
@[expose] public def decodeCondCode? (s : String) : Option CondCode :=
  allCondCodes.find? (fun cc => condIclass cc == s)
@[expose] public def decodeScale? : Nat → Option Width
  | 1 => some .W8 | 2 => some .W16 | 4 => some .W32 | 8 => some .W64 | _ => none
@[expose] public def decodeDispInt64? (disp dispWidth : Nat) (dispScale : Nat := 1) :
    Option Int64 :=
  match dispWidth with
  | 0 => some 0
  | 8 => some (Int64.ofBitVec ((BitVec.ofNat 8 disp).signExtend 64 * BitVec.ofNat 64 dispScale))
  | 32 => some (Int64.ofBitVec ((BitVec.ofNat 32 disp).signExtend 64))
  | _ => none
@[expose] public def decodeAddr? (m : XedMem) : Option AddrExpr :=
  match m.base? with
  | some "RIP" =>
    if m.index?.isNone && m.scale == 1 && m.dispWidth == 32 then
      some { base := some .rip, idx := none
             disp := .int64 (Int64.ofBitVec ((BitVec.ofNat 32 m.disp).signExtend 64)) }
    else none
  | some rbStr => do
    let rb ← decodeReg64? rbStr
    let idx? ← match m.index? with | none => some none | some idxStr => do
      let ri ← decodeReg64? idxStr; let sc ← decodeScale? m.scale; some (some ⟨ri, sc⟩)
    let d ← decodeDispInt64? m.disp m.dispWidth m.dispScale
    some { base := some (.reg rb), idx := idx?, disp := .int64 d }
  | none => match m.index? with
    | some idxStr => if m.dispWidth == 32 then do
        let ri ← decodeReg64? idxStr; let sc ← decodeScale? m.scale
        some { base := none, idx := some ⟨ri, sc⟩
               disp := .int64 (Int64.ofBitVec ((BitVec.ofNat 32 m.disp).signExtend 64)) }
      else none
    | none => none
@[expose] public def decodeImmInt64? (w : Width) (immWidth iv : Nat) : Option Int64 :=
  if immWidth == 8 then some (Int64.ofBitVec ((BitVec.ofNat 8 iv).signExtend 64))
  else if w == .W64 && immWidth == 32 then
    some (Int64.ofBitVec ((BitVec.ofNat 32 iv).signExtend 64))
  else if immWidth == w.bits then
    some (Int64.ofBitVec ((BitVec.ofNat w.bits iv).zeroExtend 64))
  else none
@[expose] public def decodeMemWidth? (op : XedDecOp) (env : FieldEnv) : Option Width :=
  if op.width == "b" then some .W8
  else if op.width == "v" then
    match env.get "EOSZ" with | 1 => some .W16 | 2 => some .W32 | 3 => some .W64 | _ => none
  else none
@[expose] public def decodeExtSrcWidth? (op : XedDecOp) (env : FieldEnv) : Option Width :=
  if op.width == "b" then some .W8
  else if op.width == "w" then some .W16
  else if op.width == "d" && env.get "EOSZ" == 3 then some .W32
  else none
@[expose] public def decodeRmWith? (wFn : XedDecOp → FieldEnv → Option Width)
    (op : XedDecOp) (env : FieldEnv) : Option (Σ w : Width, RegOrMem w) :=
  match op.reg? with
  | some nm => (decodeRegAny? nm).map fun ⟨w, r⟩ => ⟨w, .reg r⟩
  | none => op.mem?.bind fun m => do let w ← wFn op env; let a ← decodeAddr? m; some ⟨w, .mem a⟩
@[expose] public def decodeRmAny? (op : XedDecOp) (env : FieldEnv) :
    Option (Σ w : Width, RegOrMem w) := decodeRmWith? decodeMemWidth? op env
@[expose] public def decodeMovExtSrc? (op : XedDecOp) (env : FieldEnv) :
    Option (Σ w : Width, RegOrMem w) := decodeRmWith? decodeExtSrcWidth? op env
@[expose] public def decodeRmW? (w : Width) (op : XedDecOp) : Option (RegOrMem w) :=
  match op.reg? with
  | some nm => .reg <$> decodeRegW? w nm
  | none => .mem <$> (op.mem?.bind decodeAddr?)
@[expose] public def allRegsMm16 : List RegMm :=
  [.mm0, .mm1, .mm2, .mm3, .mm4, .mm5, .mm6, .mm7,
   .mm8, .mm9, .mm10, .mm11, .mm12, .mm13, .mm14, .mm15]
@[expose] public def allRegsMm32 : List RegMm :=
  allRegsMm16 ++
  [.mm16, .mm17, .mm18, .mm19, .mm20, .mm21, .mm22, .mm23,
   .mm24, .mm25, .mm26, .mm27, .mm28, .mm29, .mm30, .mm31]
@[expose] public def decodeXmm? (nm : String) : Option RegMm :=
  allRegsMm16.find? (fun r => xmmRegName r == some nm)
@[expose] public def decodeYmm? (nm : String) : Option RegMm :=
  allRegsMm16.find? (fun r => ymmRegName r == some nm)
@[expose] public def decodeZmm? (nm : String) : Option RegMm :=
  allRegsMm32.find? (fun r => zmmRegName r == some nm)
@[expose] public def decodeAvxRegAny? (nm : String) : Option (Σ aw : AvxWidth, AvxReg aw) :=
  match decodeXmm? nm with
  | some r => some ⟨.W128, .xmm r⟩
  | none => match decodeYmm? nm with
    | some r => some ⟨.W256, .ymm r⟩
    | none => (decodeZmm? nm).map fun r => ⟨.W512, .zmm r⟩
@[expose] public def decodeAvxRegW? (aw : AvxWidth) (nm : String) : Option (AvxReg aw) :=
  match aw with
  | .W128 => .xmm <$> decodeXmm? nm
  | .W256 => .ymm <$> decodeYmm? nm
  | .W512 => .zmm <$> decodeZmm? nm
@[expose] public def decodeAvxRm? (memW : String) (aw : AvxWidth) (op : XedDecOp) :
    Option (AvxRegOrMem aw) :=
  match op.reg? with
  | some nm => .avx <$> decodeAvxRegW? aw nm
  | none => if op.width == memW then .mem <$> (op.mem?.bind decodeAddr?) else none
@[expose] public def decodeAvx128Rm? (op : XedDecOp) : Option (AvxRegOrMem .W128) :=
  decodeAvxRm? "ps" .W128 op
@[expose] public def decodeVexGprRm? (w : Width) (op : XedDecOp) : Option (RegOrMem w) :=
  match op.reg? with
  | some nm => .reg <$> decodeRegW? w nm
  | none =>
    if op.width == (if w == .W64 then "q" else "d") then .mem <$> (op.mem?.bind decodeAddr?)
    else none
@[expose] public def decodeVexGprRmAny? (op : XedDecOp) :
    Option (Σ w : Width, RegOrMem w) :=
  match op.reg? with
  | some nm =>
    match decodeRegAny? nm with
    | some ⟨.W32, r⟩ => some ⟨.W32, .reg r⟩
    | some ⟨.W64, r⟩ => some ⟨.W64, .reg r⟩
    | _ => none
  | none =>
    if op.width == "d" then (op.mem?.bind decodeAddr?).map fun a => ⟨.W32, .mem a⟩
    else if op.width == "q" then (op.mem?.bind decodeAddr?).map fun a => ⟨.W64, .mem a⟩
    else none
@[expose] public def decodeOpdW? (w : Width) (op : XedDecOp) (env : FieldEnv) :
    Option (Operand w) :=
  match op.imm? with
  | some iv => (decodeImmInt64? w (env.get "IMM_WIDTH") iv).map (.imm ∘ .int64)
  | none => .regOrMem <$> decodeRmW? w op
@[expose] public def decodeShift? (op : XedDecOp) : Option ShiftCountExpr :=
  if op.reg? == some "CL" then some .cl
  else op.imm?.map fun n => .imm8 (.int64 (Int64.ofNat n))

/-- True iff `ic` is one of the 5 x86-64 iclasses whose mandatory refining prefix is `0xF3`
(`REP = 3`). -/
@[expose] public def iclassUsesF3 (ic : String) : Bool :=
  ic == "POPCNT" || ic == "TZCNT" || ic == "LZCNT" || ic == "ADOX" || ic == "MOVDQU"

/-- Upfront legacy-prefix gate matching `XedMatchesKraken.xedPrefixOk`: rejects unchecked
`0x67` (`ASZ`), `FS:`/`GS:`/other segment overrides (`SEG_OVD`), `0xF0` (`LOCK`), and spurious
`0xF2`/`0xF3` (`REP`) prefixes before decoding into Kraken semantics. -/
@[expose] public def decodePrefixOk (x : XedDecodedInst) : Bool :=
  x.env.get "ASZ" == 0 &&
  x.env.get "SEG_OVD" == 0 &&
  x.env.get "LOCK" == 0 &&
  x.env.get "REP" == (if iclassUsesF3 x.iclass then 3 else 0)

/-- Guard checking `dirClean (.instr step.instr)` cleanly without splitting `decodeToKrakenBody`. -/
@[expose] public def guardDirClean (step : DecodedX64Step) : Option DecodedX64Step :=
  if dirClean (.instr step.instr) then some step else none

/-- Label resolver induced by `dec.jccRel?` for executing `dec.instr` at `pc`. -/
@[expose, instance_reducible] public def decLabels (dec : DecodedX64Step) (pc : Int64) : Labels :=
  ⟨fun _ => dec.jccRel?.map (fun rel => pc + Int64.ofNat dec.len + rel)⟩

@[expose] public def decodeAvxPairWidth? (o0 o1 : XedDecOp) : Option AvxWidth :=
  match o0.reg?.bind decodeAvxRegAny? with
  | some ⟨aw, _⟩ => some aw
  | none => (o1.reg?.bind decodeAvxRegAny?).map Sigma.fst

/-- All SIMD-0 SSE4.2 / SHA / AVX / AVX2 iclasses routed to `decodeAvxBody`. -/
@[expose] public def avxBodyIclasses : List String :=
  ["MOVUPS", "MOVAPS", "MOVDQU", "MOVDQA", "PADDD", "PSHUFB", "SHA256RNDS2",
   "SHA256MSG1", "SHA256MSG2", "PSHUFD", "PALIGNR", "PBLENDW", "VMOVUPS", "VMOVDQU",
   "VMOVD", "VMOVQ", "VZEROUPPER", "VPADDD", "VPSRLD",
   "VADDSD", "VSUBSD", "VMULSD", "VDIVSD", "VSQRTSD", "VFMADD231SD",
   "VUCOMISD", "VCVTSI2SD", "VCVTTSD2SI",
   "VPAND", "VPXOR", "VPCMPEQD", "VPSRLQ", "VPSLLQ",
   "VADDPD", "VSUBPD", "VMULPD", "VFMADD231PD",
   "VBROADCASTSD", "VCVTPS2PD", "VUNPCKLPD", "VUNPCKHPD", "VINSERTF128", "VEXTRACTF128",
   "VMOVDQU32", "VMOVUPD", "VPANDQ", "VPXORQ", "VPTERNLOGD",
   "VINSERTF64X4", "VEXTRACTF64X4"]

/-- Internal iclass-parameterized SIMD-0 decoder so proofs rewrite `iclass`/`ops`/`osz`/`p66`
before unfolding the dispatch table. -/
@[expose] public def decodeAvxBodyIc (ic : String) (len : Nat) (ops : List XedDecOp)
    (osz p66 : Nat) (evexOk : Bool) : Option DecodedX64Step :=
  let mov128 (memW : String) (req66 : Bool)
      (mk : AvxDst .W128 → AvxRegOrMem .W128 → AvxOperation .W128) : Option DecodedX64Step :=
    if osz == 0 && (!req66 || p66 == 1) then match ops with
      | [o0, o1] => do
        let d ← decodeAvxRm? memW .W128 o0; let s ← decodeAvxRm? memW .W128 o1
        some { len := len, instr := .avx .W64 .W128 (mk d s) }
      | _ => none
    else none
  let bin128 (req66 : Bool)
      (mk : AvxDst .W128 → AvxRegOrMem .W128 → AvxOperation .W128) : Option DecodedX64Step :=
    if osz == 0 && (!req66 || p66 == 1) then match ops with
      | [o0, o1] => do
        let nm0 ← o0.reg?; let rd ← decodeXmm? nm0; let s ← decodeAvxRm? "dq" .W128 o1
        some { len := len, instr := .avx .W64 .W128 (mk (.avx (.xmm rd)) s) }
      | _ => none
    else none
  let imm128 (mk : AvxDst .W128 → AvxRegOrMem .W128 → ConstExpr → AvxOperation .W128) :
      Option DecodedX64Step :=
    if osz == 0 && p66 == 1 then match ops with
      | [o0, o1, o2] => do
        let nm0 ← o0.reg?; let rd ← decodeXmm? nm0; let s ← decodeAvxRm? "dq" .W128 o1
        let n ← o2.imm?
        some { len := len,
               instr := .avx .W64 .W128 (mk (.avx (.xmm rd)) s (.int64 (Int64.ofNat n))) }
      | _ => none
    else none
  let vmovPair (mk : {aw : AvxWidth} → AvxDst aw → AvxRegOrMem aw → AvxOperation aw) :
      Option DecodedX64Step :=
    if osz == 0 then match ops with
      | [o0, o1] => do
        let aw ← decodeAvxPairWidth? o0 o1; let memW := if aw == .W256 then "qq" else "dq"
        let d ← decodeAvxRm? memW aw o0; let s ← decodeAvxRm? memW aw o1
        some { len := len, instr := .avx .W64 aw (mk d s) }
      | _ => none
    else none
  let vmovDQ (n : Width) (allowXmmXmm : Bool) : Option DecodedX64Step :=
    if osz == 0 then match ops with
      | [o0, o1] => match o0.reg?.bind decodeXmm? with
        | some rd => match if allowXmmXmm then o1.reg?.bind decodeXmm? else none with
          | some rs => some { len := len, instr := .avx .W64 .W128 (.vmovq (.xmm rd) (.xmm rs)) }
          | none => do
            let s ← decodeVexGprRm? n o1
            some { len := len, instr := .avx .W64 .W128 (.vmovIn n (.xmm rd) s) }
        | none => do
          let d ← decodeVexGprRm? n o0; let nm1 ← o1.reg?; let rs ← decodeXmm? nm1
          some { len := len, instr := .avx .W64 .W128 (.vmovOut n d (.xmm rs)) }
      | _ => none
    else none
  let scalar3 (mk : AvxReg .W128 → AvxReg .W128 → AvxRegOrMem .W128 → AvxOperation .W128) :
      Option DecodedX64Step :=
    if osz == 0 then match ops with
      | [o0, o1, o2] => do
        let nm0 ← o0.reg?; let rd ← decodeXmm? nm0
        let nm1 ← o1.reg?; let r1 ← decodeXmm? nm1
        let s2 ← decodeAvxRm? "q" .W128 o2
        some { len := len, instr := .avx .W64 .W128 (mk (.xmm rd) (.xmm r1) s2) }
      | _ => none
    else none
  let pd3 (mk : {aw : AvxWidth} → AvxReg aw → AvxReg aw → AvxRegOrMem aw → AvxOperation aw) :
      Option DecodedX64Step :=
    if osz == 0 then match ops with
      | [o0, o1, o2] => do
        let nm0 ← o0.reg?; let ⟨aw, rd⟩ ← decodeAvxRegAny? nm0
        let nm1 ← o1.reg?; let r1 ← decodeAvxRegW? aw nm1
        let s2 ← decodeAvxRm? (if aw == .W256 then "qq" else "dq") aw o2
        some { len := len, instr := .avx .W64 aw (mk rd r1 s2) }
      | [o0, oMask, o1, o2] =>
        if evexOk && oMask.reg? == some "K0" then do
          let nm0 ← o0.reg?; let rd ← decodeZmm? nm0
          let nm1 ← o1.reg?; let r1 ← decodeZmm? nm1
          let s2 ← decodeAvxRm? "vv" .W512 o2
          some { len := len, instr := .avx .W64 .W512 (mk (.zmm rd) (.zmm r1) s2) }
        else none
      | _ => none
    else none
  let evexMov512 (mk : AvxDst .W512 → AvxRegOrMem .W512 → AvxOperation .W512) :
      Option DecodedX64Step :=
    if osz == 0 && evexOk then match ops with
      | [o0, oMask, o1] =>
        if oMask.reg? == some "K0" then do
          let d ← decodeAvxRm? "zd" .W512 o0; let s ← decodeAvxRm? "zd" .W512 o1
          some { len := len, instr := .avx .W64 .W512 (mk d s) }
        else none
      | _ => none
    else none
  let evexPd3 (mk : AvxReg .W512 → AvxReg .W512 → AvxRegOrMem .W512 → AvxOperation .W512) :
      Option DecodedX64Step :=
    if osz == 0 && evexOk then match ops with
      | [o0, oMask, o1, o2] =>
        if oMask.reg? == some "K0" then do
          let nm0 ← o0.reg?; let rd ← decodeZmm? nm0
          let nm1 ← o1.reg?; let r1 ← decodeZmm? nm1
          let s2 ← decodeAvxRm? "vv" .W512 o2
          some { len := len, instr := .avx .W64 .W512 (mk (.zmm rd) (.zmm r1) s2) }
        else none
      | _ => none
    else none
  let shiftQ (mk : {aw : AvxWidth} → AvxReg aw → AvxReg aw → ConstExpr → AvxOperation aw) :
      Option DecodedX64Step :=
    if osz == 0 then match ops with
      | [o0, o1, o2] => do
        let nm0 ← o0.reg?; let ⟨aw, rd⟩ ← decodeAvxRegAny? nm0
        let nm1 ← o1.reg?; let rs ← decodeAvxRegW? aw nm1; let n ← o2.imm?
        some { len := len, instr := .avx .W64 aw (mk rd rs (.int64 (Int64.ofNat n))) }
      | [o0, oMask, o1, o2] =>
        if evexOk && oMask.reg? == some "K0" then do
          let nm0 ← o0.reg?; let rd ← decodeZmm? nm0
          let nm1 ← o1.reg?; let rs ← decodeZmm? nm1; let n ← o2.imm?
          some { len := len,
                 instr := .avx .W64 .W512 (mk (.zmm rd) (.zmm rs) (.int64 (Int64.ofNat n))) }
        else none
      | _ => none
    else none
  match ic with
  | "MOVUPS" => mov128 "ps" false .movups
  | "MOVAPS" => mov128 "ps" false .movaps | "MOVDQU" => mov128 "dq" false .movdqu
  | "MOVDQA" => mov128 "dq" true .movdqa
  | "PADDD" => bin128 true (.padd .W32) | "PSHUFB" => bin128 true .pshufb
  | "SHA256RNDS2" => bin128 false .sha256rnds2 | "SHA256MSG1" => bin128 false .sha256msg1
  | "SHA256MSG2" => bin128 false .sha256msg2
  | "PSHUFD" => imm128 .pshufd | "PALIGNR" => imm128 .palignr | "PBLENDW" => imm128 .pblendw
  | "VMOVUPS" => vmovPair .vmovups | "VMOVDQU" => vmovPair .vmovdqu
  | "VMOVD" => vmovDQ .W32 false | "VMOVQ" => vmovDQ .W64 true
  | "VZEROUPPER" =>
    if osz == 0 && ops.isEmpty then some { len := len, instr := .avx .W64 .W128 .vzeroupper }
    else none
  | "VPADDD" =>
    if osz == 0 then match ops with
      | [o0, o1, o2] => do
        let nm0 ← o0.reg?; let ⟨aw, rd⟩ ← decodeAvxRegAny? nm0
        let nm1 ← o1.reg?; let r1 ← decodeAvxRegW? aw nm1
        let s2 ← decodeAvxRm? (if aw == .W256 then "qq" else "dq") aw o2
        some { len := len, instr := .avx .W64 aw (.vpadd .W32 (.avx rd) (.avx r1) s2) }
      | _ => none
    else none
  | "VPSRLD" =>
    if osz == 0 then match ops with
      | [o0, o1, o2] => do
        let nm0 ← o0.reg?; let ⟨aw, rd⟩ ← decodeAvxRegAny? nm0
        let nm1 ← o1.reg?; let rs ← decodeAvxRegW? aw nm1; let n ← o2.imm?
        some { len := len,
               instr := .avx .W64 aw
                 (.vpsrl .W32 (.avx rd) (.avx rs) (.imm8 (.int64 (Int64.ofNat n)))) }
      | _ => none
    else none
  | "VADDSD" => scalar3 .vaddsd | "VSUBSD" => scalar3 .vsubsd | "VMULSD" => scalar3 .vmulsd
  | "VDIVSD" => scalar3 .vdivsd | "VSQRTSD" => scalar3 .vsqrtsd
  | "VFMADD231SD" => scalar3 .vfmadd231sd
  | "VUCOMISD" =>
    if osz == 0 then match ops with
      | [o0, o1] => do
        let nm0 ← o0.reg?; let r1 ← decodeXmm? nm0
        let s2 ← decodeAvxRm? "q" .W128 o1
        some { len := len, instr := .avx .W64 .W128 (.vucomisd (.xmm r1) s2) }
      | _ => none
    else none
  | "VCVTSI2SD" =>
    if osz == 0 then match ops with
      | [o0, o1, o2] => do
        let nm0 ← o0.reg?; let rd ← decodeXmm? nm0
        let nm1 ← o1.reg?; let r1 ← decodeXmm? nm1
        let ⟨n, s2⟩ ← decodeVexGprRmAny? o2
        some { len := len, instr := .avx .W64 .W128 (.vcvtsi2sd n (.xmm rd) (.xmm r1) s2) }
      | _ => none
    else none
  | "VCVTTSD2SI" =>
    if osz == 0 then match ops with
      | [o0, o1] => do
        let nm0 ← o0.reg?
        let ⟨n, rd⟩ ← match decodeRegAny? nm0 with
          | some ⟨.W32, r⟩ => some (⟨.W32, r⟩ : Σ w : Width, Reg w)
          | some ⟨.W64, r⟩ => some (⟨.W64, r⟩ : Σ w : Width, Reg w)
          | _ => none
        let s ← decodeAvxRm? "q" .W128 o1
        some { len := len, instr := .avx .W64 .W128 (.vcvttsd2si n rd s) }
      | _ => none
    else none
  | "VPAND" => pd3 (fun rd r1 s2 => .vpand (.avx rd) (.avx r1) s2)
  | "VPXOR" => pd3 (fun rd r1 s2 => .vpxor (.avx rd) (.avx r1) s2)
  | "VPCMPEQD" => pd3 (fun rd r1 s2 => .vpcmpeq .W32 (.avx rd) (.avx r1) s2)
  | "VADDPD" => pd3 .vaddpd | "VSUBPD" => pd3 .vsubpd | "VMULPD" => pd3 .vmulpd
  | "VFMADD231PD" => pd3 .vfmadd231pd | "VUNPCKLPD" => pd3 .vunpcklpd
  | "VUNPCKHPD" => pd3 .vunpckhpd
  | "VPSRLQ" => shiftQ (fun rd rs imm => .vpsrl .W64 (.avx rd) (.avx rs) (.imm8 imm))
  | "VPSLLQ" => shiftQ (fun rd rs imm => .vpsll .W64 (.avx rd) (.avx rs) (.imm8 imm))
  | "VBROADCASTSD" =>
    if osz == 0 then match ops with
      | [o0, o1] => do
        let nm0 ← o0.reg?; let rd ← decodeYmm? nm0
        let s ← decodeAvxRm? "q" .W128 o1
        some { len := len, instr := .avx .W64 .W256 (.vbroadcastsd (.ymm rd) s) }
      | [o0, oMask, o1] =>
        if evexOk && oMask.reg? == some "K0" then do
          let nm0 ← o0.reg?; let rd ← decodeZmm? nm0
          let s ← decodeAvxRm? "q" .W128 o1
          some { len := len, instr := .avx .W64 .W512 (.vbroadcastsd (.zmm rd) s) }
        else none
      | _ => none
    else none
  | "VCVTPS2PD" =>
    if osz == 0 then match ops with
      | [o0, o1] => do
        let nm0 ← o0.reg?; let rd ← decodeYmm? nm0
        let s ← decodeAvxRm? "dq" .W128 o1
        some { len := len, instr := .avx .W64 .W256 (.vcvtps2pd (.ymm rd) s) }
      | _ => none
    else none
  | "VINSERTF128" =>
    if osz == 0 then match ops with
      | [o0, o1, o2, o3] => do
        let nm0 ← o0.reg?; let rd ← decodeYmm? nm0
        let nm1 ← o1.reg?; let r1 ← decodeYmm? nm1
        let s2 ← decodeAvxRm? "dq" .W128 o2
        let n ← o3.imm?
        some { len := len,
               instr := .avx .W64 .W256
                 (.vinsertf128 (.ymm rd) (.ymm r1) s2 (.int64 (Int64.ofNat n))) }
      | _ => none
    else none
  | "VEXTRACTF128" =>
    if osz == 0 then match ops with
      | [o0, o1, o2] => do
        let d ← decodeAvxRm? "dq" .W128 o0
        let nm1 ← o1.reg?; let rs ← decodeYmm? nm1
        let n ← o2.imm?
        some { len := len,
               instr := .avx .W64 .W256 (.vextractf128 d (.ymm rs) (.int64 (Int64.ofNat n))) }
      | _ => none
    else none
  | "VMOVDQU32" => evexMov512 .vmovdqu32
  | "VMOVUPD" => evexMov512 .vmovupd
  | "VPANDQ" => evexPd3 .vpandq
  | "VPXORQ" => evexPd3 .vpxorq
  | "VPTERNLOGD" =>
    if osz == 0 && evexOk then match ops with
      | [o0, oMask, o1, o2, o3] =>
        if oMask.reg? == some "K0" then do
          let nm0 ← o0.reg?; let rd ← decodeZmm? nm0
          let nm1 ← o1.reg?; let r2 ← decodeZmm? nm1
          let s3 ← decodeAvxRm? "vv" .W512 o2; let n ← o3.imm?
          some { len := len,
                 instr := .avx .W64 .W512
                   (.vpternlog .W32 (.avx (.zmm rd)) (.avx (.zmm r2)) s3
                     (.int64 (Int64.ofNat n))) }
        else none
      | _ => none
    else none
  | "VINSERTF64X4" =>
    if osz == 0 && evexOk then match ops with
      | [o0, oMask, o1, o2, o3] =>
        if oMask.reg? == some "K0" then do
          let nm0 ← o0.reg?; let rd ← decodeZmm? nm0
          let nm1 ← o1.reg?; let r1 ← decodeZmm? nm1
          let s2 ← decodeAvxRm? "qq" .W256 o2; let n ← o3.imm?
          some { len := len,
                 instr := .avx .W64 .W512
                   (.vinsertf64x4 (.zmm rd) (.zmm r1) s2 (.int64 (Int64.ofNat n))) }
        else none
      | _ => none
    else none
  | "VEXTRACTF64X4" =>
    if osz == 0 && evexOk then match ops with
      | [o0, oMask, o1, o2] =>
        if oMask.reg? == some "K0" then do
          let d ← decodeAvxRm? "qq" .W256 o0
          let nm1 ← o1.reg?; let rs ← decodeZmm? nm1; let n ← o2.imm?
          some { len := len,
                 instr := .avx .W64 .W512
                   (.vextractf64x4 d (.zmm rs) (.int64 (Int64.ofNat n))) }
        else none
      | _ => none
    else none
  | _ => none

/-- Constructive translator for SIMD-0 SSE4.2 / SHA / AVX / AVX2 / AVX-512F instructions. -/
@[expose] public def decodeAvxBody (x : XedDecodedInst) (ops : List XedDecOp)
    (osz p66 : Nat) : Option DecodedX64Step :=
  decodeAvxBodyIc x.iclass x.len ops osz p66 (x.env.get "ZEROING" == 0 && x.env.get "BCRC" == 0)

/-! ## 2. Shared Register, Address, & Operand Congruence Lemmas -/

public theorem decodeReg64?_regName (r : Reg64) : decodeReg64? (regName .W64 r) = some r := by
  cases r <;> rfl
public theorem regName_W64_ne_rip (r : Reg64) : regName .W64 r ≠ "RIP" := by cases r <;> decide
public theorem decodeRegAny?_regName (w : Width) (r : Reg64) :
    decodeRegAny? (regName w r) = some ⟨w, .low r w⟩ := by cases w <;> cases r <;> rfl
public theorem decodeRegW?_of_matches {w : Width} {r : Reg w} {nm : String}
    (h : xedRegMatches r nm) : decodeRegW? w nm = some r := by
  obtain ⟨r64, rfl, rfl⟩ := h
  dsimp only [decodeRegW?]; rw [decodeRegAny?_regName]; exact dite_eq_left rfl
public theorem decodeScale?_bytes (w : Width) : decodeScale? w.bytes = some w := by cases w <;> rfl
public theorem int64_eq_of_bv_eq {a b : Int64} (h : a.toBitVec = b.toBitVec) : a = b := by
  simpa using congrArg Int64.ofBitVec h

public theorem evalConstInt_interp [Labels] (p : Std.Rco Int64) :
    ∀ {c : ConstExpr} {v : Int}, evalConstInt c = .ok v →
      ConstExpr.interp! c p = Int64.ofBitVec (BitVec.ofInt 64 v)
  | .int64 _, _, h => by
    dsimp only [evalConstInt] at h; cases h
    dsimp only [ConstExpr.interp!]
    exact int64_eq_of_bv_eq
      (by dsimp only [Int64.toInt]; rw [Int64.toBitVec_ofBitVec, BitVec.ofInt_toInt])
  | .add a b, _, h => by
    dsimp only [evalConstInt, bind, Except.bind] at h
    cases ha : evalConstInt a with
    | error e => rw [ha] at h; cases h
    | ok va =>
      cases hb : evalConstInt b with
      | error e => rw [ha, hb] at h; cases h
      | ok vb =>
        rw [ha, hb] at h; cases h
        dsimp only [ConstExpr.interp!]
        rw [evalConstInt_interp p ha, evalConstInt_interp p hb]
        exact int64_eq_of_bv_eq (by
          rw [Int64.toBitVec_add, Int64.toBitVec_ofBitVec, Int64.toBitVec_ofBitVec,
            Int64.toBitVec_ofBitVec, BitVec.ofInt_add])
  | .sub a b, _, h => by
    dsimp only [evalConstInt, bind, Except.bind] at h
    cases ha : evalConstInt a with
    | error e => rw [ha] at h; cases h
    | ok va =>
      cases hb : evalConstInt b with
      | error e => rw [ha, hb] at h; cases h
      | ok vb =>
        rw [ha, hb] at h; cases h
        dsimp only [ConstExpr.interp!]
        rw [evalConstInt_interp p ha, evalConstInt_interp p hb]
        exact int64_eq_of_bv_eq (by
          rw [Int64.toBitVec_sub, Int64.toBitVec_ofBitVec, Int64.toBitVec_ofBitVec,
            Int64.toBitVec_ofBitVec, Int.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg,
            BitVec.sub_eq_add_neg])
  | .label _, _, h | .after_current_instruction, _, h => by
    dsimp only [evalConstInt] at h; cases h

@[expose] public def XedOpsClean (ops : List XedDecOp) : Prop :=
  ∀ o ∈ ops, o.vis != "SUPP" → (o.mem?.isSome → o.reg? = none) ∧
    (o.imm?.isSome → o.reg? = none ∧ o.mem? = none) ∧ (o.lhs == "RELBR" → o.imm?.isSome)

public theorem op_clean_of_filter {ops : List XedDecOp} (hc : XedOpsClean ops)
    {o : XedDecOp} (hm : o ∈ ops.filter (fun o => o.vis != "SUPP")) :
    (o.vis != "SUPP") = true ∧ XedOpsClean [o] := by
  obtain ⟨ho, hv⟩ := List.mem_filter.mp hm
  exact ⟨hv, fun o' h => by simp only [List.mem_singleton] at h; exact h ▸ hc _ ho⟩

public theorem decodeDispInt64?_of_matches [Labels] (p : Std.Rco Int64)
    {c : ConstExpr} {disp dw dispScale : Nat} (h : xedDispMatches c disp dw dispScale) :
    ∃ d, decodeDispInt64? disp dw dispScale = some d ∧ ConstExpr.interp! c p = d := by
  rcases h with ⟨v, hev, ⟨rfl, rfl⟩ | ⟨rfl, h8⟩ | ⟨rfl, h32⟩⟩
  · exact ⟨0, rfl, (evalConstInt_interp p hev).trans (int64_eq_of_bv_eq (by simp))⟩
  · exact ⟨_, rfl, (evalConstInt_interp p hev).trans (int64_eq_of_bv_eq (by simp [h8]))⟩
  · exact ⟨_, rfl, (evalConstInt_interp p hev).trans (int64_eq_of_bv_eq (by simp [h32]))⟩

public theorem decodeRelDisp_interp [L : Labels] {c : ConstExpr} {disp dw : Nat}
    {pc : Int64} {sz : Nat}
    (hrel : match extractRelLabel? c with
      | some sym => pc + Int64.ofNat sz + Int64.ofBitVec ((BitVec.ofNat dw disp).signExtend 64) =
          L.label! sym
      | none => ∃ v : Int, evalConstInt c = .ok v ∧
          (BitVec.ofNat dw disp).signExtend 64 = BitVec.ofInt 64 v) :
    Int64.ofBitVec ((BitVec.ofNat dw disp).signExtend 64) =
      ConstExpr.interp! c ⟨pc, pc + Int64.ofNat sz⟩ := by
  cases hc : extractRelLabel? c with
  | none => rw [hc] at hrel; obtain ⟨v, hev, hbv⟩ := hrel
            exact ((evalConstInt_interp _ hev).trans (congrArg Int64.ofBitVec hbv.symm)).symm
  | some sym =>
    rw [hc] at hrel
    cases c with
    | sub a1 a2 =>
      cases a1 with
      | label l =>
        cases a2 with
        | after_current_instruction =>
          dsimp only [extractRelLabel?] at hc; cases hc
          dsimp only [ConstExpr.interp!]; apply int64_eq_of_bv_eq
          change _ = Labels.label! _ at hrel
          rw [← hrel]; simp only [Int64.toBitVec_sub, Int64.toBitVec_add]
          rw [BitVec.add_comm, BitVec.add_sub_cancel]
        | _ => dsimp only [extractRelLabel?] at hc; cases hc
      | _ => dsimp only [extractRelLabel?] at hc; cases hc
    | _ => dsimp only [extractRelLabel?] at hc; cases hc

private theorem decodeAddr?_of_reg_base (m : XedMem) (r : Reg64)
    (hm1 : m.base? = some (regName .W64 r)) :
    decodeAddr? m = (do
      let idx? ← match m.index? with | none => some none | some idxStr => do
        let ri ← decodeReg64? idxStr; let sc ← decodeScale? m.scale; some (some ⟨ri, sc⟩)
      let d ← decodeDispInt64? m.disp m.dispWidth m.dispScale
      some ({ base := some (.reg r), idx := idx?, disp := .int64 d } : AddrExpr)) := by
  rcases m with ⟨b?, i?, sc, d, dw, ds⟩; dsimp only at hm1; subst hm1; cases r <;> rfl

private theorem decodeAddr?_of_rip_base (m : XedMem)
    (hm1 : m.base? = some "RIP") (hm2 : m.index? = none)
    (hm3 : m.scale = 1) (hm4 : m.dispWidth = 32) :
    decodeAddr? m = some ⟨some .rip, none,
      .int64 (Int64.ofBitVec ((BitVec.ofNat 32 m.disp).signExtend 64))⟩ := by
  rcases m with ⟨b?, i?, sc, d, dw, ds⟩; dsimp only at hm1 hm2 hm3 hm4; subst hm1 hm2 hm3 hm4; rfl

private theorem decodeAddr?_of_idx_base (m : XedMem) (ri : Reg64) (sc : Width)
    (hm1 : m.base? = none) (hm2 : m.index? = some (regName .W64 ri))
    (hm3 : m.scale = sc.bytes) (hm5 : m.dispWidth = 32) :
    decodeAddr? m = some ⟨none, some ⟨ri, sc⟩,
      .int64 (Int64.ofBitVec ((BitVec.ofNat 32 m.disp).signExtend 64))⟩ := by
  dsimp only [decodeAddr?]; rw [hm1, hm2, hm3, hm5]
  dsimp only [bind, Option.bind]; rw [decodeReg64?_regName, decodeScale?_bytes]; rfl

public theorem decodeAddr?_of_matches [L : Labels] {a : AddrExpr} {m : XedMem}
    {pc : Int64} {sz : Nat}
    (h : xedMemMatches a m pc sz L.label!) :
    ∃ a' d, decodeAddr? m = some a' ∧ a'.base = a.base ∧ a'.idx = a.idx ∧
      a'.disp = .int64 d ∧ d = ConstExpr.interp! a.disp ⟨pc, pc + Int64.ofNat sz⟩ := by
  cases hb : a.base <;> cases hi : a.idx <;> dsimp only [xedMemMatches] at h <;> rw [hb, hi] at h
  · cases h
  · next i =>
    rcases h with ⟨hm1, hm2, hm3, _, hm5, v, hev, hbv⟩
    let d := Int64.ofBitVec ((BitVec.ofNat 32 m.disp).signExtend 64)
    exact ⟨{ base := none, idx := some i, disp := .int64 d }, d,
      decodeAddr?_of_idx_base m i.reg i.scale hm1 hm2 hm3 hm5,
      rfl, rfl, rfl, ((evalConstInt_interp _ hev).trans (congrArg Int64.ofBitVec hbv.symm)).symm⟩
  · next rb => cases rb with
    | reg r =>
      rcases h with ⟨hm1, hm2, hm3, _, hdisp⟩
      obtain ⟨d, hd, hdi⟩ := decodeDispInt64?_of_matches ⟨pc, pc + Int64.ofNat sz⟩ hdisp
      exact ⟨{ base := some (.reg r), idx := none, disp := .int64 d }, d,
        by rw [decodeAddr?_of_reg_base m r hm1, hm2]; dsimp only [bind, Option.bind]; rw [hd]; rfl,
        rfl, rfl, rfl, hdi.symm⟩
    | rip =>
      rcases h with ⟨hm1, hm2, hm3, hm4, hrel⟩
      let d := Int64.ofBitVec ((BitVec.ofNat 32 m.disp).signExtend 64)
      exact ⟨{ base := some .rip, idx := none, disp := .int64 d }, d,
        decodeAddr?_of_rip_base m hm1 hm2 hm3 hm4, rfl, rfl, rfl,
        decodeRelDisp_interp hrel⟩
  · next rb i => cases rb with
    | rip => cases h
    | reg r =>
      rcases h with ⟨hm1, hm2, hm3, _, hdisp⟩
      obtain ⟨d, hd, hdi⟩ := decodeDispInt64?_of_matches ⟨pc, pc + Int64.ofNat sz⟩ hdisp
      dsimp only [Option.map] at hm2; dsimp only at hm3
      exact ⟨{ base := some (.reg r), idx := some i, disp := .int64 d }, d,
        by rw [decodeAddr?_of_reg_base m r hm1, hm2, hm3]
           dsimp only [bind, Option.bind]; rw [decodeReg64?_regName, decodeScale?_bytes]
           dsimp only [bind, Option.bind]; rw [hd],
        rfl, rfl, rfl, hdi.symm⟩

@[expose] public def RmAt (p : Std.Rco Int64) (L : Labels) {w : Width} :
    RegOrMem w → RegOrMem w → Prop
  | .reg r₁, .reg r₂ => r₁ = r₂
  | .mem a₁, .mem a₂ => a₁.base = a₂.base ∧ a₁.idx = a₂.idx ∧
    ∃ d : Int64, a₁.disp = .int64 d ∧ d = @ConstExpr.interp! L a₂.disp p
  | _, _ => False

public theorem rm_interp_congr (L₁ L₂ : Labels) [AddressSize] {w : Width}
    {p : Std.Rco Int64} {rm₁ rm₂ : RegOrMem w} (h : RmAt p L₂ rm₁ rm₂)
    (s : MachineData) {ret₁ ret₂ : w.type → MachineData → Effects}
    (hret : ∀ v s', ret₁ v s' = ret₂ v s') :
    @RegOrMem.interp w L₁ _ rm₁ s p ret₁ = @RegOrMem.interp w L₂ _ rm₂ s p ret₂ := by
  cases rm₁ <;> cases rm₂
  · dsimp only [RmAt] at h; subst h; exact hret _ _
  · cases h
  · cases h
  · rcases h with ⟨hb, hi, d, hd1, hd2⟩
    dsimp only [RegOrMem.interp, AddrExpr.interp, ConstExpr.interp!]
    rw [hb, hi, hd1, ← hd2]
    congr 1; funext v s'; exact hret v s'

public theorem rm_set_congr (L₁ L₂ : Labels) [AddressSize] {w : Width}
    {p : Std.Rco Int64} {d₁ d₂ : Dst w} (h : RmAt p L₂ d₁ d₂) (s : MachineData)
    (v : w.type) {ret₁ ret₂ : MachineData → Effects} (hret : ∀ s', ret₁ s' = ret₂ s') :
    @MachineData.set w L₁ _ s d₁ v p ret₁ = @MachineData.set w L₂ _ s d₂ v p ret₂ := by
  cases d₁ <;> cases d₂
  · dsimp only [RmAt] at h; subst h; exact hret _
  · cases h
  · cases h
  · rcases h with ⟨hb, hi, d, hd1, hd2⟩
    dsimp only [MachineData.set, AddrExpr.interp, ConstExpr.interp!]
    rw [hb, hi, hd1, ← hd2]
    congr 1; funext s'; exact hret s'

public theorem evalConstInt_u8_eq (L : Labels) (p : Std.Rco Int64) {c : ConstExpr} {n : Int}
    (hev : evalConstInt c = .ok n) (hlo : 0 ≤ n) (hhi : n < 256) :
    (Int64.ofNat n.toNat : Int64) = @ConstExpr.interp! L c p := by
  rw [@evalConstInt_interp L p c n hev]; apply int64_eq_of_bv_eq
  rw [Int64.toBitVec_ofNat', Int64.toBitVec_ofBitVec]
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_ofNat, BitVec.toNat_ofInt]; omega

/-! ## 3. SIMD-0 / SSE4.2 / SHA / AVX / AVX2 Semantic Equivalence -/

private def AvxRmAt (p : Std.Rco Int64) (L : Labels) {aw : AvxWidth} :
    AvxRegOrMem aw → AvxRegOrMem aw → Prop
  | .avx r₁, .avx r₂ => r₁ = r₂
  | .mem a₁, .mem a₂ => a₁.base = a₂.base ∧ a₁.idx = a₂.idx ∧
    ∃ d : Int64, a₁.disp = .int64 d ∧ d = @ConstExpr.interp! L a₂.disp p
  | _, _ => False

private theorem decodeXmm?_of_matches {r : RegMm} {nm : String}
    (h : xedXmmRegMatches r nm) : decodeXmm? nm = some r := by
  cases r <;> (dsimp only [xedXmmRegMatches, xmmRegName, regMmIndex] at h; simp [xmmNames] at h) <;>
    subst h <;> rfl

private theorem decodeYmm?_of_matches {r : RegMm} {nm : String}
    (h : xedYmmRegMatches r nm) : decodeYmm? nm = some r := by
  cases r <;> (dsimp only [xedYmmRegMatches, ymmRegName, regMmIndex] at h; simp [ymmNames] at h) <;>
    subst h <;> rfl

private theorem decodeXmm?_of_ymm {r : RegMm} {nm : String}
    (h : xedYmmRegMatches r nm) : decodeXmm? nm = none := by
  cases r <;> (dsimp only [xedYmmRegMatches, ymmRegName, regMmIndex] at h; simp [ymmNames] at h) <;>
    subst h <;> rfl

private theorem decodeZmm?_of_matches {r : RegMm} {nm : String}
    (h : xedZmmRegMatches r nm) : decodeZmm? nm = some r := by
  cases r <;> (dsimp only [xedZmmRegMatches, zmmRegName, regMmIndex] at h; simp [zmmNames] at h) <;>
    subst h <;> decide

private theorem decodeXmm?_of_zmm {r : RegMm} {nm : String}
    (h : xedZmmRegMatches r nm) : decodeXmm? nm = none := by
  cases r <;> (dsimp only [xedZmmRegMatches, zmmRegName, regMmIndex] at h; simp [zmmNames] at h) <;>
    subst h <;> decide

private theorem decodeYmm?_of_zmm {r : RegMm} {nm : String}
    (h : xedZmmRegMatches r nm) : decodeYmm? nm = none := by
  cases r <;> (dsimp only [xedZmmRegMatches, zmmRegName, regMmIndex] at h; simp [zmmNames] at h) <;>
    subst h <;> decide

private theorem decodeXmm?_regName_none (w : Width) (r : Reg64) :
    decodeXmm? (regName w r) = none := by
  cases w <;> cases r <;> rfl

private theorem decodeAvxRegAny?_of_matches {aw : AvxWidth} {r : AvxReg aw} {nm : String}
    (h : xedAvxRegMatches r nm) : decodeAvxRegAny? nm = some ⟨aw, r⟩ := by
  cases r with
  | xmm m => dsimp only [decodeAvxRegAny?]; rw [decodeXmm?_of_matches h]
  | ymm m =>
    dsimp only [decodeAvxRegAny?]; rw [decodeXmm?_of_ymm h, decodeYmm?_of_matches h]
  | zmm m =>
    dsimp only [decodeAvxRegAny?]
    rw [decodeXmm?_of_zmm h, decodeYmm?_of_zmm h, decodeZmm?_of_matches h]; rfl

private theorem decodeAvxRegW?_of_matches {aw : AvxWidth} {r : AvxReg aw} {nm : String}
    (h : xedAvxRegMatches r nm) : decodeAvxRegW? aw nm = some r := by
  cases r with
  | xmm m => dsimp only [decodeAvxRegW?]; rw [decodeXmm?_of_matches h]; rfl
  | ymm m => dsimp only [decodeAvxRegW?]; rw [decodeYmm?_of_matches h]; rfl
  | zmm m => dsimp only [decodeAvxRegW?]; rw [decodeZmm?_of_matches h]; rfl

private theorem decodeAvxRm?_of_matches [L : Labels] {memW : String} {aw : AvxWidth}
    {rm : AvxRegOrMem aw} {op : XedDecOp} {pc : Int64} {sz : Nat}
    (hvis : op.vis != "SUPP") (hclean : XedOpsClean [op])
    (h : xedAvxRmMatches memW rm op pc sz L.label!) :
    ∃ rm', decodeAvxRm? memW aw op = some rm' ∧ AvxRmAt ⟨pc, pc + Int64.ofNat sz⟩ L rm' rm := by
  cases rm with
  | avx r =>
    obtain ⟨nm, hreg, hm⟩ := h
    refine ⟨.avx r, ?_, rfl⟩
    dsimp only [decodeAvxRm?]; rw [hreg]
    change (AvxRegOrMem.avx <$> decodeAvxRegW? aw nm) = _
    rw [decodeAvxRegW?_of_matches hm]; rfl
  | mem a =>
    obtain ⟨m, hmem, hw, hm⟩ := h
    have hreg0 : op.reg? = none := (hclean op List.mem_cons_self hvis).1 (by rw [hmem]; rfl)
    obtain ⟨a', d, ha', hb, hi, hda, hd⟩ := decodeAddr?_of_matches hm
    refine ⟨.mem a', ?_, hb, hi, d, hda, hd⟩
    dsimp only [decodeAvxRm?]
    rw [hreg0, hw, beq_self_eq_true, ite_eq_left rfl, hmem]
    change (AvxRegOrMem.mem <$> decodeAddr? m) = _
    rw [ha']; rfl

private theorem decodeAvxWidth_of_pair {L : Labels} {memW : String} {aw : AvxWidth}
    {d : AvxDst aw} {s : AvxRegOrMem aw} {o0 o1 : XedDecOp} {pc : Int64} {sz : Nat}
    (hc0 : (o0.vis != "SUPP") = true ∧ XedOpsClean [o0])
    (hnotmm : match d, s with | .mem _, .mem _ => False | _, _ => True)
    (hd : xedAvxRmMatches memW d o0 pc sz L.label!)
    (hs : xedAvxRmMatches memW s o1 pc sz L.label!) :
    decodeAvxPairWidth? o0 o1 = some aw := by
  unfold decodeAvxPairWidth?
  cases d with
  | avx r =>
    obtain ⟨nm, hreg, hm0⟩ := hd
    rw [hreg, Option.bind_some, decodeAvxRegAny?_of_matches hm0]
  | mem _ =>
    cases s with
    | mem _ => exact False.elim hnotmm
    | avx r =>
      have hreg0 : o0.reg? = none :=
        (hc0.2 o0 List.mem_cons_self hc0.1).1 (by rcases hd with ⟨m, hm, _⟩; simp [hm])
      obtain ⟨nm, hreg, hm1⟩ := hs
      rw [hreg0, Option.bind_none, hreg, Option.bind_some, decodeAvxRegAny?_of_matches hm1]; rfl

private theorem decodeVexGprRm?_of_matches [L : Labels] {w : Width}
    {rm : RegOrMem w} {op : XedDecOp} {pc : Int64} {sz : Nat}
    (hvis : op.vis != "SUPP") (hclean : XedOpsClean [op])
    (h : xedVexGprRmMatches rm op pc sz L.label!) :
    ∃ rm', decodeVexGprRm? w op = some rm' ∧ RmAt ⟨pc, pc + Int64.ofNat sz⟩ L rm' rm ∧
      op.reg?.bind decodeXmm? = none := by
  cases rm with
  | reg r =>
    obtain ⟨nm, hreg, r64, rfl, rfl⟩ := h
    exact ⟨.reg (.low r64 w),
      by dsimp only [decodeVexGprRm?]; rw [hreg]
         change (RegOrMem.reg <$> decodeRegW? w (regName w r64)) = _
         rw [decodeRegW?_of_matches ⟨r64, rfl, rfl⟩]; rfl,
      rfl, by rw [hreg, Option.bind_some]; exact decodeXmm?_regName_none w r64⟩
  | mem a =>
    obtain ⟨m, hmem, hw, hm⟩ := h
    have hreg0 : op.reg? = none := (hclean op List.mem_cons_self hvis).1 (by rw [hmem]; rfl)
    obtain ⟨a', d, ha', hb, hi, hda, hd⟩ := decodeAddr?_of_matches hm
    have hwd : (if w == .W64 then "q" else "d") = op.width := hw.symm
    exact ⟨.mem a',
      by dsimp only [decodeVexGprRm?]; rw [hreg0, hwd, beq_self_eq_true, ite_eq_left rfl, hmem]
         change (RegOrMem.mem <$> decodeAddr? m) = _; rw [ha']; rfl,
      ⟨hb, hi, d, hda, hd⟩, by rw [hreg0]; rfl⟩

private theorem avxRm_interp_congr (L₁ L₂ : Labels) [AddressSize] {aw : AvxWidth}
    {p : Std.Rco Int64} {rm₁ rm₂ : AvxRegOrMem aw} (h : AvxRmAt p L₂ rm₁ rm₂)
    (s : MachineData) (checkAlign : Bool := false)
    {ret₁ ret₂ : BitVec aw.bits → MachineData → Effects}
    (hret : ∀ v s', ret₁ v s' = ret₂ v s') :
    @AvxRegOrMem.interp aw L₁ _ rm₁ s p ret₁ checkAlign =
    @AvxRegOrMem.interp aw L₂ _ rm₂ s p ret₂ checkAlign := by
  have hretEq : ret₁ = ret₂ := funext fun v => funext fun s' => hret v s'; subst hretEq
  cases rm₁ <;> cases rm₂
  · dsimp only [AvxRmAt] at h; subst h; rfl
  · cases h
  · cases h
  · rcases h with ⟨hb, hi, d, hd1, hd2⟩
    dsimp only [AvxRegOrMem.interp, AddrExpr.interp, ConstExpr.interp!]
    rw [hb, hi, hd1, ← hd2]; rfl

private theorem setAvxLegacy_congr (L₁ L₂ : Labels) [AddressSize] {aw : AvxWidth}
    {p : Std.Rco Int64} {rm₁ rm₂ : AvxRegOrMem aw} (h : AvxRmAt p L₂ rm₁ rm₂)
    (s : MachineData) (v : BitVec aw.bits) (next : MachineData → Effects)
    (checkAlign : Bool := false) :
    @MachineData.setAvxLegacy aw L₁ _ s rm₁ v p next checkAlign =
    @MachineData.setAvxLegacy aw L₂ _ s rm₂ v p next checkAlign := by
  cases rm₁ <;> cases rm₂
  · dsimp only [AvxRmAt] at h; subst h; rfl
  · cases h
  · cases h
  · rcases h with ⟨hb, hi, d, hd1, hd2⟩
    dsimp only [MachineData.setAvxLegacy, AddrExpr.interp, ConstExpr.interp!]
    rw [hb, hi, hd1, ← hd2]; rfl

private theorem setAvx_congr (L₁ L₂ : Labels) [AddressSize] {aw : AvxWidth}
    {p : Std.Rco Int64} {rm₁ rm₂ : AvxRegOrMem aw} (h : AvxRmAt p L₂ rm₁ rm₂)
    (s : MachineData) (v : BitVec aw.bits) (next : MachineData → Effects)
    (checkAlign : Bool := false) :
    @MachineData.setAvx aw L₁ _ s rm₁ v p next checkAlign =
    @MachineData.setAvx aw L₂ _ s rm₂ v p next checkAlign := by
  cases rm₁ <;> cases rm₂
  · dsimp only [AvxRmAt] at h; subst h; rfl
  · cases h
  · cases h
  · rcases h with ⟨hb, hi, d, hd1, hd2⟩
    dsimp only [MachineData.setAvx, AddrExpr.interp, ConstExpr.interp!]
    rw [hb, hi, hd1, ← hd2]; rfl

private theorem decodeVexGprRmAny?_of_matches [L : Labels] {w : Width}
    (hw : w = .W32 ∨ w = .W64) {rm : RegOrMem w} {op : XedDecOp} {pc : Int64} {sz : Nat}
    (hvis : op.vis != "SUPP") (hclean : XedOpsClean [op])
    (h : xedVexGprRmMatches rm op pc sz L.label!) :
    ∃ rm', decodeVexGprRmAny? op = some ⟨w, rm'⟩ ∧ RmAt ⟨pc, pc + Int64.ofNat sz⟩ L rm' rm := by
  cases rm with
  | reg r =>
    obtain ⟨nm, hreg, r64, rfl, rfl⟩ := h
    rcases hw with rfl | rfl <;>
      exact ⟨.reg (.low r64 _),
        by dsimp only [decodeVexGprRmAny?]; rw [hreg]; dsimp only
           rw [decodeRegAny?_regName], rfl⟩
  | mem a =>
    obtain ⟨m, hmem, hwd, hm⟩ := h
    have hreg0 : op.reg? = none := (hclean op List.mem_cons_self hvis).1 (by rw [hmem]; rfl)
    obtain ⟨a', d, ha', hb, hi, hda, hd⟩ := decodeAddr?_of_matches hm
    rcases hw with rfl | rfl
    · exact ⟨.mem a',
        by dsimp only [decodeVexGprRmAny?]; rw [hreg0, hwd]; dsimp only
           rw [hmem, Option.bind_some, ha']; rfl,
        ⟨hb, hi, d, hda, hd⟩⟩
    · exact ⟨.mem a',
        by dsimp only [decodeVexGprRmAny?]; rw [hreg0, hwd]; dsimp only
           rw [hmem, Option.bind_some, ha']; rfl,
        ⟨hb, hi, d, hda, hd⟩⟩

private theorem avxRm_interp64_congr (L₁ L₂ : Labels) [AddressSize] {aw : AvxWidth}
    {p : Std.Rco Int64} {rm₁ rm₂ : AvxRegOrMem aw} (h : AvxRmAt p L₂ rm₁ rm₂)
    (s : MachineData) {ret₁ ret₂ : BitVec 64 → MachineData → Effects}
    (hret : ∀ v s', ret₁ v s' = ret₂ v s') :
    @AvxRegOrMem.interp64 aw L₁ _ rm₁ s p ret₁ =
    @AvxRegOrMem.interp64 aw L₂ _ rm₂ s p ret₂ := by
  have hretEq : ret₁ = ret₂ := funext fun v => funext fun s' => hret v s'; subst hretEq
  cases rm₁ <;> cases rm₂
  · dsimp only [AvxRmAt] at h; subst h; rfl
  · cases h
  · cases h
  · rcases h with ⟨hb, hi, d, hd1, hd2⟩
    dsimp only [AvxRegOrMem.interp64, AddrExpr.interp, ConstExpr.interp!]
    rw [hb, hi, hd1, ← hd2]; rfl

private theorem xedMatches_elim {x : XedDecodedInst} {inst : Instr}
    {pc : Int64} {sz : Nat} {labels : Kraken.Label → Int64} {α : Prop}
    (hm : XedMatchesKraken x inst pc sz labels)
    (heq : XedMatchesKraken x inst pc sz labels = (x.len = sz ∧ xedPrefixOk x inst ∧ False)) :
    α := (heq.mp hm).2.2.elim

private theorem xedMatches_and {x : XedDecodedInst} {inst : Instr}
    {pc : Int64} {sz : Nat} {labels : Kraken.Label → Int64} {A B : Prop}
    (hm : XedMatchesKraken x inst pc sz labels)
    (heq : XedMatchesKraken x inst pc sz labels = (x.len = sz ∧ xedPrefixOk x inst ∧ A ∧ B)) :
    A ∧ B := (heq.mp hm).2.2

private theorem xedMatches_f3_1 {x : XedDecodedInst} {inst : Instr}
    {pc : Int64} {sz : Nat} {labels : Kraken.Label → Int64} {ic : String} {R : Prop} {b : Bool}
    (hm : XedMatchesKraken x inst pc sz labels)
    (heq : XedMatchesKraken x inst pc sz labels =
      (x.len = sz ∧ xedPrefixOk x inst ∧ x.iclass = ic ∧ R))
    (hb : iclassUsesF3 ic = b) : iclassUsesF3 x.iclass = b := by
  rw [(heq.mp hm).2.2.1]; exact hb

private theorem xedMatches_f3_2 {x : XedDecodedInst} {inst : Instr}
    {pc : Int64} {sz : Nat} {labels : Kraken.Label → Int64} {Q R : Prop} {ic : String} {b : Bool}
    (hm : XedMatchesKraken x inst pc sz labels)
    (heq : XedMatchesKraken x inst pc sz labels =
      (x.len = sz ∧ xedPrefixOk x inst ∧ Q ∧ x.iclass = ic ∧ R))
    (hb : iclassUsesF3 ic = b) : iclassUsesF3 x.iclass = b := by
  rw [(heq.mp hm).2.2.2.1]; exact hb

public theorem iclassUsesF3_avx_of_xedMatches {x : XedDecodedInst} {az : Width} {aw : AvxWidth}
    {op : AvxOperation aw} {pc : Int64} {sz : Nat} {labels : Kraken.Label → Int64}
    (hm : XedMatchesKraken x (.avx az aw op) pc sz labels) :
    iclassUsesF3 x.iclass = xedUsesF3 (.avx az aw op) := by
  cases az with
  | W8 | W16 | W32 => exact xedMatches_elim hm rfl
  | W64 =>
    cases op with
    | movups _ _ | movaps _ _ | movdqu _ _ | movdqa _ _ | addps _ _ | subps _ _
    | pshufb _ _ | sha256rnds2 _ _ | sha256msg1 _ _ | sha256msg2 _ _
    | pshufd _ _ _ | palignr _ _ _ | pblendw _ _ _ | vzeroupper =>
      cases aw with
      | W256 | W512 => exact xedMatches_elim hm rfl
      | W128 => exact xedMatches_f3_1 hm rfl rfl
    | padd lw _ _ =>
      cases aw with
      | W256 | W512 => exact xedMatches_elim hm rfl
      | W128 => cases lw with
        | W32 => exact xedMatches_f3_1 hm rfl rfl
        | _ => exact xedMatches_elim hm rfl
    | vmovups _ _ | vmovdqu _ _ =>
      cases aw <;> exact xedMatches_f3_2 hm rfl rfl
    | vpadd lw _ _ _ =>
      cases lw with
      | W32 => cases aw <;> exact xedMatches_f3_2 hm rfl rfl
      | _ => cases aw <;> exact xedMatches_elim hm rfl
    | vpsrl lw d s cnt =>
      cases lw with
      | W32 =>
        cases cnt with
        | imm8 _ => cases aw <;> exact xedMatches_f3_2 hm rfl rfl
        | regOrMem _ => cases aw <;> exact xedMatches_elim hm rfl
      | W64 =>
        cases d with
        | mem _ => cases aw <;> exact xedMatches_elim hm rfl
        | avx _ => cases s with
          | mem _ => cases aw <;> exact xedMatches_elim hm rfl
          | avx _ => cases cnt with
            | regOrMem _ => cases aw <;> exact xedMatches_elim hm rfl
            | imm8 _ => cases aw with
              | W128 | W256 => exact xedMatches_f3_2 hm rfl rfl
              | W512 => exact xedMatches_f3_1 hm rfl rfl
      | _ => cases aw <;> exact xedMatches_elim hm rfl
    | vpsll lw d s cnt =>
      cases lw with
      | W64 =>
        cases d with
        | mem _ => cases aw <;> exact xedMatches_elim hm rfl
        | avx _ => cases s with
          | mem _ => cases aw <;> exact xedMatches_elim hm rfl
          | avx _ => cases cnt with
            | regOrMem _ => cases aw <;> exact xedMatches_elim hm rfl
            | imm8 _ => cases aw with
              | W128 | W256 => exact xedMatches_f3_2 hm rfl rfl
              | W512 => exact xedMatches_f3_1 hm rfl rfl
      | _ => cases aw <;> exact xedMatches_elim hm rfl
    | vmovIn n dst _ =>
      cases aw with | W256 | W512 => exact xedMatches_elim hm rfl | W128 =>
      cases dst with | xmm _ =>
      rcases (xedMatches_and hm rfl).1 with rfl | rfl <;> exact xedMatches_f3_2 hm rfl rfl
    | vmovOut n _ src =>
      cases aw with | W256 | W512 => exact xedMatches_elim hm rfl | W128 =>
      cases src with | xmm _ =>
      rcases (xedMatches_and hm rfl).1 with rfl | rfl <;> exact xedMatches_f3_2 hm rfl rfl
    | vmovq dst src =>
      cases aw with | W256 | W512 => exact xedMatches_elim hm rfl | W128 =>
      cases dst with | xmm _ => cases src with | xmm _ =>
      exact xedMatches_f3_1 hm rfl rfl
    | vaddsd rd r1 _ | vsubsd rd r1 _ | vmulsd rd r1 _ | vdivsd rd r1 _
    | vsqrtsd rd r1 _ | vfmadd231sd rd r1 _ =>
      cases aw with | W256 | W512 => exact xedMatches_elim hm rfl | W128 =>
      cases rd with | xmm _ => cases r1 with | xmm _ =>
      exact xedMatches_f3_1 hm rfl rfl
    | vucomisd r1 _ =>
      cases aw with | W256 | W512 => exact xedMatches_elim hm rfl | W128 =>
      cases r1 with | xmm _ =>
      exact xedMatches_f3_1 hm rfl rfl
    | vcvtsi2sd _ rd r1 _ =>
      cases aw with | W256 | W512 => exact xedMatches_elim hm rfl | W128 =>
      cases rd with | xmm _ => cases r1 with | xmm _ =>
      exact xedMatches_f3_2 hm rfl rfl
    | vcvttsd2si _ _ _ =>
      cases aw with | W256 | W512 => exact xedMatches_elim hm rfl | W128 =>
      exact xedMatches_f3_2 hm rfl rfl
    | vpand d s1 _ | vpxor d s1 _ =>
      cases d with
      | mem _ => cases aw <;> exact xedMatches_elim hm rfl
      | avx _ => cases s1 with
        | mem _ => cases aw <;> exact xedMatches_elim hm rfl
        | avx _ => cases aw <;> exact xedMatches_f3_2 hm rfl rfl
    | vpcmpeq lw d s1 _ =>
      cases lw with
      | W32 => cases d with
        | mem _ => cases aw <;> exact xedMatches_elim hm rfl
        | avx _ => cases s1 with
          | mem _ => cases aw <;> exact xedMatches_elim hm rfl
          | avx _ => cases aw <;> exact xedMatches_f3_2 hm rfl rfl
      | _ => cases aw <;> exact xedMatches_elim hm rfl
    | vunpcklpd _ _ _ | vunpckhpd _ _ _ =>
      cases aw <;> exact xedMatches_f3_2 hm rfl rfl
    | vaddpd _ _ _ | vsubpd _ _ _ | vmulpd _ _ _ | vfmadd231pd _ _ _ =>
      cases aw with
      | W128 | W256 => exact xedMatches_f3_2 hm rfl rfl
      | W512 => exact xedMatches_f3_1 hm rfl rfl
    | vmovdqu32 _ _ | vmovupd _ _ | vpandq _ _ _ | vpxorq _ _ _ =>
      cases aw with
      | W128 | W256 => exact xedMatches_elim hm rfl
      | W512 => exact xedMatches_f3_1 hm rfl rfl
    | vpternlog lw _ _ _ _ =>
      cases lw with
      | W32 => cases aw with
        | W128 | W256 => exact xedMatches_elim hm rfl
        | W512 => exact xedMatches_f3_1 hm rfl rfl
      | _ => cases aw <;> exact xedMatches_elim hm rfl
    | vbroadcastsd rd _ =>
      cases aw with
      | W128 => exact xedMatches_elim hm rfl
      | W256 => cases rd with | ymm _ => exact xedMatches_f3_1 hm rfl rfl
      | W512 => cases rd with | zmm _ => exact xedMatches_f3_1 hm rfl rfl
    | vcvtps2pd rd _ =>
      cases aw with
      | W128 | W512 => exact xedMatches_elim hm rfl
      | W256 => cases rd with | ymm _ => exact xedMatches_f3_1 hm rfl rfl
    | vinsertf128 rd r1 _ _ =>
      cases aw with | W128 | W512 => exact xedMatches_elim hm rfl | W256 =>
      cases rd with | ymm _ => cases r1 with | ymm _ =>
      exact xedMatches_f3_1 hm rfl rfl
    | vextractf128 _ rs _ =>
      cases aw with | W128 | W512 => exact xedMatches_elim hm rfl | W256 =>
      cases rs with | ymm _ => exact xedMatches_f3_1 hm rfl rfl
    | vinsertf64x4 rd r1 _ _ =>
      cases aw with | W128 | W256 => exact xedMatches_elim hm rfl | W512 =>
      cases rd with | zmm _ => cases r1 with | zmm _ =>
      exact xedMatches_f3_1 hm rfl rfl
    | vextractf64x4 _ rs _ =>
      cases aw with | W128 | W256 => exact xedMatches_elim hm rfl | W512 =>
      cases rs with | zmm _ => exact xedMatches_f3_1 hm rfl rfl
    | _ => cases aw <;> exact xedMatches_elim hm rfl

private theorem decodeAvxBody_of_ic {x : XedDecodedInst} {ic : String}
    {ops : List XedDecOp} {osz p66 : Nat} {evexOk : Bool} {step : DecodedX64Step}
    (hic : x.iclass = ic)
    (hops : x.ops.filter (fun o => o.vis != "SUPP") = ops)
    (hosz : x.env.get "OSZ" = osz)
    (hp66 : x.env.get "PREFIX66" = p66)
    (hev : (x.env.get "ZEROING" == 0 && x.env.get "BCRC" == 0) = evexOk)
    (hres : decodeAvxBodyIc ic x.len ops osz p66 evexOk = some step)
    (hclean : guardDirClean step = some step) :
    decodeAvxBody x (x.ops.filter (fun o => o.vis != "SUPP"))
      (x.env.get "OSZ") (x.env.get "PREFIX66") >>= guardDirClean = some step := by
  unfold decodeAvxBody; rw [hic, hops, hosz, hp66, hev, hres]; exact hclean

private theorem evexOk_of_eq {x : XedDecodedInst}
    (hz0 : x.env.get "ZEROING" = 0) (hbc0 : x.env.get "BCRC" = 0) :
    (x.env.get "ZEROING" == 0 && x.env.get "BCRC" == 0) = true := by
  rw [hz0, hbc0]; rfl

private theorem mem_avxBodyIclasses_of_eq {x : XedDecodedInst} {ic : String}
    (hic : x.iclass = ic) (hmem : ic ∈ avxBodyIclasses) :
    x.iclass ∈ avxBodyIclasses := hic ▸ hmem

private theorem obind_eq {α β : Type} {o : Option α} {a : α} {f : α → Option β} {r : Option β}
    (h1 : o = some a) (h2 : f a = r) : (o >>= f) = r := by rw [h1]; exact h2

private theorem obind2_eq {α β γ : Type} {o1 : Option α} {a : α} {o2 : Option β} {b : β}
    {f : α → β → Option γ} {r : Option γ}
    (h1 : o1 = some a) (h2 : o2 = some b) (h3 : f a b = r) :
    (do let x ← o1; let y ← o2; f x y) = r := by rw [h1, h2]; exact h3

private theorem obind3_eq {α β γ δ : Type} {o1 : Option α} {a : α} {o2 : Option β} {b : β}
    {o3 : Option γ} {c : γ} {f : α → β → γ → Option δ} {r : Option δ}
    (h1 : o1 = some a) (h2 : o2 = some b) (h3 : o3 = some c) (h4 : f a b c = r) :
    (do let x ← o1; let y ← o2; let z ← o3; f x y z) = r := by rw [h1, h2, h3]; exact h4

private inductive AvxMovTag | movups | movaps | movdqu | movdqa
private def AvxMovTag.toOp : AvxMovTag → AvxDst .W128 → AvxRegOrMem .W128 → AvxOperation .W128
  | .movups => .movups | .movaps => .movaps | .movdqu => .movdqu | .movdqa => .movdqa
private def AvxMovTag.memW : AvxMovTag → String
  | .movups | .movaps => "ps" | .movdqu | .movdqa => "dq"
private def AvxMovTag.ic : AvxMovTag → String
  | .movups => "MOVUPS" | .movaps => "MOVAPS" | .movdqu => "MOVDQU" | .movdqa => "MOVDQA"

private theorem decAvxMov128 (L : Labels) {x : XedDecodedInst} {pc : Int64} (t : AvxMovTag)
    {d : AvxDst .W128} {s : AvxRegOrMem .W128} (hc : XedOpsClean x.ops) (hic : x.iclass = t.ic)
    (hosz : x.env.get "OSZ" = 0) (hp66 : t = .movdqa → x.env.get "PREFIX66" = 1)
    {o0 o1 : XedDecOp}
    (hops : x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1])
    (hd : xedAvxRmMatches t.memW d o0 pc x.len L.label!)
    (hs : xedAvxRmMatches t.memW s o1 pc x.len L.label!) :
    ∃ dec : DecodedX64Step,
      decodeAvxBody x (x.ops.filter (fun o => o.vis != "SUPP"))
        (x.env.get "OSZ") (x.env.get "PREFIX66") >>= guardDirClean = some dec ∧
      x.iclass ∈ avxBodyIclasses ∧ dec.len = x.len ∧
      ∀ st next jmp,
        @Instr.interp (decLabels dec pc) dec.instr st ⟨pc, pc + Int64.ofNat x.len⟩ next jmp =
        @Instr.interp L (.avx .W64 .W128 (t.toOp d s)) st
          ⟨pc, pc + Int64.ofNat x.len⟩ next jmp := by
  have hc0 := op_clean_of_filter hc (hops ▸ List.mem_cons_self)
  have hc1 := op_clean_of_filter hc (hops ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨d', hd', hda⟩ :=
    @decodeAvxRm?_of_matches L t.memW .W128 d o0 pc x.len hc0.1 hc0.2 hd
  obtain ⟨s', hs', hsa⟩ :=
    @decodeAvxRm?_of_matches L t.memW .W128 s o1 pc x.len hc1.1 hc1.2 hs
  refine ⟨{ len := x.len, instr := .avx .W64 .W128 (t.toOp d' s') }, ?_, ?_, rfl,
    fun st next _ => ?_⟩
  · have hic_eq : decodeAvxBodyIc t.ic x.len [o0, o1] 0 (x.env.get "PREFIX66")
        (x.env.get "ZEROING" == 0 && x.env.get "BCRC" == 0) =
        (do let d ← decodeAvxRm? t.memW .W128 o0; let s ← decodeAvxRm? t.memW .W128 o1
            some { len := x.len, instr := .avx .W64 .W128 (t.toOp d s) }) := by
      cases t with
      | movups | movaps | movdqu => rfl
      | movdqa => rw [hp66 rfl]; rfl
    exact decodeAvxBody_of_ic hic hops hosz rfl rfl (hic_eq.trans (obind2_eq hd' hs' rfl))
      (by cases t <;> rfl)
  · exact mem_avxBodyIclasses_of_eq hic (by cases t <;> decide)
  · cases t <;> (
      dsimp only [Instr.interp, AvxOperation.interp, AvxMovTag.toOp]; congr 1; funext _
      exact @avxRm_interp_congr (decLabels _ pc) L ⟨.W64⟩ .W128 ⟨pc, pc + Int64.ofNat x.len⟩
        s' s hsa st _ _ _ (fun v st' =>
          @setAvxLegacy_congr (decLabels _ pc) L ⟨.W64⟩ .W128 ⟨pc, pc + Int64.ofNat x.len⟩
            d' d hda st' v next _))

private inductive AvxBinTag | paddd | pshufb | sha256rnds2 | sha256msg1 | sha256msg2
private def AvxBinTag.toOp : AvxBinTag → AvxDst .W128 → AvxRegOrMem .W128 → AvxOperation .W128
  | .paddd => .padd .W32 | .pshufb => .pshufb | .sha256rnds2 => .sha256rnds2
  | .sha256msg1 => .sha256msg1 | .sha256msg2 => .sha256msg2
private def AvxBinTag.ic : AvxBinTag → String
  | .paddd => "PADDD" | .pshufb => "PSHUFB" | .sha256rnds2 => "SHA256RNDS2"
  | .sha256msg1 => "SHA256MSG1" | .sha256msg2 => "SHA256MSG2"

private theorem decAvxBin128 (L : Labels) {x : XedDecodedInst} {pc : Int64} (t : AvxBinTag)
    {m : RegMm} {s : AvxRegOrMem .W128} (hc : XedOpsClean x.ops) (hic : x.iclass = t.ic)
    (hosz : x.env.get "OSZ" = 0) (hp66 : t = .paddd ∨ t = .pshufb → x.env.get "PREFIX66" = 1)
    {o0 o1 : XedDecOp}
    (hops : x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1])
    (hm0 : ∃ nm, o0.reg? = some nm ∧ xedXmmRegMatches m nm)
    (hs : xedAvxRmMatches "dq" s o1 pc x.len L.label!) :
    ∃ dec : DecodedX64Step,
      decodeAvxBody x (x.ops.filter (fun o => o.vis != "SUPP"))
        (x.env.get "OSZ") (x.env.get "PREFIX66") >>= guardDirClean = some dec ∧
      x.iclass ∈ avxBodyIclasses ∧ dec.len = x.len ∧
      ∀ st next jmp,
        @Instr.interp (decLabels dec pc) dec.instr st ⟨pc, pc + Int64.ofNat x.len⟩ next jmp =
        @Instr.interp L (.avx .W64 .W128 (t.toOp (.avx (.xmm m)) s)) st
          ⟨pc, pc + Int64.ofNat x.len⟩ next jmp := by
  obtain ⟨nm0, hr0, hm0⟩ := hm0
  have hc1 := op_clean_of_filter hc (hops ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨s', hs', hsa⟩ := @decodeAvxRm?_of_matches L "dq" .W128 s o1 pc x.len hc1.1 hc1.2 hs
  refine ⟨{ len := x.len, instr := .avx .W64 .W128 (t.toOp (.avx (.xmm m)) s') }, ?_, ?_, rfl,
    fun st next _ => ?_⟩
  · have hic_eq : decodeAvxBodyIc t.ic x.len [o0, o1] 0 (x.env.get "PREFIX66")
        (x.env.get "ZEROING" == 0 && x.env.get "BCRC" == 0) =
        (do let nm0 ← o0.reg?; let rd ← decodeXmm? nm0; let s ← decodeAvxRm? "dq" .W128 o1
            some { len := x.len, instr := .avx .W64 .W128 (t.toOp (.avx (.xmm rd)) s) }) := by
      cases t with
      | paddd => rw [hp66 (Or.inl rfl)]; rfl
      | pshufb => rw [hp66 (Or.inr rfl)]; rfl
      | sha256rnds2 | sha256msg1 | sha256msg2 => rfl
    exact decodeAvxBody_of_ic hic hops hosz rfl rfl
      (hic_eq.trans (obind_eq hr0 (obind2_eq (decodeXmm?_of_matches hm0) hs' rfl)))
      (by cases t <;> rfl)
  · exact mem_avxBodyIclasses_of_eq hic (by cases t <;> decide)
  · cases t <;> (
      dsimp only [Instr.interp, AvxOperation.interp, AvxBinTag.toOp]; congr 1; funext _
      exact @avxRm_interp_congr (decLabels _ pc) L ⟨.W64⟩ .W128 ⟨pc, pc + Int64.ofNat x.len⟩
        s' s hsa st true _ _ (fun _ _ => rfl))

private inductive AvxImmTag | pshufd | palignr | pblendw
private def AvxImmTag.toOp : AvxImmTag → AvxDst .W128 → AvxRegOrMem .W128 → ConstExpr →
    AvxOperation .W128
  | .pshufd => .pshufd | .palignr => .palignr | .pblendw => .pblendw
private def AvxImmTag.ic : AvxImmTag → String
  | .pshufd => "PSHUFD" | .palignr => "PALIGNR" | .pblendw => "PBLENDW"

private theorem decAvxImm128 (L : Labels) {x : XedDecodedInst} {pc : Int64} (t : AvxImmTag)
    {m : RegMm} {s : AvxRegOrMem .W128} {imm : ConstExpr} (hc : XedOpsClean x.ops)
    (hic : x.iclass = t.ic) (hosz : x.env.get "OSZ" = 0) (hp66 : x.env.get "PREFIX66" = 1)
    {o0 o1 o2 : XedDecOp} {n : Int}
    (hops : x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1, o2])
    (hm0 : ∃ nm, o0.reg? = some nm ∧ xedXmmRegMatches m nm)
    (hs : xedAvxRmMatches "dq" s o1 pc x.len L.label!)
    (hev : evalConstInt imm = .ok n) (hlo : 0 ≤ n) (hhi : n < 256)
    (himm : o2.imm? = some n.toNat) :
    ∃ dec : DecodedX64Step,
      decodeAvxBody x (x.ops.filter (fun o => o.vis != "SUPP"))
        (x.env.get "OSZ") (x.env.get "PREFIX66") >>= guardDirClean = some dec ∧
      x.iclass ∈ avxBodyIclasses ∧ dec.len = x.len ∧
      ∀ st next jmp,
        @Instr.interp (decLabels dec pc) dec.instr st ⟨pc, pc + Int64.ofNat x.len⟩ next jmp =
        @Instr.interp L (.avx .W64 .W128 (t.toOp (.avx (.xmm m)) s imm)) st
          ⟨pc, pc + Int64.ofNat x.len⟩ next jmp := by
  obtain ⟨nm0, hr0, hm0⟩ := hm0
  have hc1 := op_clean_of_filter hc (hops ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨s', hs', hsa⟩ := @decodeAvxRm?_of_matches L "dq" .W128 s o1 pc x.len hc1.1 hc1.2 hs
  have hceq := evalConstInt_u8_eq L ⟨pc, pc + Int64.ofNat x.len⟩ hev hlo hhi
  refine ⟨{ len := x.len,
            instr := .avx .W64 .W128 (t.toOp (.avx (.xmm m)) s' (.int64 (Int64.ofNat n.toNat))) },
    ?_, ?_, rfl, fun st next _ => ?_⟩
  · have hic_eq : decodeAvxBodyIc t.ic x.len [o0, o1, o2] 0 1
        (x.env.get "ZEROING" == 0 && x.env.get "BCRC" == 0) =
        (do let nm0 ← o0.reg?; let rd ← decodeXmm? nm0; let s ← decodeAvxRm? "dq" .W128 o1
            let n ← o2.imm?
            some { len := x.len,
                   instr := .avx .W64 .W128
                     (t.toOp (.avx (.xmm rd)) s (.int64 (Int64.ofNat n))) }) := by
      cases t <;> rfl
    exact decodeAvxBody_of_ic hic hops hosz hp66 rfl
      (hic_eq.trans (obind_eq hr0 (obind3_eq (decodeXmm?_of_matches hm0) hs' himm rfl)))
      (by cases t <;> rfl)
  · exact mem_avxBodyIclasses_of_eq hic (by cases t <;> decide)
  · cases t <;> (
      dsimp only [Instr.interp, AvxOperation.interp, AvxImmTag.toOp]; congr 1; funext _
      exact @avxRm_interp_congr (decLabels _ pc) L ⟨.W64⟩ .W128 ⟨pc, pc + Int64.ofNat x.len⟩
        s' s hsa st true _ _ (fun _ _ => by dsimp only [ConstExpr.interp!]; rw [hceq]; rfl))

private theorem decVmovPair (L : Labels) {x : XedDecodedInst} {pc : Int64} (isUps : Bool)
    {aw : AvxWidth} {d : AvxDst aw} {s : AvxRegOrMem aw} (hc : XedOpsClean x.ops)
    (hic : x.iclass = if isUps then "VMOVUPS" else "VMOVDQU") (hosz : x.env.get "OSZ" = 0)
    (hnotmm : match d, s with | .mem _, .mem _ => False | _, _ => True)
    {o0 o1 : XedDecOp} (hops : x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1])
    (hd : xedAvxRmMatches (if aw == .W256 then "qq" else "dq") d o0 pc x.len L.label!)
    (hs : xedAvxRmMatches (if aw == .W256 then "qq" else "dq") s o1 pc x.len L.label!) :
    let mk {w : AvxWidth} (a : AvxDst w) (b : AvxRegOrMem w) : AvxOperation w :=
      if isUps then .vmovups a b else .vmovdqu a b
    ∃ dec : DecodedX64Step,
      decodeAvxBody x (x.ops.filter (fun o => o.vis != "SUPP"))
        (x.env.get "OSZ") (x.env.get "PREFIX66") >>= guardDirClean = some dec ∧
      x.iclass ∈ avxBodyIclasses ∧ dec.len = x.len ∧
      ∀ st next jmp,
        @Instr.interp (decLabels dec pc) dec.instr st ⟨pc, pc + Int64.ofNat x.len⟩ next jmp =
        @Instr.interp L (.avx .W64 aw (mk d s)) st ⟨pc, pc + Int64.ofNat x.len⟩ next jmp := by
  intro mk
  have hc0 := op_clean_of_filter hc (hops ▸ List.mem_cons_self)
  have hc1 := op_clean_of_filter hc (hops ▸ List.mem_cons_of_mem _ List.mem_cons_self)
  obtain ⟨d', hd', hda⟩ := @decodeAvxRm?_of_matches L _ aw d o0 pc x.len hc0.1 hc0.2 hd
  obtain ⟨s', hs', hsa⟩ := @decodeAvxRm?_of_matches L _ aw s o1 pc x.len hc1.1 hc1.2 hs
  have hawDet := decodeAvxWidth_of_pair (L := L) hc0 hnotmm hd hs
  refine ⟨{ len := x.len, instr := .avx .W64 aw (mk d' s') }, ?_, ?_, rfl, fun st next _ => ?_⟩
  · have hic_eq : decodeAvxBodyIc (if isUps then "VMOVUPS" else "VMOVDQU") x.len [o0, o1] 0
        (x.env.get "PREFIX66") (x.env.get "ZEROING" == 0 && x.env.get "BCRC" == 0) =
        (do let aw ← decodeAvxPairWidth? o0 o1; let memW := if aw == .W256 then "qq" else "dq"
            let d ← decodeAvxRm? memW aw o0; let s ← decodeAvxRm? memW aw o1
            some { len := x.len, instr := .avx .W64 aw (mk d s) }) := by
      cases isUps <;> rfl
    exact decodeAvxBody_of_ic hic hops hosz rfl rfl
      (hic_eq.trans (obind_eq hawDet (obind2_eq hd' hs' rfl))) (by cases isUps <;> rfl)
  · exact mem_avxBodyIclasses_of_eq hic (by cases isUps <;> decide)
  · cases isUps
    · dsimp only [mk]; rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
      dsimp only [Instr.interp, AvxOperation.interp]; congr 1; funext _
      exact @avxRm_interp_congr (decLabels _ pc) L ⟨.W64⟩ aw ⟨pc, pc + Int64.ofNat x.len⟩
        s' s hsa st false _ _ (fun v st' =>
          @setAvx_congr (decLabels _ pc) L ⟨.W64⟩ aw ⟨pc, pc + Int64.ofNat x.len⟩
            d' d hda st' v next false)
    · dsimp only [mk]; rw [ite_eq_left rfl, ite_eq_left rfl]
      dsimp only [Instr.interp, AvxOperation.interp]; congr 1; funext _
      exact @avxRm_interp_congr (decLabels _ pc) L ⟨.W64⟩ aw ⟨pc, pc + Int64.ofNat x.len⟩
        s' s hsa st false _ _ (fun v st' =>
          @setAvx_congr (decLabels _ pc) L ⟨.W64⟩ aw ⟨pc, pc + Int64.ofNat x.len⟩
            d' d hda st' v next false)

private inductive AvxF64Tag | vaddsd | vsubsd | vmulsd | vdivsd | vsqrtsd | vfmadd231sd
private def AvxF64Tag.toOp : AvxF64Tag →
    AvxReg .W128 → AvxReg .W128 → AvxRegOrMem .W128 → AvxOperation .W128
  | .vaddsd => .vaddsd | .vsubsd => .vsubsd | .vmulsd => .vmulsd
  | .vdivsd => .vdivsd | .vsqrtsd => .vsqrtsd | .vfmadd231sd => .vfmadd231sd
private def AvxF64Tag.ic : AvxF64Tag → String
  | .vaddsd => "VADDSD" | .vsubsd => "VSUBSD" | .vmulsd => "VMULSD"
  | .vdivsd => "VDIVSD" | .vsqrtsd => "VSQRTSD" | .vfmadd231sd => "VFMADD231SD"

private theorem decAvxF64Scalar3 (L : Labels) {x : XedDecodedInst} {pc : Int64} (t : AvxF64Tag)
    {rd r1 : RegMm} {s2 : AvxRegOrMem .W128} (hc : XedOpsClean x.ops)
    (hic : x.iclass = t.ic) (hosz : x.env.get "OSZ" = 0)
    {o0 o1 o2 : XedDecOp}
    (hops : x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1, o2])
    (hm0 : ∃ nm, o0.reg? = some nm ∧ xedXmmRegMatches rd nm)
    (hm1 : ∃ nm, o1.reg? = some nm ∧ xedXmmRegMatches r1 nm)
    (hs2 : xedAvxRmMatches "q" s2 o2 pc x.len L.label!) :
    ∃ dec : DecodedX64Step,
      decodeAvxBody x (x.ops.filter (fun o => o.vis != "SUPP"))
        (x.env.get "OSZ") (x.env.get "PREFIX66") >>= guardDirClean = some dec ∧
      x.iclass ∈ avxBodyIclasses ∧ dec.len = x.len ∧
      ∀ st next jmp,
        @Instr.interp (decLabels dec pc) dec.instr st ⟨pc, pc + Int64.ofNat x.len⟩ next jmp =
        @Instr.interp L (.avx .W64 .W128 (t.toOp (.xmm rd) (.xmm r1) s2)) st
          ⟨pc, pc + Int64.ofNat x.len⟩ next jmp := by
  obtain ⟨nm0, hr0, hm0⟩ := hm0
  obtain ⟨nm1, hr1, hm1⟩ := hm1
  have hc2 := op_clean_of_filter hc
    (hops ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨s2', hs2', hsa2⟩ := @decodeAvxRm?_of_matches L "q" .W128 s2 o2 pc x.len hc2.1 hc2.2 hs2
  refine ⟨{ len := x.len, instr := .avx .W64 .W128 (t.toOp (.xmm rd) (.xmm r1) s2') },
    ?_, ?_, rfl, fun st next _ => ?_⟩
  · have hic_eq : decodeAvxBodyIc t.ic x.len [o0, o1, o2] 0 (x.env.get "PREFIX66")
        (x.env.get "ZEROING" == 0 && x.env.get "BCRC" == 0) =
        (do let nm0 ← o0.reg?; let rd ← decodeXmm? nm0
            let nm1 ← o1.reg?; let r1 ← decodeXmm? nm1; let s2 ← decodeAvxRm? "q" .W128 o2
            some { len := x.len,
                   instr := .avx .W64 .W128 (t.toOp (.xmm rd) (.xmm r1) s2) }) := by
      cases t <;> rfl
    exact decodeAvxBody_of_ic hic hops hosz rfl rfl (hic_eq.trans
      (obind_eq hr0 (obind_eq (decodeXmm?_of_matches hm0)
        (obind_eq hr1 (obind2_eq (decodeXmm?_of_matches hm1) hs2' rfl))))) (by cases t <;> rfl)
  · exact mem_avxBodyIclasses_of_eq hic (by cases t <;> decide)
  · cases t <;> (
      dsimp only [Instr.interp, AvxOperation.interp, AvxF64Tag.toOp]; congr 1; funext _
      exact @avxRm_interp64_congr (decLabels _ pc) L ⟨.W64⟩ .W128 ⟨pc, pc + Int64.ofNat x.len⟩
        s2' s2 hsa2 st _ _ (fun _ _ => rfl))

private inductive AvxPd3Tag
  | vpand | vpxor | vpcmpeqd | vaddpd | vsubpd | vmulpd | vfmadd231pd | vunpcklpd | vunpckhpd
private def AvxPd3Tag.toOp {aw : AvxWidth} : AvxPd3Tag →
    AvxReg aw → AvxReg aw → AvxRegOrMem aw → AvxOperation aw
  | .vpand => fun rd r1 s2 => .vpand (.avx rd) (.avx r1) s2
  | .vpxor => fun rd r1 s2 => .vpxor (.avx rd) (.avx r1) s2
  | .vpcmpeqd => fun rd r1 s2 => .vpcmpeq .W32 (.avx rd) (.avx r1) s2
  | .vaddpd => .vaddpd | .vsubpd => .vsubpd | .vmulpd => .vmulpd
  | .vfmadd231pd => .vfmadd231pd | .vunpcklpd => .vunpcklpd | .vunpckhpd => .vunpckhpd
private def AvxPd3Tag.ic : AvxPd3Tag → String
  | .vpand => "VPAND" | .vpxor => "VPXOR" | .vpcmpeqd => "VPCMPEQD"
  | .vaddpd => "VADDPD" | .vsubpd => "VSUBPD" | .vmulpd => "VMULPD"
  | .vfmadd231pd => "VFMADD231PD" | .vunpcklpd => "VUNPCKLPD" | .vunpckhpd => "VUNPCKHPD"

private theorem decAvxPd3 (L : Labels) {aw : AvxWidth} {x : XedDecodedInst} {pc : Int64}
    (t : AvxPd3Tag) {rd r1 : AvxReg aw} {s2 : AvxRegOrMem aw} (hc : XedOpsClean x.ops)
    (hm : (aw = .W128 ∨ aw = .W256) ∧ x.iclass = t.ic ∧ x.env.get "OSZ" = 0 ∧
      ∃ o0 o1 o2, x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1, o2] ∧
        (∃ nm, o0.reg? = some nm ∧ xedAvxRegMatches rd nm) ∧
        (∃ nm, o1.reg? = some nm ∧ xedAvxRegMatches r1 nm) ∧
        xedAvxRmMatches (if aw == .W256 then "qq" else "dq") s2 o2 pc x.len L.label!) :
    ∃ dec : DecodedX64Step,
      decodeAvxBody x (x.ops.filter (fun o => o.vis != "SUPP"))
        (x.env.get "OSZ") (x.env.get "PREFIX66") >>= guardDirClean = some dec ∧
      x.iclass ∈ avxBodyIclasses ∧ dec.len = x.len ∧
      ∀ st next jmp,
        @Instr.interp (decLabels dec pc) dec.instr st ⟨pc, pc + Int64.ofNat x.len⟩ next jmp =
        @Instr.interp L (.avx .W64 aw (t.toOp rd r1 s2)) st
          ⟨pc, pc + Int64.ofNat x.len⟩ next jmp := by
  rcases hm with ⟨_, hic, hosz, o0, o1, o2, hops, ⟨nm0, hr0, hm0⟩, ⟨nm1, hr1, hm1⟩, hs2⟩
  have hc2 := op_clean_of_filter hc
    (hops ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨s2', hs2', hsa2⟩ :=
    @decodeAvxRm?_of_matches L _ aw s2 o2 pc x.len hc2.1 hc2.2 hs2
  refine ⟨{ len := x.len, instr := .avx .W64 aw (t.toOp rd r1 s2') },
    ?_, ?_, rfl, fun st next _ => ?_⟩
  · have hic_eq : decodeAvxBodyIc t.ic x.len [o0, o1, o2] 0 (x.env.get "PREFIX66")
        (x.env.get "ZEROING" == 0 && x.env.get "BCRC" == 0) =
        (do let nm0 ← o0.reg?; let ⟨aw, rd⟩ ← decodeAvxRegAny? nm0
            let nm1 ← o1.reg?; let r1 ← decodeAvxRegW? aw nm1
            let s2 ← decodeAvxRm? (if aw == .W256 then "qq" else "dq") aw o2
            some { len := x.len, instr := .avx .W64 aw (t.toOp rd r1 s2) }) := by
      cases t <;> rfl
    exact decodeAvxBody_of_ic hic hops hosz rfl rfl (hic_eq.trans
      (obind_eq hr0 (obind_eq (decodeAvxRegAny?_of_matches hm0)
        (obind_eq hr1 (obind2_eq (decodeAvxRegW?_of_matches hm1) hs2' rfl))))) (by cases t <;> rfl)
  · exact mem_avxBodyIclasses_of_eq hic (by cases t <;> decide)
  · cases t <;> (
      dsimp only [Instr.interp, AvxOperation.interp, AvxPd3Tag.toOp]; congr 1; funext _
      exact @avxRm_interp_congr (decLabels _ pc) L ⟨.W64⟩ aw ⟨pc, pc + Int64.ofNat x.len⟩
        s2' s2 hsa2 st _ _ _ (fun _ _ => rfl))

private theorem decAvxShiftQ (L : Labels) {aw : AvxWidth} {x : XedDecodedInst} {pc : Int64}
    (isLeft : Bool) {rd rs : AvxReg aw} {imm : ConstExpr}
    (hm : (aw = .W128 ∨ aw = .W256) ∧ x.iclass = (if isLeft then "VPSLLQ" else "VPSRLQ") ∧
      x.env.get "OSZ" = 0 ∧
      ∃ o0 o1 o2 n, x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1, o2] ∧
        (∃ nm, o0.reg? = some nm ∧ xedAvxRegMatches rd nm) ∧
        (∃ nm, o1.reg? = some nm ∧ xedAvxRegMatches rs nm) ∧
        evalConstInt imm = .ok n ∧ 0 ≤ n ∧ n < 256 ∧ o2.imm? = some n.toNat) :
    ∃ dec : DecodedX64Step,
      decodeAvxBody x (x.ops.filter (fun o => o.vis != "SUPP"))
        (x.env.get "OSZ") (x.env.get "PREFIX66") >>= guardDirClean = some dec ∧
      x.iclass ∈ avxBodyIclasses ∧ dec.len = x.len ∧
      ∀ st next jmp,
        @Instr.interp (decLabels dec pc) dec.instr st ⟨pc, pc + Int64.ofNat x.len⟩ next jmp =
        @Instr.interp L (.avx .W64 aw
          (if isLeft then .vpsll .W64 (.avx rd) (.avx rs) (.imm8 imm)
           else .vpsrl .W64 (.avx rd) (.avx rs) (.imm8 imm))) st
          ⟨pc, pc + Int64.ofNat x.len⟩ next jmp := by
  rcases hm with ⟨_, hic, hosz, o0, o1, o2, n, hops, ⟨nm0, hr0, hm0⟩, ⟨nm1, hr1, hm1⟩,
    hev, hlo, hhi, himm⟩
  have hceq := evalConstInt_u8_eq L ⟨pc, pc + Int64.ofNat x.len⟩ hev hlo hhi
  let mk {w : AvxWidth} (a b : AvxReg w) (c : ConstExpr) : AvxOperation w :=
    if isLeft then .vpsll .W64 (.avx a) (.avx b) (.imm8 c)
    else .vpsrl .W64 (.avx a) (.avx b) (.imm8 c)
  refine ⟨{ len := x.len,
            instr := .avx .W64 aw (mk rd rs (.int64 (Int64.ofNat n.toNat))) },
    ?_, mem_avxBodyIclasses_of_eq hic (by cases isLeft <;> decide), rfl, fun st next _ => ?_⟩
  · have hic_eq : decodeAvxBodyIc (if isLeft then "VPSLLQ" else "VPSRLQ") x.len [o0, o1, o2] 0
        (x.env.get "PREFIX66") (x.env.get "ZEROING" == 0 && x.env.get "BCRC" == 0) =
        (do let nm0 ← o0.reg?; let ⟨aw, rd⟩ ← decodeAvxRegAny? nm0
            let nm1 ← o1.reg?; let rs ← decodeAvxRegW? aw nm1; let n ← o2.imm?
            some { len := x.len,
                   instr := .avx .W64 aw (mk rd rs (.int64 (Int64.ofNat n))) }) := by
      cases isLeft <;> rfl
    exact decodeAvxBody_of_ic hic hops hosz rfl rfl (hic_eq.trans
      (obind_eq hr0 (obind_eq (decodeAvxRegAny?_of_matches hm0)
        (obind_eq hr1 (obind2_eq (decodeAvxRegW?_of_matches hm1) himm rfl)))))
      (by cases isLeft <;> rfl)
  · cases isLeft
    · dsimp only [mk]; rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
      dsimp only [Instr.interp, AvxOperation.interp, AvxShiftCount.interp, AvxRegOrMem.interp]
      congr 1; funext _; dsimp only [ConstExpr.interp!]; rw [hceq]; rfl
    · dsimp only [mk]; rw [ite_eq_left rfl, ite_eq_left rfl]
      dsimp only [Instr.interp, AvxOperation.interp, AvxShiftCount.interp, AvxRegOrMem.interp]
      congr 1; funext _; dsimp only [ConstExpr.interp!]; rw [hceq]; rfl

private inductive EvexPd3Tag | vaddpd | vsubpd | vmulpd | vfmadd231pd | vpandq | vpxorq
private def EvexPd3Tag.toOp : EvexPd3Tag →
    AvxReg .W512 → AvxReg .W512 → AvxRegOrMem .W512 → AvxOperation .W512
  | .vaddpd => .vaddpd | .vsubpd => .vsubpd | .vmulpd => .vmulpd
  | .vfmadd231pd => .vfmadd231pd | .vpandq => .vpandq | .vpxorq => .vpxorq
private def EvexPd3Tag.ic : EvexPd3Tag → String
  | .vaddpd => "VADDPD" | .vsubpd => "VSUBPD" | .vmulpd => "VMULPD"
  | .vfmadd231pd => "VFMADD231PD" | .vpandq => "VPANDQ" | .vpxorq => "VPXORQ"

private theorem decEvexPd3 (L : Labels) {x : XedDecodedInst} {pc : Int64} (t : EvexPd3Tag)
    {rd r1 : AvxReg .W512} {s2 : AvxRegOrMem .W512} (hc : XedOpsClean x.ops)
    (hm : x.iclass = t.ic ∧ x.env.get "OSZ" = 0 ∧
      ∃ o0 oMask o1 o2, x.ops.filter (fun o => o.vis != "SUPP") = [o0, oMask, o1, o2] ∧
        xedEvexUnmasked x oMask ∧
        (∃ nm, o0.reg? = some nm ∧ xedAvxRegMatches rd nm) ∧
        (∃ nm, o1.reg? = some nm ∧ xedAvxRegMatches r1 nm) ∧
        xedAvxRmMatches "vv" s2 o2 pc x.len L.label!) :
    ∃ dec : DecodedX64Step,
      decodeAvxBody x (x.ops.filter (fun o => o.vis != "SUPP"))
        (x.env.get "OSZ") (x.env.get "PREFIX66") >>= guardDirClean = some dec ∧
      x.iclass ∈ avxBodyIclasses ∧ dec.len = x.len ∧
      ∀ st next jmp,
        @Instr.interp (decLabels dec pc) dec.instr st ⟨pc, pc + Int64.ofNat x.len⟩ next jmp =
        @Instr.interp L (.avx .W64 .W512 (t.toOp rd r1 s2)) st
          ⟨pc, pc + Int64.ofNat x.len⟩ next jmp := by
  cases rd with | zmm md => cases r1 with | zmm m1 =>
  rcases hm with ⟨hic, hosz, o0, oMask, o1, o2, hops, ⟨hmask, hz0, hbc0⟩,
    ⟨nm0, hr0, hm0⟩, ⟨nm1, hr1, hm1⟩, hs2⟩
  have hc2 := op_clean_of_filter hc (hops ▸
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  obtain ⟨s2', hs2', hsa2⟩ := @decodeAvxRm?_of_matches L "vv" .W512 s2 o2 pc x.len hc2.1 hc2.2 hs2
  refine ⟨{ len := x.len, instr := .avx .W64 .W512 (t.toOp (.zmm md) (.zmm m1) s2') },
    ?_, mem_avxBodyIclasses_of_eq hic (by cases t <;> decide), rfl, fun st next _ => ?_⟩
  · have hic_eq : decodeAvxBodyIc t.ic x.len [o0, oMask, o1, o2] 0 (x.env.get "PREFIX66") true =
        (if oMask.reg? == some "K0" then do
            let nm0 ← o0.reg?; let rd ← decodeZmm? nm0
            let nm1 ← o1.reg?; let r1 ← decodeZmm? nm1
            let s2 ← decodeAvxRm? "vv" .W512 o2
            some { len := x.len, instr := .avx .W64 .W512 (t.toOp (.zmm rd) (.zmm r1) s2) }
         else none) := by
      cases t <;> rfl
    exact decodeAvxBody_of_ic hic hops hosz rfl (evexOk_of_eq hz0 hbc0) (by
      rw [hic_eq, hmask]
      exact obind_eq hr0 (obind_eq (decodeZmm?_of_matches hm0)
        (obind_eq hr1 (obind2_eq (decodeZmm?_of_matches hm1) hs2' rfl)))) (by cases t <;> rfl)
  · cases t <;> (
      dsimp only [Instr.interp, AvxOperation.interp, EvexPd3Tag.toOp]; congr 1; funext _
      exact @avxRm_interp_congr (decLabels _ pc) L ⟨.W64⟩ .W512 ⟨pc, pc + Int64.ofNat x.len⟩
        s2' s2 hsa2 st _ _ _ (fun _ _ => rfl))

private theorem decEvexMov512 (L : Labels) {x : XedDecodedInst} {pc : Int64} (isUpd : Bool)
    {d : AvxDst .W512} {s : AvxRegOrMem .W512} (hc : XedOpsClean x.ops)
    (hm : x.iclass = (if isUpd then "VMOVUPD" else "VMOVDQU32") ∧ x.env.get "OSZ" = 0 ∧
      (match d, s with | .mem _, .mem _ => False | _, _ => True) ∧
      ∃ o0 oMask o1, x.ops.filter (fun o => o.vis != "SUPP") = [o0, oMask, o1] ∧
        xedEvexUnmasked x oMask ∧
        xedAvxRmMatches "zd" d o0 pc x.len L.label! ∧
        xedAvxRmMatches "zd" s o1 pc x.len L.label!) :
    let mk (a : AvxDst .W512) (b : AvxRegOrMem .W512) : AvxOperation .W512 :=
      if isUpd then .vmovupd a b else .vmovdqu32 a b
    ∃ dec : DecodedX64Step,
      decodeAvxBody x (x.ops.filter (fun o => o.vis != "SUPP"))
        (x.env.get "OSZ") (x.env.get "PREFIX66") >>= guardDirClean = some dec ∧
      x.iclass ∈ avxBodyIclasses ∧ dec.len = x.len ∧
      ∀ st next jmp,
        @Instr.interp (decLabels dec pc) dec.instr st ⟨pc, pc + Int64.ofNat x.len⟩ next jmp =
        @Instr.interp L (.avx .W64 .W512 (mk d s)) st ⟨pc, pc + Int64.ofNat x.len⟩ next jmp := by
  intro mk
  rcases hm with ⟨hic, hosz, _, o0, oMask, o1, hops, ⟨hmask, hz0, hbc0⟩, hd, hs⟩
  have hc0 := op_clean_of_filter hc (hops ▸ List.mem_cons_self)
  have hc1 := op_clean_of_filter hc
    (hops ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
  obtain ⟨d', hd', hda⟩ := @decodeAvxRm?_of_matches L "zd" .W512 d o0 pc x.len hc0.1 hc0.2 hd
  obtain ⟨s', hs', hsa⟩ := @decodeAvxRm?_of_matches L "zd" .W512 s o1 pc x.len hc1.1 hc1.2 hs
  refine ⟨{ len := x.len, instr := .avx .W64 .W512 (mk d' s') }, ?_,
    mem_avxBodyIclasses_of_eq hic (by cases isUpd <;> decide), rfl, fun st next _ => ?_⟩
  · have hic_eq : decodeAvxBodyIc (if isUpd then "VMOVUPD" else "VMOVDQU32") x.len [o0, oMask, o1]
        0 (x.env.get "PREFIX66") true =
        (if oMask.reg? == some "K0" then do
            let d ← decodeAvxRm? "zd" .W512 o0; let s ← decodeAvxRm? "zd" .W512 o1
            some { len := x.len, instr := .avx .W64 .W512 (mk d s) }
         else none) := by
      cases isUpd <;> rfl
    exact decodeAvxBody_of_ic hic hops hosz rfl (evexOk_of_eq hz0 hbc0)
      (by rw [hic_eq, hmask]; exact obind2_eq hd' hs' rfl) (by cases isUpd <;> rfl)
  · cases isUpd
    · dsimp only [mk]; rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
      dsimp only [Instr.interp, AvxOperation.interp]; congr 1; funext _
      exact @avxRm_interp_congr (decLabels _ pc) L ⟨.W64⟩ .W512 ⟨pc, pc + Int64.ofNat x.len⟩
        s' s hsa st false _ _ (fun v st' =>
          @setAvx_congr (decLabels _ pc) L ⟨.W64⟩ .W512 ⟨pc, pc + Int64.ofNat x.len⟩
            d' d hda st' v next false)
    · dsimp only [mk]; rw [ite_eq_left rfl, ite_eq_left rfl]
      dsimp only [Instr.interp, AvxOperation.interp]; congr 1; funext _
      exact @avxRm_interp_congr (decLabels _ pc) L ⟨.W64⟩ .W512 ⟨pc, pc + Int64.ofNat x.len⟩
        s' s hsa st false _ _ (fun v st' =>
          @setAvx_congr (decLabels _ pc) L ⟨.W64⟩ .W512 ⟨pc, pc + Int64.ofNat x.len⟩
            d' d hda st' v next false)

private theorem decEvexShiftQ (L : Labels) {x : XedDecodedInst} {pc : Int64} (isLeft : Bool)
    {rd rs : AvxReg .W512} {imm : ConstExpr}
    (hm : x.iclass = (if isLeft then "VPSLLQ" else "VPSRLQ") ∧ x.env.get "OSZ" = 0 ∧
      ∃ o0 oMask o1 o2 n, x.ops.filter (fun o => o.vis != "SUPP") = [o0, oMask, o1, o2] ∧
        xedEvexUnmasked x oMask ∧
        (∃ nm, o0.reg? = some nm ∧ xedAvxRegMatches rd nm) ∧
        (∃ nm, o1.reg? = some nm ∧ xedAvxRegMatches rs nm) ∧
        evalConstInt imm = .ok n ∧ 0 ≤ n ∧ n < 256 ∧ o2.imm? = some n.toNat) :
    ∃ dec : DecodedX64Step,
      decodeAvxBody x (x.ops.filter (fun o => o.vis != "SUPP"))
        (x.env.get "OSZ") (x.env.get "PREFIX66") >>= guardDirClean = some dec ∧
      x.iclass ∈ avxBodyIclasses ∧ dec.len = x.len ∧
      ∀ st next jmp,
        @Instr.interp (decLabels dec pc) dec.instr st ⟨pc, pc + Int64.ofNat x.len⟩ next jmp =
        @Instr.interp L (.avx .W64 .W512
          (if isLeft then .vpsll .W64 (.avx rd) (.avx rs) (.imm8 imm)
           else .vpsrl .W64 (.avx rd) (.avx rs) (.imm8 imm))) st
          ⟨pc, pc + Int64.ofNat x.len⟩ next jmp := by
  cases rd with | zmm md => cases rs with | zmm ms =>
  rcases hm with ⟨hic, hosz, o0, oMask, o1, o2, n, hops, ⟨hmask, hz0, hbc0⟩,
    ⟨nm0, hr0, hm0⟩, ⟨nm1, hr1, hm1⟩, hev, hlo, hhi, himm⟩
  have hceq := evalConstInt_u8_eq L ⟨pc, pc + Int64.ofNat x.len⟩ hev hlo hhi
  let mk (a b : AvxReg .W512) (c : ConstExpr) : AvxOperation .W512 :=
    if isLeft then .vpsll .W64 (.avx a) (.avx b) (.imm8 c)
    else .vpsrl .W64 (.avx a) (.avx b) (.imm8 c)
  refine ⟨{ len := x.len,
            instr := .avx .W64 .W512 (mk (.zmm md) (.zmm ms) (.int64 (Int64.ofNat n.toNat))) },
    ?_, mem_avxBodyIclasses_of_eq hic (by cases isLeft <;> decide), rfl, fun st next _ => ?_⟩
  · have hic_eq : decodeAvxBodyIc (if isLeft then "VPSLLQ" else "VPSRLQ") x.len
        [o0, oMask, o1, o2] 0 (x.env.get "PREFIX66") true =
        (if oMask.reg? == some "K0" then do
            let nm0 ← o0.reg?; let rd ← decodeZmm? nm0
            let nm1 ← o1.reg?; let rs ← decodeZmm? nm1; let n ← o2.imm?
            some { len := x.len,
                   instr := .avx .W64 .W512
                     (mk (.zmm rd) (.zmm rs) (.int64 (Int64.ofNat n))) }
         else none) := by
      cases isLeft <;> rfl
    exact decodeAvxBody_of_ic hic hops hosz rfl (evexOk_of_eq hz0 hbc0) (by
      rw [hic_eq, hmask]
      exact obind_eq hr0 (obind_eq (decodeZmm?_of_matches hm0)
        (obind_eq hr1 (obind2_eq (decodeZmm?_of_matches hm1) himm rfl)))) (by cases isLeft <;> rfl)
  · cases isLeft
    · dsimp only [mk]; rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
      dsimp only [Instr.interp, AvxOperation.interp, AvxShiftCount.interp, AvxRegOrMem.interp]
      congr 1; funext _; dsimp only [ConstExpr.interp!]; rw [hceq]; rfl
    · dsimp only [mk]; rw [ite_eq_left rfl, ite_eq_left rfl]
      dsimp only [Instr.interp, AvxOperation.interp, AvxShiftCount.interp, AvxRegOrMem.interp]
      congr 1; funext _; dsimp only [ConstExpr.interp!]; rw [hceq]; rfl

private theorem decEvexVpternlogd (L : Labels) {x : XedDecodedInst} {pc : Int64}
    {d s2 s3 : AvxRegOrMem .W512} {imm : ConstExpr} (hc : XedOpsClean x.ops)
    (hm : x.iclass = "VPTERNLOGD" ∧ x.env.get "OSZ" = 0 ∧
      match d, s2 with
      | .avx rd, .avx r2 =>
        ∃ o0 oMask o1 o2 o3 n, x.ops.filter (fun o => o.vis != "SUPP") = [o0, oMask, o1, o2, o3] ∧
          xedEvexUnmasked x oMask ∧
          (∃ nm, o0.reg? = some nm ∧ xedAvxRegMatches rd nm) ∧
          (∃ nm, o1.reg? = some nm ∧ xedAvxRegMatches r2 nm) ∧
          xedAvxRmMatches "vv" s3 o2 pc x.len L.label! ∧
          evalConstInt imm = .ok n ∧ 0 ≤ n ∧ n < 256 ∧ o3.imm? = some n.toNat
      | _, _ => False) :
    ∃ dec : DecodedX64Step,
      decodeAvxBody x (x.ops.filter (fun o => o.vis != "SUPP"))
        (x.env.get "OSZ") (x.env.get "PREFIX66") >>= guardDirClean = some dec ∧
      x.iclass ∈ avxBodyIclasses ∧ dec.len = x.len ∧
      ∀ st next jmp,
        @Instr.interp (decLabels dec pc) dec.instr st ⟨pc, pc + Int64.ofNat x.len⟩ next jmp =
        @Instr.interp L (.avx .W64 .W512 (.vpternlog .W32 d s2 s3 imm)) st
          ⟨pc, pc + Int64.ofNat x.len⟩ next jmp := by
  cases d with | mem _ => exact False.elim hm.2.2 | avx rd => cases rd with | zmm md =>
  cases s2 with | mem _ => exact False.elim hm.2.2 | avx r2 => cases r2 with | zmm m2 =>
  rcases hm with ⟨hic, hosz, o0, oMask, o1, o2, o3, n, hops, ⟨hmask, hz0, hbc0⟩,
    ⟨nm0, hr0, hm0⟩, ⟨nm1, hr1, hm1⟩, hs3, hev, hlo, hhi, himm⟩
  have hc2 := op_clean_of_filter hc (hops ▸
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))
  obtain ⟨s3', hs3', hsa3⟩ :=
    @decodeAvxRm?_of_matches L "vv" .W512 s3 o2 pc x.len hc2.1 hc2.2 hs3
  have hceq := evalConstInt_u8_eq L ⟨pc, pc + Int64.ofNat x.len⟩ hev hlo hhi
  refine ⟨{ len := x.len,
            instr := .avx .W64 .W512 (.vpternlog .W32 (.avx (.zmm md)) (.avx (.zmm m2)) s3'
              (.int64 (Int64.ofNat n.toNat))) },
    ?_, mem_avxBodyIclasses_of_eq hic (by decide), rfl, fun st next _ => by
      dsimp only [Instr.interp, AvxOperation.interp]
      congr 1; funext _
      exact @avxRm_interp_congr (decLabels _ pc) L ⟨.W64⟩ .W512 ⟨pc, pc + Int64.ofNat x.len⟩
        s3' s3 hsa3 st _ _ _ (fun _ _ => by
          rw [show (@ConstExpr.interp! (decLabels _ pc) (.int64 (Int64.ofNat n.toNat)) _) =
            Int64.ofNat n.toNat from rfl, hceq]; rfl)⟩
  refine decodeAvxBody_of_ic hic hops hosz rfl (evexOk_of_eq hz0 hbc0) ?_ rfl
  change (if oMask.reg? == some "K0" then _ else none) = _
  rw [hmask]
  exact obind_eq hr0 (obind_eq (decodeZmm?_of_matches hm0)
    (obind_eq hr1 (obind3_eq (decodeZmm?_of_matches hm1) hs3' himm rfl)))

private theorem decEvexInsertExtract64x4 (L : Labels) {x : XedDecodedInst} {pc : Int64}
    (hc : XedOpsClean x.ops) :
    (∀ {rd r1 : AvxReg .W512} {s2 : AvxRegOrMem .W256} {imm : ConstExpr},
      (match rd, r1 with
        | .zmm md, .zmm m1 =>
          x.iclass = "VINSERTF64X4" ∧ x.env.get "OSZ" = 0 ∧
          ∃ o0 oMask o1 o2 o3 n, x.ops.filter (fun o => o.vis != "SUPP") = [o0, oMask, o1, o2, o3] ∧
            xedEvexUnmasked x oMask ∧
            (∃ nm, o0.reg? = some nm ∧ xedZmmRegMatches md nm) ∧
            (∃ nm, o1.reg? = some nm ∧ xedZmmRegMatches m1 nm) ∧
            xedAvxRmMatches "qq" s2 o2 pc x.len L.label! ∧
            evalConstInt imm = .ok n ∧ 0 ≤ n ∧ n < 256 ∧ o3.imm? = some n.toNat) →
      ∃ dec : DecodedX64Step,
        decodeAvxBody x (x.ops.filter (fun o => o.vis != "SUPP"))
          (x.env.get "OSZ") (x.env.get "PREFIX66") >>= guardDirClean = some dec ∧
        x.iclass ∈ avxBodyIclasses ∧ dec.len = x.len ∧
        ∀ st next jmp,
          @Instr.interp (decLabels dec pc) dec.instr st ⟨pc, pc + Int64.ofNat x.len⟩ next jmp =
          @Instr.interp L (.avx .W64 .W512 (.vinsertf64x4 rd r1 s2 imm)) st
            ⟨pc, pc + Int64.ofNat x.len⟩ next jmp) ∧
    (∀ {d : AvxDst .W256} {rs : AvxReg .W512} {imm : ConstExpr},
      (match rs with
        | .zmm ms =>
          x.iclass = "VEXTRACTF64X4" ∧ x.env.get "OSZ" = 0 ∧
          ∃ o0 oMask o1 o2 n, x.ops.filter (fun o => o.vis != "SUPP") = [o0, oMask, o1, o2] ∧
            xedEvexUnmasked x oMask ∧
            xedAvxRmMatches "qq" d o0 pc x.len L.label! ∧
            (∃ nm, o1.reg? = some nm ∧ xedZmmRegMatches ms nm) ∧
            evalConstInt imm = .ok n ∧ 0 ≤ n ∧ n < 256 ∧ o2.imm? = some n.toNat) →
      ∃ dec : DecodedX64Step,
        decodeAvxBody x (x.ops.filter (fun o => o.vis != "SUPP"))
          (x.env.get "OSZ") (x.env.get "PREFIX66") >>= guardDirClean = some dec ∧
        x.iclass ∈ avxBodyIclasses ∧ dec.len = x.len ∧
        ∀ st next jmp,
          @Instr.interp (decLabels dec pc) dec.instr st ⟨pc, pc + Int64.ofNat x.len⟩ next jmp =
          @Instr.interp L (.avx .W64 .W512 (.vextractf64x4 d rs imm)) st
            ⟨pc, pc + Int64.ofNat x.len⟩ next jmp) := by
  refine ⟨fun {rd r1 s2 imm} hm => ?_, fun {d rs imm} hm => ?_⟩
  · cases rd with | zmm md => cases r1 with | zmm m1 =>
    rcases hm with ⟨hic, hosz, o0, oMask, o1, o2, o3, n, hops, ⟨hmask, hz0, hbc0⟩,
      ⟨nm0, hr0, hm0⟩, ⟨nm1, hr1, hm1⟩, hs2, hev, hlo, hhi, himm⟩
    have hc2 := op_clean_of_filter hc (hops ▸
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_cons_of_mem _ List.mem_cons_self)))
    obtain ⟨s2', hs2', hsa2⟩ :=
      @decodeAvxRm?_of_matches L "qq" .W256 s2 o2 pc x.len hc2.1 hc2.2 hs2
    have hceq := evalConstInt_u8_eq L ⟨pc, pc + Int64.ofNat x.len⟩ hev hlo hhi
    refine ⟨{ len := x.len,
              instr := .avx .W64 .W512 (.vinsertf64x4 (.zmm md) (.zmm m1) s2'
                (.int64 (Int64.ofNat n.toNat))) },
      ?_, mem_avxBodyIclasses_of_eq hic (by decide), rfl, fun st next _ => by
        dsimp only [Instr.interp, AvxOperation.interp]; congr 1; funext _
        exact @avxRm_interp_congr (decLabels _ pc) L ⟨.W64⟩ .W256 ⟨pc, pc + Int64.ofNat x.len⟩
          s2' s2 hsa2 st _ _ _ (fun _ _ => by
            rw [show (@ConstExpr.interp! (decLabels _ pc) (.int64 (Int64.ofNat n.toNat)) _) =
              Int64.ofNat n.toNat from rfl, hceq])⟩
    refine decodeAvxBody_of_ic hic hops hosz rfl (evexOk_of_eq hz0 hbc0) ?_ rfl
    change (if oMask.reg? == some "K0" then _ else none) = _
    rw [hmask]
    exact obind_eq hr0 (obind_eq (decodeZmm?_of_matches hm0)
      (obind_eq hr1 (obind3_eq (decodeZmm?_of_matches hm1) hs2' himm rfl)))
  · cases rs with | zmm ms =>
    rcases hm with ⟨hic, hosz, o0, oMask, o1, o2, n, hops, ⟨hmask, hz0, hbc0⟩,
      hd, ⟨nm1, hr1, hm1⟩, hev, hlo, hhi, himm⟩
    have hc0 := op_clean_of_filter hc (hops ▸ List.mem_cons_self)
    obtain ⟨d', hd', hda⟩ :=
      @decodeAvxRm?_of_matches L "qq" .W256 d o0 pc x.len hc0.1 hc0.2 hd
    have hceq := evalConstInt_u8_eq L ⟨pc, pc + Int64.ofNat x.len⟩ hev hlo hhi
    refine ⟨{ len := x.len,
              instr := .avx .W64 .W512 (.vextractf64x4 d' (.zmm ms)
                (.int64 (Int64.ofNat n.toNat))) },
      ?_, mem_avxBodyIclasses_of_eq hic (by decide), rfl, fun st next _ => by
        dsimp only [Instr.interp, AvxOperation.interp]; congr 1; funext _
        dsimp only [ConstExpr.interp!]; rw [hceq]
        exact @setAvx_congr (decLabels _ pc) L ⟨.W64⟩ .W256 ⟨pc, pc + Int64.ofNat x.len⟩
          d' d hda st _ next false⟩
    refine decodeAvxBody_of_ic hic hops hosz rfl (evexOk_of_eq hz0 hbc0) ?_ rfl
    change (if oMask.reg? == some "K0" then _ else none) = _
    rw [hmask]
    exact obind_eq hd' (obind_eq hr1 (obind2_eq (decodeZmm?_of_matches hm1) himm rfl))

private theorem decVexInsertExtract128 (L : Labels) {x : XedDecodedInst} {pc : Int64}
    (hc : XedOpsClean x.ops) :
    (∀ {rd r1 : AvxReg .W256} {s2 : AvxRegOrMem .W128} {imm : ConstExpr},
      (match rd, r1 with
        | .ymm md, .ymm m1 =>
          x.iclass = "VINSERTF128" ∧ x.env.get "OSZ" = 0 ∧
          ∃ o0 o1 o2 o3 n, x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1, o2, o3] ∧
            (∃ nm, o0.reg? = some nm ∧ xedYmmRegMatches md nm) ∧
            (∃ nm, o1.reg? = some nm ∧ xedYmmRegMatches m1 nm) ∧
            xedAvxRmMatches "dq" s2 o2 pc x.len L.label! ∧
            evalConstInt imm = .ok n ∧ 0 ≤ n ∧ n < 256 ∧ o3.imm? = some n.toNat) →
      ∃ dec : DecodedX64Step,
        decodeAvxBody x (x.ops.filter (fun o => o.vis != "SUPP"))
          (x.env.get "OSZ") (x.env.get "PREFIX66") >>= guardDirClean = some dec ∧
        x.iclass ∈ avxBodyIclasses ∧ dec.len = x.len ∧
        ∀ st next jmp,
          @Instr.interp (decLabels dec pc) dec.instr st ⟨pc, pc + Int64.ofNat x.len⟩ next jmp =
          @Instr.interp L (.avx .W64 .W256 (.vinsertf128 rd r1 s2 imm)) st
            ⟨pc, pc + Int64.ofNat x.len⟩ next jmp) ∧
    (∀ {d : AvxDst .W128} {rs : AvxReg .W256} {imm : ConstExpr},
      (match rs with
        | .ymm ms =>
          x.iclass = "VEXTRACTF128" ∧ x.env.get "OSZ" = 0 ∧
          ∃ o0 o1 o2 n, x.ops.filter (fun o => o.vis != "SUPP") = [o0, o1, o2] ∧
            xedAvxRmMatches "dq" d o0 pc x.len L.label! ∧
            (∃ nm, o1.reg? = some nm ∧ xedYmmRegMatches ms nm) ∧
            evalConstInt imm = .ok n ∧ 0 ≤ n ∧ n < 256 ∧ o2.imm? = some n.toNat) →
      ∃ dec : DecodedX64Step,
        decodeAvxBody x (x.ops.filter (fun o => o.vis != "SUPP"))
          (x.env.get "OSZ") (x.env.get "PREFIX66") >>= guardDirClean = some dec ∧
        x.iclass ∈ avxBodyIclasses ∧ dec.len = x.len ∧
        ∀ st next jmp,
          @Instr.interp (decLabels dec pc) dec.instr st ⟨pc, pc + Int64.ofNat x.len⟩ next jmp =
          @Instr.interp L (.avx .W64 .W256 (.vextractf128 d rs imm)) st
            ⟨pc, pc + Int64.ofNat x.len⟩ next jmp) := by
  refine ⟨fun {rd r1 s2 imm} hm => ?_, fun {d rs imm} hm => ?_⟩
  · cases rd with | ymm md => cases r1 with | ymm m1 =>
    rcases hm with ⟨hic, hosz, o0, o1, o2, o3, n, hops,
      ⟨nm0, hr0, hm0⟩, ⟨nm1, hr1, hm1⟩, hs2, hev, hlo, hhi, himm⟩
    have hc2 := op_clean_of_filter hc
      (hops ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
    obtain ⟨s2', hs2', hsa2⟩ :=
      @decodeAvxRm?_of_matches L "dq" .W128 s2 o2 pc x.len hc2.1 hc2.2 hs2
    have hceq := evalConstInt_u8_eq L ⟨pc, pc + Int64.ofNat x.len⟩ hev hlo hhi
    refine ⟨{ len := x.len,
              instr := .avx .W64 .W256 (.vinsertf128 (.ymm md) (.ymm m1) s2'
                (.int64 (Int64.ofNat n.toNat))) },
      ?_, mem_avxBodyIclasses_of_eq hic (by decide), rfl, fun st next _ => by
        dsimp only [Instr.interp, AvxOperation.interp]; congr 1; funext _
        exact @avxRm_interp_congr (decLabels _ pc) L ⟨.W64⟩ .W128 ⟨pc, pc + Int64.ofNat x.len⟩
          s2' s2 hsa2 st _ _ _ (fun _ _ => by
            rw [show (@ConstExpr.interp! (decLabels _ pc) (.int64 (Int64.ofNat n.toNat)) _) =
              Int64.ofNat n.toNat from rfl, hceq])⟩
    refine decodeAvxBody_of_ic hic hops hosz rfl rfl ?_ rfl
    exact obind_eq hr0 (obind_eq (decodeYmm?_of_matches hm0)
      (obind_eq hr1 (obind3_eq (decodeYmm?_of_matches hm1) hs2' himm rfl)))
  · cases rs with | ymm ms =>
    rcases hm with ⟨hic, hosz, o0, o1, o2, n, hops, hd, ⟨nm1, hr1, hm1⟩, hev, hlo, hhi, himm⟩
    have hc0 := op_clean_of_filter hc (hops ▸ List.mem_cons_self)
    obtain ⟨d', hd', hda⟩ :=
      @decodeAvxRm?_of_matches L "dq" .W128 d o0 pc x.len hc0.1 hc0.2 hd
    have hceq := evalConstInt_u8_eq L ⟨pc, pc + Int64.ofNat x.len⟩ hev hlo hhi
    refine ⟨{ len := x.len,
              instr := .avx .W64 .W256 (.vextractf128 d' (.ymm ms)
                (.int64 (Int64.ofNat n.toNat))) },
      ?_, mem_avxBodyIclasses_of_eq hic (by decide), rfl, fun st next _ => by
        dsimp only [Instr.interp, AvxOperation.interp]; congr 1; funext _
        dsimp only [ConstExpr.interp!]; rw [hceq]
        exact @setAvx_congr (decLabels _ pc) L ⟨.W64⟩ .W128 ⟨pc, pc + Int64.ofNat x.len⟩
          d' d hda st _ next false⟩
    refine decodeAvxBody_of_ic hic hops hosz rfl rfl ?_ rfl
    exact obind_eq hd' (obind_eq hr1 (obind2_eq (decodeYmm?_of_matches hm1) himm rfl))

public theorem decodeAvxBody_of_xedMatches (L : Labels) {x : XedDecodedInst} {az : Width}
    {aw : AvxWidth} {op : AvxOperation aw} {pc : Int64} (hc : XedOpsClean x.ops)
    (hno : noBareRelLabelInstr (.avx az aw op) = true)
    (hm : XedMatchesKraken x (.avx az aw op) pc x.len L.label!) :
    ∃ dec : DecodedX64Step,
      decodeAvxBody x (x.ops.filter (fun o => o.vis != "SUPP"))
        (x.env.get "OSZ") (x.env.get "PREFIX66") >>= guardDirClean = some dec ∧
      x.iclass ∈ avxBodyIclasses ∧ dec.len = x.len ∧
      ∀ st next jmp,
        @Instr.interp (decLabels dec pc) dec.instr st ⟨pc, pc + Int64.ofNat x.len⟩ next jmp =
        @Instr.interp L (.avx az aw op) st ⟨pc, pc + Int64.ofNat x.len⟩ next jmp := by
  cases az with
  | W8 | W16 | W32 => exact xedMatches_elim hm rfl
  | W64 =>
    cases op with
    | addps _ _ | subps _ _ => exact Bool.noConfusion hno
    | movups d s =>
      cases aw with | W256 | W512 => exact xedMatches_elim hm rfl | W128 =>
      rcases xedMatches_and hm rfl with ⟨hic, hosz, _, _, _, hops, hd, hs⟩
      exact decAvxMov128 L .movups hc hic hosz nofun hops
        (by cases d with | avx r => cases r; exact hd | mem _ => exact hd)
        (by cases s with | avx r => cases r; exact hs | mem _ => exact hs)
    | movaps d s =>
      cases aw with | W256 | W512 => exact xedMatches_elim hm rfl | W128 =>
      rcases xedMatches_and hm rfl with ⟨hic, hosz, _, _, _, hops, hd, hs⟩
      exact decAvxMov128 L .movaps hc hic hosz nofun hops
        (by cases d with | avx r => cases r; exact hd | mem _ => exact hd)
        (by cases s with | avx r => cases r; exact hs | mem _ => exact hs)
    | movdqu d s =>
      cases aw with | W256 | W512 => exact xedMatches_elim hm rfl | W128 =>
      rcases xedMatches_and hm rfl with ⟨hic, hosz, _, _, _, hops, hd, hs⟩
      exact decAvxMov128 L .movdqu hc hic hosz nofun hops hd hs
    | movdqa d s =>
      cases aw with | W256 | W512 => exact xedMatches_elim hm rfl | W128 =>
      rcases xedMatches_and hm rfl with ⟨hic, hosz, hp66, _, _, _, hops, hd, hs⟩
      exact decAvxMov128 L .movdqa hc hic hosz (fun _ => hp66) hops hd hs
    | padd lw d s =>
      cases lw with
      | W8 | W16 | W64 => cases aw <;> exact xedMatches_elim hm rfl
      | W32 =>
        cases aw with | W256 | W512 => exact xedMatches_elim hm rfl | W128 =>
        cases d with | mem _ => exact (xedMatches_and hm rfl).2.2.2.elim | avx rd =>
        cases rd with | xmm m =>
        rcases xedMatches_and hm rfl with ⟨hic, hosz, hp66, _, _, hops, hm0, hs⟩
        exact decAvxBin128 L .paddd hc hic hosz (fun _ => hp66) hops hm0 hs
    | pshufb d s =>
      cases aw with | W256 | W512 => exact xedMatches_elim hm rfl | W128 =>
      cases d with | mem _ => exact (xedMatches_and hm rfl).2.2.2.elim | avx rd =>
      cases rd with | xmm m =>
      rcases xedMatches_and hm rfl with ⟨hic, hosz, hp66, _, _, hops, hm0, hs⟩
      exact decAvxBin128 L .pshufb hc hic hosz (fun _ => hp66) hops hm0 hs
    | sha256rnds2 d s =>
      cases aw with | W256 | W512 => exact xedMatches_elim hm rfl | W128 =>
      cases d with | mem _ => exact (xedMatches_and hm rfl).2.2.elim | avx rd =>
      cases rd with | xmm m =>
      rcases xedMatches_and hm rfl with ⟨hic, hosz, _, _, hops, hm0, hs⟩
      exact decAvxBin128 L .sha256rnds2 hc hic hosz (by rintro (h | h) <;> cases h) hops hm0 hs
    | sha256msg1 d s =>
      cases aw with | W256 | W512 => exact xedMatches_elim hm rfl | W128 =>
      cases d with | mem _ => exact (xedMatches_and hm rfl).2.2.elim | avx rd =>
      cases rd with | xmm m =>
      rcases xedMatches_and hm rfl with ⟨hic, hosz, _, _, hops, hm0, hs⟩
      exact decAvxBin128 L .sha256msg1 hc hic hosz (by rintro (h | h) <;> cases h) hops hm0 hs
    | sha256msg2 d s =>
      cases aw with | W256 | W512 => exact xedMatches_elim hm rfl | W128 =>
      cases d with | mem _ => exact (xedMatches_and hm rfl).2.2.elim | avx rd =>
      cases rd with | xmm m =>
      rcases xedMatches_and hm rfl with ⟨hic, hosz, _, _, hops, hm0, hs⟩
      exact decAvxBin128 L .sha256msg2 hc hic hosz (by rintro (h | h) <;> cases h) hops hm0 hs
    | pshufd d s imm =>
      cases aw with | W256 | W512 => exact xedMatches_elim hm rfl | W128 =>
      cases d with | mem _ => exact (xedMatches_and hm rfl).2.2.2.elim | avx rd =>
      cases rd with | xmm m =>
      rcases xedMatches_and hm rfl with
        ⟨hic, hosz, hp66, _, _, _, _, hops, hm0, hs, hev, hlo, hhi, himm⟩
      exact decAvxImm128 L .pshufd hc hic hosz hp66 hops hm0 hs hev hlo hhi himm
    | palignr d s imm =>
      cases aw with | W256 | W512 => exact xedMatches_elim hm rfl | W128 =>
      cases d with | mem _ => exact (xedMatches_and hm rfl).2.2.2.elim | avx rd =>
      cases rd with | xmm m =>
      rcases xedMatches_and hm rfl with
        ⟨hic, hosz, hp66, _, _, _, _, hops, hm0, hs, hev, hlo, hhi, himm⟩
      exact decAvxImm128 L .palignr hc hic hosz hp66 hops hm0 hs hev hlo hhi himm
    | pblendw d s imm =>
      cases aw with | W256 | W512 => exact xedMatches_elim hm rfl | W128 =>
      cases d with | mem _ => exact (xedMatches_and hm rfl).2.2.2.elim | avx rd =>
      cases rd with | xmm m =>
      rcases xedMatches_and hm rfl with
        ⟨hic, hosz, hp66, _, _, _, _, hops, hm0, hs, hev, hlo, hhi, himm⟩
      exact decAvxImm128 L .pblendw hc hic hosz hp66 hops hm0 hs hev hlo hhi himm
    | vmovups d s =>
      cases aw with | W512 => exact (xedMatches_and hm rfl).1.elim nofun nofun | W128 | W256 =>
      rcases xedMatches_and hm rfl with ⟨_, hic, hosz, hnotmm, _, _, hops, hd, hs⟩
      exact decVmovPair L true hc hic hosz hnotmm hops hd hs
    | vmovdqu d s =>
      cases aw with | W512 => exact (xedMatches_and hm rfl).1.elim nofun nofun | W128 | W256 =>
      rcases xedMatches_and hm rfl with ⟨_, hic, hosz, hnotmm, _, _, hops, hd, hs⟩
      exact decVmovPair L false hc hic hosz hnotmm hops hd hs
    | vmovIn n dst s =>
      cases aw with | W256 | W512 => exact xedMatches_elim hm rfl | W128 =>
      cases dst with | xmm rd =>
      rcases xedMatches_and hm rfl with ⟨hn, hic, hosz, o0, o1, hops, ⟨nm0, hr0, hm0⟩, hs⟩
      have hc1 := op_clean_of_filter hc (hops ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨s', hs', hsa, hnotXmm⟩ :=
        @decodeVexGprRm?_of_matches L n s o1 pc x.len hc1.1 hc1.2 hs
      have ho0 : o0.reg?.bind decodeXmm? = some rd := by rw [hr0]; exact decodeXmm?_of_matches hm0
      refine ⟨{ len := x.len, instr := .avx .W64 .W128 (.vmovIn n (.xmm rd) s') }, ?_, ?_, rfl,
        fun st next _ => by
          dsimp only [Instr.interp, AvxOperation.interp]; congr 1; funext _
          exact @rm_interp_congr (decLabels _ pc) L ⟨.W64⟩ n ⟨pc, pc + Int64.ofNat x.len⟩
            s' s hsa st _ _ (fun _ _ => rfl)⟩
      · rcases hn with rfl | rfl
        · refine decodeAvxBody_of_ic hic hops hosz rfl rfl ?_ rfl
          change (match o0.reg?.bind decodeXmm? with
            | some rd => Option.bind (decodeVexGprRm? .W32 o1)
                (fun s => some (DecodedX64Step.mk x.len
                  (.avx .W64 .W128 (.vmovIn .W32 (.xmm rd) s)) none))
            | none => _) = _
          rw [ho0]; exact obind_eq hs' rfl
        · refine decodeAvxBody_of_ic hic hops hosz rfl rfl ?_ rfl
          change (match o0.reg?.bind decodeXmm? with
            | some rd => match o1.reg?.bind decodeXmm? with
              | some rs => some (DecodedX64Step.mk x.len
                  (.avx .W64 .W128 (.vmovq (.xmm rd) (.xmm rs))) none)
              | none => Option.bind (decodeVexGprRm? .W64 o1)
                  (fun s => some (DecodedX64Step.mk x.len
                    (.avx .W64 .W128 (.vmovIn .W64 (.xmm rd) s)) none))
            | none => _) = _
          rw [ho0, hnotXmm]; exact obind_eq hs' rfl
      · rcases hn with rfl | rfl <;> exact mem_avxBodyIclasses_of_eq hic (by decide)
    | vmovOut n d src =>
      cases aw with | W256 | W512 => exact xedMatches_elim hm rfl | W128 =>
      cases src with | xmm rs =>
      rcases xedMatches_and hm rfl with ⟨hn, hic, hosz, o0, o1, hops, hd, ⟨nm1, hr1, hm1⟩⟩
      have hc0 := op_clean_of_filter hc (hops ▸ List.mem_cons_self)
      obtain ⟨d', hd', hda, hnotXmm⟩ :=
        @decodeVexGprRm?_of_matches L n d o0 pc x.len hc0.1 hc0.2 hd
      refine ⟨{ len := x.len, instr := .avx .W64 .W128 (.vmovOut n d' (.xmm rs)) }, ?_, ?_, rfl,
        fun st next _ => by
          dsimp only [Instr.interp, AvxOperation.interp]; congr 1; funext _
          exact @rm_set_congr (decLabels _ pc) L ⟨.W64⟩ n ⟨pc, pc + Int64.ofNat x.len⟩
            d' d hda st _ _ _ (fun _ => rfl)⟩
      · rcases hn with rfl | rfl <;> (
          refine decodeAvxBody_of_ic hic hops hosz rfl rfl ?_ rfl
          change (match o0.reg?.bind decodeXmm? with
            | some _ => _
            | none => do
              let d ← decodeVexGprRm? _ o0; let nm1 ← o1.reg?; let rs ← decodeXmm? nm1
              some (DecodedX64Step.mk x.len (.avx .W64 .W128 (.vmovOut _ d (.xmm rs))) none)) = _
          rw [hnotXmm]
          exact obind_eq hd' (obind_eq hr1 (obind_eq (decodeXmm?_of_matches hm1) rfl)))
      · rcases hn with rfl | rfl <;> exact mem_avxBodyIclasses_of_eq hic (by decide)
    | vmovq dst src =>
      cases aw with | W256 | W512 => exact xedMatches_elim hm rfl | W128 =>
      cases dst with | xmm rd => cases src with | xmm rs =>
      rcases xedMatches_and hm rfl with ⟨hic, hosz, o0, o1, hops, ⟨nm0, hr0, hm0⟩, ⟨nm1, hr1, hm1⟩⟩
      have ho0 : o0.reg?.bind decodeXmm? = some rd := by rw [hr0]; exact decodeXmm?_of_matches hm0
      have ho1 : o1.reg?.bind decodeXmm? = some rs := by rw [hr1]; exact decodeXmm?_of_matches hm1
      refine ⟨{ len := x.len, instr := .avx .W64 .W128 (.vmovq (.xmm rd) (.xmm rs)) }, ?_,
        mem_avxBodyIclasses_of_eq hic (by decide), rfl, fun _ _ _ => rfl⟩
      refine decodeAvxBody_of_ic hic hops hosz rfl rfl ?_ rfl
      change (match o0.reg?.bind decodeXmm? with
        | some rd => match o1.reg?.bind decodeXmm? with
          | some rs => some (DecodedX64Step.mk x.len
              (.avx .W64 .W128 (.vmovq (.xmm rd) (.xmm rs))) none)
          | none => _
        | none => _) = _
      rw [ho0, ho1]
    | vzeroupper =>
      cases aw with | W256 | W512 => exact xedMatches_elim hm rfl | W128 =>
      rcases xedMatches_and hm rfl with ⟨hic, hosz, hops⟩
      refine ⟨{ len := x.len, instr := .avx .W64 .W128 .vzeroupper },
        decodeAvxBody_of_ic hic hops hosz rfl rfl rfl rfl,
        mem_avxBodyIclasses_of_eq hic (by decide), rfl, fun _ _ _ => rfl⟩
    | vpadd lw d s1 s2 =>
      cases lw with
      | W8 | W16 | W64 => cases aw <;> exact xedMatches_elim hm rfl
      | W32 =>
        cases aw with
        | W512 => rcases (xedMatches_and hm rfl).1 with h | h <;> cases h
        | W128 | W256 =>
          cases d with | mem _ => exact (xedMatches_and hm rfl).2.2.2.elim | avx rd =>
          cases s1 with | mem _ => exact (xedMatches_and hm rfl).2.2.2.elim | avx r1 =>
          rcases xedMatches_and hm rfl with
            ⟨_, hic, hosz, o0, o1, o2, hops, ⟨nm0, hr0, hm0⟩, ⟨nm1, hr1, hm1⟩, hs2⟩
          have hc2 := op_clean_of_filter hc
            (hops ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
          obtain ⟨s2', hs2', hsa2⟩ :=
            @decodeAvxRm?_of_matches L _ _ s2 o2 pc x.len hc2.1 hc2.2 hs2
          refine ⟨{ len := x.len, instr := .avx .W64 _ (.vpadd .W32 (.avx rd) (.avx r1) s2') },
            ?_, mem_avxBodyIclasses_of_eq hic (by decide), rfl, fun st next _ => by
              dsimp only [Instr.interp, AvxOperation.interp]; congr 1; funext _
              exact @avxRm_interp_congr (decLabels _ pc) L ⟨.W64⟩ _ ⟨pc, pc + Int64.ofNat x.len⟩
                s2' s2 hsa2 st false _ _ (fun _ _ => rfl)⟩
          refine decodeAvxBody_of_ic hic hops hosz rfl rfl ?_ rfl
          exact obind_eq hr0 (obind_eq (decodeAvxRegAny?_of_matches hm0)
            (obind_eq hr1 (obind2_eq (decodeAvxRegW?_of_matches hm1) hs2' rfl)))
    | vpsrl lw d s cnt =>
      cases lw with
      | W8 | W16 => cases aw <;> exact xedMatches_elim hm rfl
      | W32 =>
        cases cnt with
        | regOrMem _ => cases aw <;> exact xedMatches_elim hm rfl
        | imm8 imm =>
          cases aw with
          | W512 => rcases (xedMatches_and hm rfl).1 with h | h <;> cases h
          | W128 | W256 =>
            cases d with | mem _ => exact (xedMatches_and hm rfl).2.2.2.elim | avx rd =>
            cases s with | mem _ => exact (xedMatches_and hm rfl).2.2.2.elim | avx rs =>
            rcases xedMatches_and hm rfl with
              ⟨_, hic, hosz, o0, o1, o2, n, hops, ⟨nm0, hr0, hm0⟩, ⟨nm1, hr1, hm1⟩,
                hev, hlo, hhi, himm⟩
            have hceq := evalConstInt_u8_eq L ⟨pc, pc + Int64.ofNat x.len⟩ hev hlo hhi
            refine ⟨{ len := x.len,
                      instr := .avx .W64 _ (.vpsrl .W32 (.avx rd) (.avx rs)
                        (.imm8 (.int64 (Int64.ofNat n.toNat)))) },
              ?_, mem_avxBodyIclasses_of_eq hic (by decide), rfl, fun st next _ => by
                dsimp only [Instr.interp, AvxOperation.interp, AvxShiftCount.interp,
                  AvxRegOrMem.interp]
                congr 1; funext _; dsimp only [ConstExpr.interp!]; rw [hceq]; rfl⟩
            refine decodeAvxBody_of_ic hic hops hosz rfl rfl ?_ rfl
            exact obind_eq hr0 (obind_eq (decodeAvxRegAny?_of_matches hm0)
              (obind_eq hr1 (obind2_eq (decodeAvxRegW?_of_matches hm1) himm rfl)))
      | W64 =>
        cases d with | mem _ => cases aw <;> exact xedMatches_elim hm rfl | avx rd =>
        cases s with | mem _ => cases aw <;> exact xedMatches_elim hm rfl | avx rs =>
        cases cnt with | regOrMem _ => cases aw <;> exact xedMatches_elim hm rfl | imm8 imm =>
        cases aw with
        | W128 | W256 => exact decAvxShiftQ L false (xedMatches_and hm rfl)
        | W512 => exact decEvexShiftQ L false (xedMatches_and hm rfl)
    | vpsll lw d s cnt =>
      cases lw with
      | W8 | W16 | W32 => cases aw <;> exact xedMatches_elim hm rfl
      | W64 =>
        cases d with | mem _ => cases aw <;> exact xedMatches_elim hm rfl | avx rd =>
        cases s with | mem _ => cases aw <;> exact xedMatches_elim hm rfl | avx rs =>
        cases cnt with | regOrMem _ => cases aw <;> exact xedMatches_elim hm rfl | imm8 imm =>
        cases aw with
        | W128 | W256 => exact decAvxShiftQ L true (xedMatches_and hm rfl)
        | W512 => exact decEvexShiftQ L true (xedMatches_and hm rfl)
    | vaddsd rd r1 s2 =>
      cases aw with | W256 | W512 => exact xedMatches_elim hm rfl | W128 =>
      cases rd with | xmm _ => cases r1 with | xmm _ =>
      rcases xedMatches_and hm rfl with ⟨hic, hosz, _, _, _, hops, hm0, hm1, hs2⟩
      exact decAvxF64Scalar3 L .vaddsd hc hic hosz hops hm0 hm1 hs2
    | vsubsd rd r1 s2 =>
      cases aw with | W256 | W512 => exact xedMatches_elim hm rfl | W128 =>
      cases rd with | xmm _ => cases r1 with | xmm _ =>
      rcases xedMatches_and hm rfl with ⟨hic, hosz, _, _, _, hops, hm0, hm1, hs2⟩
      exact decAvxF64Scalar3 L .vsubsd hc hic hosz hops hm0 hm1 hs2
    | vmulsd rd r1 s2 =>
      cases aw with | W256 | W512 => exact xedMatches_elim hm rfl | W128 =>
      cases rd with | xmm _ => cases r1 with | xmm _ =>
      rcases xedMatches_and hm rfl with ⟨hic, hosz, _, _, _, hops, hm0, hm1, hs2⟩
      exact decAvxF64Scalar3 L .vmulsd hc hic hosz hops hm0 hm1 hs2
    | vdivsd rd r1 s2 =>
      cases aw with | W256 | W512 => exact xedMatches_elim hm rfl | W128 =>
      cases rd with | xmm _ => cases r1 with | xmm _ =>
      rcases xedMatches_and hm rfl with ⟨hic, hosz, _, _, _, hops, hm0, hm1, hs2⟩
      exact decAvxF64Scalar3 L .vdivsd hc hic hosz hops hm0 hm1 hs2
    | vsqrtsd rd r1 s2 =>
      cases aw with | W256 | W512 => exact xedMatches_elim hm rfl | W128 =>
      cases rd with | xmm _ => cases r1 with | xmm _ =>
      rcases xedMatches_and hm rfl with ⟨hic, hosz, _, _, _, hops, hm0, hm1, hs2⟩
      exact decAvxF64Scalar3 L .vsqrtsd hc hic hosz hops hm0 hm1 hs2
    | vfmadd231sd rd r1 s2 =>
      cases aw with | W256 | W512 => exact xedMatches_elim hm rfl | W128 =>
      cases rd with | xmm _ => cases r1 with | xmm _ =>
      rcases xedMatches_and hm rfl with ⟨hic, hosz, _, _, _, hops, hm0, hm1, hs2⟩
      exact decAvxF64Scalar3 L .vfmadd231sd hc hic hosz hops hm0 hm1 hs2
    | vucomisd r1 s2 =>
      cases aw with | W256 | W512 => exact xedMatches_elim hm rfl | W128 =>
      cases r1 with | xmm m1 =>
      rcases xedMatches_and hm rfl with ⟨hic, hosz, o0, o1, hops, ⟨nm0, hr0, hm0⟩, hs2⟩
      have hc1 := op_clean_of_filter hc (hops ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨s2', hs2', hsa2⟩ :=
        @decodeAvxRm?_of_matches L "q" .W128 s2 o1 pc x.len hc1.1 hc1.2 hs2
      refine ⟨{ len := x.len, instr := .avx .W64 .W128 (.vucomisd (.xmm m1) s2') },
        ?_, mem_avxBodyIclasses_of_eq hic (by decide), rfl, fun st next _ => by
          dsimp only [Instr.interp, AvxOperation.interp]; congr 1; funext _
          exact @avxRm_interp64_congr (decLabels _ pc) L ⟨.W64⟩ .W128 ⟨pc, pc + Int64.ofNat x.len⟩
            s2' s2 hsa2 st _ _ (fun _ _ => rfl)⟩
      refine decodeAvxBody_of_ic hic hops hosz rfl rfl ?_ rfl
      exact obind_eq hr0 (obind2_eq (decodeXmm?_of_matches hm0) hs2' rfl)
    | vcvtsi2sd n rd r1 s2 =>
      cases aw with | W256 | W512 => exact xedMatches_elim hm rfl | W128 =>
      cases rd with | xmm md => cases r1 with | xmm m1 =>
      rcases xedMatches_and hm rfl with
        ⟨hn, hic, hosz, o0, o1, o2, hops, ⟨nm0, hr0, hm0⟩, ⟨nm1, hr1, hm1⟩, hs2⟩
      have hc2 := op_clean_of_filter hc
        (hops ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
      obtain ⟨s2', hs2', hsa2⟩ :=
        @decodeVexGprRmAny?_of_matches L n hn s2 o2 pc x.len hc2.1 hc2.2 hs2
      refine ⟨{ len := x.len, instr := .avx .W64 .W128 (.vcvtsi2sd n (.xmm md) (.xmm m1) s2') },
        ?_, mem_avxBodyIclasses_of_eq hic (by decide), rfl, fun st next _ => by
          dsimp only [Instr.interp, AvxOperation.interp]; congr 1; funext _
          exact @rm_interp_congr (decLabels _ pc) L ⟨.W64⟩ n ⟨pc, pc + Int64.ofNat x.len⟩
            s2' s2 hsa2 st _ _ (fun _ _ => rfl)⟩
      refine decodeAvxBody_of_ic hic hops hosz rfl rfl ?_ rfl
      exact obind_eq hr0 (obind_eq (decodeXmm?_of_matches hm0)
        (obind_eq hr1 (obind2_eq (decodeXmm?_of_matches hm1) hs2' rfl)))
    | vcvttsd2si n rd s =>
      cases aw with | W256 | W512 => exact xedMatches_elim hm rfl | W128 =>
      rcases xedMatches_and hm rfl with
        ⟨hn, hic, hosz, o0, o1, hops, ⟨nm0, hr0, r64d, rfl, rfl⟩, hs⟩
      have hc1 := op_clean_of_filter hc (hops ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨s', hs', hsa⟩ :=
        @decodeAvxRm?_of_matches L "q" .W128 s o1 pc x.len hc1.1 hc1.2 hs
      refine ⟨{ len := x.len, instr := .avx .W64 .W128 (.vcvttsd2si n (.low r64d n) s') },
        ?_, mem_avxBodyIclasses_of_eq hic (by decide), rfl, fun st next _ => by
          dsimp only [Instr.interp, AvxOperation.interp]; congr 1; funext _
          exact @avxRm_interp64_congr (decLabels _ pc) L ⟨.W64⟩ .W128 ⟨pc, pc + Int64.ofNat x.len⟩
            s' s hsa st _ _ (fun _ _ => rfl)⟩
      refine decodeAvxBody_of_ic hic hops hosz rfl rfl ?_ rfl
      exact obind_eq hr0 (by
        rcases hn with rfl | rfl <;>
          (rw [decodeRegAny?_regName]; exact obind_eq rfl (obind_eq hs' rfl)))
    | vpand d s1 s2 =>
      cases d with | mem _ => cases aw <;> exact xedMatches_elim hm rfl | avx rd =>
      cases s1 with | mem _ => cases aw <;> exact xedMatches_elim hm rfl | avx r1 =>
      cases aw with
      | W512 => rcases (xedMatches_and hm rfl).1 with h | h <;> cases h
      | W128 | W256 => exact decAvxPd3 L .vpand hc (xedMatches_and hm rfl)
    | vpxor d s1 s2 =>
      cases d with | mem _ => cases aw <;> exact xedMatches_elim hm rfl | avx rd =>
      cases s1 with | mem _ => cases aw <;> exact xedMatches_elim hm rfl | avx r1 =>
      cases aw with
      | W512 => rcases (xedMatches_and hm rfl).1 with h | h <;> cases h
      | W128 | W256 => exact decAvxPd3 L .vpxor hc (xedMatches_and hm rfl)
    | vpcmpeq lw d s1 s2 =>
      cases lw with
      | W8 | W16 | W64 => cases aw <;> exact xedMatches_elim hm rfl
      | W32 =>
        cases d with | mem _ => cases aw <;> exact xedMatches_elim hm rfl | avx rd =>
        cases s1 with | mem _ => cases aw <;> exact xedMatches_elim hm rfl | avx r1 =>
        cases aw with
        | W512 => rcases (xedMatches_and hm rfl).1 with h | h <;> cases h
        | W128 | W256 => exact decAvxPd3 L .vpcmpeqd hc (xedMatches_and hm rfl)
    | vaddpd rd r1 s2 =>
      cases aw with
      | W128 | W256 => exact decAvxPd3 L .vaddpd hc (xedMatches_and hm rfl)
      | W512 => exact decEvexPd3 L .vaddpd hc (xedMatches_and hm rfl)
    | vsubpd rd r1 s2 =>
      cases aw with
      | W128 | W256 => exact decAvxPd3 L .vsubpd hc (xedMatches_and hm rfl)
      | W512 => exact decEvexPd3 L .vsubpd hc (xedMatches_and hm rfl)
    | vmulpd rd r1 s2 =>
      cases aw with
      | W128 | W256 => exact decAvxPd3 L .vmulpd hc (xedMatches_and hm rfl)
      | W512 => exact decEvexPd3 L .vmulpd hc (xedMatches_and hm rfl)
    | vfmadd231pd rd r1 s2 =>
      cases aw with
      | W128 | W256 => exact decAvxPd3 L .vfmadd231pd hc (xedMatches_and hm rfl)
      | W512 => exact decEvexPd3 L .vfmadd231pd hc (xedMatches_and hm rfl)
    | vunpcklpd rd r1 s2 =>
      cases aw with
      | W512 => rcases (xedMatches_and hm rfl).1 with h | h <;> cases h
      | W128 | W256 => exact decAvxPd3 L .vunpcklpd hc (xedMatches_and hm rfl)
    | vunpckhpd rd r1 s2 =>
      cases aw with
      | W512 => rcases (xedMatches_and hm rfl).1 with h | h <;> cases h
      | W128 | W256 => exact decAvxPd3 L .vunpckhpd hc (xedMatches_and hm rfl)
    | vmovdqu32 d s =>
      cases aw with
      | W128 | W256 => exact xedMatches_elim hm rfl
      | W512 => exact decEvexMov512 L false hc (xedMatches_and hm rfl)
    | vmovupd d s =>
      cases aw with
      | W128 | W256 => exact xedMatches_elim hm rfl
      | W512 => exact decEvexMov512 L true hc (xedMatches_and hm rfl)
    | vpandq rd r1 s2 =>
      cases aw with
      | W128 | W256 => exact xedMatches_elim hm rfl
      | W512 => exact decEvexPd3 L .vpandq hc (xedMatches_and hm rfl)
    | vpxorq rd r1 s2 =>
      cases aw with
      | W128 | W256 => exact xedMatches_elim hm rfl
      | W512 => exact decEvexPd3 L .vpxorq hc (xedMatches_and hm rfl)
    | vpternlog lw d s2 s3 imm =>
      cases lw with
      | W8 | W16 | W64 => cases aw <;> exact xedMatches_elim hm rfl
      | W32 =>
        cases aw with
        | W128 | W256 => exact xedMatches_elim hm rfl
        | W512 => exact decEvexVpternlogd L hc (xedMatches_and hm rfl)
    | vbroadcastsd rd s =>
      cases aw with
      | W128 => exact xedMatches_elim hm rfl
      | W256 =>
        cases rd with | ymm md =>
        rcases xedMatches_and hm rfl with ⟨hic, hosz, o0, o1, hops, ⟨nm0, hr0, hm0⟩, hs⟩
        have hc1 := op_clean_of_filter hc (hops ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        obtain ⟨s', hs', hsa⟩ :=
          @decodeAvxRm?_of_matches L "q" .W128 s o1 pc x.len hc1.1 hc1.2 hs
        refine ⟨{ len := x.len, instr := .avx .W64 .W256 (.vbroadcastsd (.ymm md) s') },
          ?_, mem_avxBodyIclasses_of_eq hic (by decide), rfl, fun st next _ => by
            dsimp only [Instr.interp, AvxOperation.interp]; congr 1; funext _
            exact @avxRm_interp64_congr (decLabels _ pc) L ⟨.W64⟩ .W128
              ⟨pc, pc + Int64.ofNat x.len⟩ s' s hsa st _ _ (fun _ _ => rfl)⟩
        refine decodeAvxBody_of_ic hic hops hosz rfl rfl ?_ rfl
        exact obind_eq hr0 (obind2_eq (decodeYmm?_of_matches hm0) hs' rfl)
      | W512 =>
        cases rd with | zmm md =>
        rcases xedMatches_and hm rfl with
          ⟨hic, hosz, o0, oMask, o1, hops, ⟨hmask, hz0, hbc0⟩, ⟨nm0, hr0, hm0⟩, hs⟩
        have hc1 := op_clean_of_filter hc
          (hops ▸ List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        obtain ⟨s', hs', hsa⟩ :=
          @decodeAvxRm?_of_matches L "q" .W128 s o1 pc x.len hc1.1 hc1.2 hs
        refine ⟨{ len := x.len, instr := .avx .W64 .W512 (.vbroadcastsd (.zmm md) s') },
          ?_, mem_avxBodyIclasses_of_eq hic (by decide), rfl, fun st next _ => by
            dsimp only [Instr.interp, AvxOperation.interp]; congr 1; funext _
            exact @avxRm_interp64_congr (decLabels _ pc) L ⟨.W64⟩ .W128
              ⟨pc, pc + Int64.ofNat x.len⟩ s' s hsa st _ _ (fun _ _ => rfl)⟩
        refine decodeAvxBody_of_ic hic hops hosz rfl (evexOk_of_eq hz0 hbc0) ?_ rfl
        change (if (true && (oMask.reg? == some "K0")) then _ else none) = _
        rw [hmask]; exact obind_eq hr0 (obind2_eq (decodeZmm?_of_matches hm0) hs' rfl)
    | vcvtps2pd rd s =>
      cases aw with | W128 | W512 => exact xedMatches_elim hm rfl | W256 =>
      cases rd with | ymm md =>
      rcases xedMatches_and hm rfl with ⟨hic, hosz, o0, o1, hops, ⟨nm0, hr0, hm0⟩, hs⟩
      have hc1 := op_clean_of_filter hc (hops ▸ List.mem_cons_of_mem _ List.mem_cons_self)
      obtain ⟨s', hs', hsa⟩ := @decodeAvxRm?_of_matches L "dq" .W128 s o1 pc x.len hc1.1 hc1.2 hs
      refine ⟨{ len := x.len, instr := .avx .W64 .W256 (.vcvtps2pd (.ymm md) s') },
        ?_, mem_avxBodyIclasses_of_eq hic (by decide), rfl, fun st next _ => by
          dsimp only [Instr.interp, AvxOperation.interp]; congr 1; funext _
          exact @avxRm_interp_congr (decLabels _ pc) L ⟨.W64⟩ .W128
            ⟨pc, pc + Int64.ofNat x.len⟩ s' s hsa st false _ _ (fun _ _ => rfl)⟩
      refine decodeAvxBody_of_ic hic hops hosz rfl rfl ?_ rfl
      exact obind_eq hr0 (obind2_eq (decodeYmm?_of_matches hm0) hs' rfl)
    | vinsertf64x4 rd r1 s2 imm =>
      cases aw with | W128 | W256 => exact xedMatches_elim hm rfl | W512 =>
      cases rd with | zmm _ => cases r1 with | zmm _ =>
      exact (decEvexInsertExtract64x4 L hc).1 (xedMatches_and hm rfl)
    | vextractf64x4 d rs imm =>
      cases aw with | W128 | W256 => exact xedMatches_elim hm rfl | W512 =>
      cases rs with | zmm _ => exact (decEvexInsertExtract64x4 L hc).2 (xedMatches_and hm rfl)
    | vinsertf128 rd r1 s2 imm =>
      cases aw with | W128 | W512 => exact xedMatches_elim hm rfl | W256 =>
      cases rd with | ymm _ => cases r1 with | ymm _ =>
      exact (decVexInsertExtract128 L hc).1 (xedMatches_and hm rfl)
    | vextractf128 d rs imm =>
      cases aw with | W128 | W512 => exact xedMatches_elim hm rfl | W256 =>
      cases rs with | ymm _ => exact (decVexInsertExtract128 L hc).2 (xedMatches_and hm rfl)
    | _ => cases aw <;> exact xedMatches_elim hm rfl

end LeanQbe.T.Amd64.Native
