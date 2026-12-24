module

public import KrakenSDM.Encodable
public import Lean
public meta import Lean

open Kraken.X64

/-!
# What is covered

Two statements of coverage, both in Kraken's terms:

- `opCoverage`: every constructor of Kraken's `Operation` and `AvxOperation`, with how far
  `KrakenSDM` covers it. The build checks that the table lists exactly the constructors, in order,
  so a constructor added to Kraken breaks the build until it is classified here. A label that
  claims a proof (`.proved`, `.partial`) needs a witness, an instruction of that constructor that is in scope, encodable
  and in `Instr.proved` (`provedWitnesses`, `witnesses_ok`), so no label is vacuous.
- `Instr.proved`: the instructions with a `MatchesSDM` and `Placeable` theorem, shape by shape.
  One theorem, `proved_matches` (`Proofs/Coverage.lean`), gives both for every such instruction.
  It is a proof detail: `proved_of_encodable` (`Proofs/Headline.lean`) shows it contains every
  instruction the encoder accepts except `Instr.excluded`, and the headline `kraken_matches_sdm`
  is stated without it.
-/

open Lean Elab Command

/-- `check_coverage t for I` fails unless the names in table `t` are exactly the constructors of
inductive `I`, in declaration order. -/
elab "check_coverage " t:ident " for " i:ident : command => do
  let iN ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo i
  let tN ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo t
  let some (.inductInfo ii) := (← getEnv).find? iN | throwError "{iN} is not an inductive type"
  let names ← liftTermElabM do
    let e ← Meta.reduce (mkConst tN) (skipTypes := false)
    let some (_, es) := e.listLit? | throwError "{tN} does not reduce to a list literal"
    es.mapM fun p => do
      let p ← Meta.whnf p
      let args := p.getAppArgs
      unless args.size == 4 do throwError "an entry of {tN} is not a pair"
      -- A name literal `` `mov `` is `Name.str Name.anonymous "mov"`.
      let lit := args[2]!.find? fun e => e.isStringLit
      let some (.lit (.strVal s)) := lit | throwError "an entry of {tN} does not start with a name literal"
      let n := Name.mkSimple s
      return n
  let ctors := ii.ctors.map (·.componentsRev.head!)
  unless names == ctors do
    throwError "{tN} lists {names}, but {iN} has constructors {ctors}"

/-- `check_witnesses ws for t₁ t₂` fails, naming them, unless every constructor that the coverage
tables `t₁` (`Operation`) and `t₂` (`AvxOperation`) label `.proved` or `.partial` is the
constructor of some instruction in the list `ws` (`provedWitnesses`). A readable error message
only: `witnesses_ok` is the kernel's check of the same and more. -/
elab "check_witnesses " ws:ident " for " t1:ident t2:ident : command => do
  let wsN ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo ws
  let t1N ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo t1
  let t2N ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo t2
  let missing ← liftTermElabM do
    -- The constructor names of the witnesses, as `regular.add`, `avx.vpand`.
    let mut seen : List String := []
    let mut rest ← Meta.whnf (mkConst wsN)
    while rest.isAppOfArity ``List.cons 3 do
      let i ← Meta.whnf rest.appFn!.appArg!
      let op ← Meta.whnf i.appArg!
      let some k := i.getAppFn.constName? | throwError "a witness is not a constructor term"
      let some c := op.getAppFn.constName? | throwError "a witness's operation is not a constructor term"
      seen := s!"{k.componentsRev.head!}.{c.componentsRev.head!}" :: seen
      rest ← Meta.whnf rest.appArg!
    let mut missing : Array String := #[]
    for (tN, kind) in [(t1N, "regular"), (t2N, "avx")] do
      let e ← Meta.reduce (mkConst tN) (skipTypes := false)
      let some (_, es) := e.listLit? | throwError "{tN} does not reduce to a list literal"
      for p in es do
        let p ← Meta.whnf p
        let args := p.getAppArgs
        unless args.size == 4 do throwError "an entry of {tN} is not a pair"
        let some (.lit (.strVal n)) := args[2]!.find? (·.isStringLit)
          | throwError "an entry of {tN} does not start with a name literal"
        let c ← Meta.whnf args[3]!
        let claims := c.isConstOf `KrakenSDM.Spec.Coverage.proved ||
          c.isConstOf `KrakenSDM.Spec.Coverage.«partial»
        if claims && !seen.contains s!"{kind}.{n}" then missing := missing.push n
    return missing
  unless missing.isEmpty do
    throwError "labelled `.proved` or `.partial` in the coverage tables, but without a witness in \
      `provedWitnesses`: {missing}; add one, or label the constructor `.tested`"

@[expose] public section

namespace KrakenSDM.Spec

/-- How far `KrakenSDM` covers a Kraken constructor. -/
inductive Coverage
  /-- Every shape of this constructor that the toolchain encodes in 64-bit mode is in scope
  (`Instr.inScope`), and every instruction of it that the encoder accepts is in `Instr.proved`, so
  has `MatchesSDM` and `Placeable`. Shapes with no encoding (a byte-lane `psll`, `vpand` on a zmm
  register: no such instruction, the assembler rejects them; `Instr.knownGap`) do not count
  against it.
  The differential test fails if it places an instruction of a `.proved` constructor that
  `Instr.proved` does not cover (`OVERCLAIMED`); for instructions outside `Instr.excluded` this is
  also a theorem, `proved_of_encodable`. The build checks that the label is not empty: some
  instruction of the constructor in `provedWitnesses` is in scope, encodable and in
  `Instr.proved` (`witnesses_ok`). -/
  | proved
  /-- Proved where in scope, as for `.proved`, but some shapes the toolchain encodes are out of
  scope: a gap in `Instr.knownGap` (`Scope.lean`) with its `GAPS.md` entry (for `xchg`, a memory
  operand: GAP-3). Checked like `.proved`: the differential test (`OVERCLAIMED`),
  `proved_of_encodable` and a witness. Both labels count only the shapes Kraken's parser produces:
  the `addr32` shapes it never writes are out of scope by design (`Instr.knownGap`), and would
  otherwise make every constructor `.partial`. -/
  | «partial»
  /-- Some, or none, of the encoder's instructions for this constructor are proved; all are
  encoded and run by the differential test. -/
  | tested
  /-- Not yet encoded: neither tested nor proved. -/
  | unmapped
  /-- The spec has no form for it at the pinned commit: no instruction file and no `xed_iform`.
  Intel lists these as not yet published (https://github.com/intel/SDM/issues/11). -/
  | noSpec
  /-- An assembler directive, not an instruction: the bytes the assembler emits for it are not a
  function of the Kraken term (they depend on its address and on the assembler), so there is no
  SDM form to match and no `MatchesSDM`. Not a gap in the per-instruction coverage; what Kraken
  claims about it is recorded in `GAPS.md`. -/
  | directive
  deriving DecidableEq, Repr

/-- Each constructor of Kraken's `Operation`, in declaration order, with its coverage. -/
def opCoverage : List (Name × Coverage) :=
  [(`mov, .proved), (`movbe, .proved), (`movsx, .proved), (`movzx, .proved),
   -- kraken#409: `cbw`/`cwde`/`cdqe` (`98`) and `cwd`/`cdq`/`cqo` (`99`), at 16, 32 and 64 bits.
   (`cbw, .proved), (`cwd, .proved),
   (`push, .proved), (`pop, .proved),
   -- `movs`, `stos`: proved at a 64-bit address size, with and without `rep`, and without `rep` at a
   -- 32-bit one (`addr32`); `rep` at a 32-bit one is tested only: a zero count there is unsound until
   -- kraken#252 (GAPS.md, GAP-14).
   (`setcc, .proved), (`cmovcc, .proved), (`movs, .tested), (`stos, .tested), (`lea, .proved),
   (`add, .proved), (`adc, .proved), (`adcx, .proved), (`adox, .proved), (`inc, .proved),
   (`dec, .proved), (`neg, .proved), (`sub, .proved), (`sbb, .proved), (`cmp, .proved),
   (`mul, .proved), (`mulx, .proved), (`imul1, .proved), (`imul, .proved),
   (`div, .proved), (`idiv, .proved), (`test, .proved),
   (`and, .proved), (`not, .proved), (`or, .proved), (`xor, .proved), (`shl, .proved),
   (`shr, .proved), (`sar, .proved), (`shld, .proved), (`shrd, .proved), (`rol, .proved),
   (`ror, .proved), (`rcl, .proved), (`rcr, .proved), (`bswap, .proved),
   (`tzcnt, .proved), (`lzcnt, .proved), (`bsf, .proved), (`bsr, .proved), (`popcnt, .proved),
   (`bt, .proved), (`bts, .proved), (`btr, .proved),
   -- `xchg`: between registers; with a memory operand it locks implicitly, out of scope (GAP-3).
   (`btc, .proved), (`xchg, .partial), (`rorx, .proved), (`shlx, .proved),
   (`shrx, .proved), (`sarx, .proved),
   -- kraken#408 (BMI1, BMI2), at 32 and 64 bits.
   (`andn, .proved), (`bextr, .proved), (`blsi, .proved), (`blsmsk, .proved), (`blsr, .proved),
   (`bzhi, .proved), (`pdep, .proved), (`pext, .proved),
   (`cld, .proved),
   (`std, .proved), (`jcc, .proved),
   -- `jrcxz` (kraken#255): `JRCXZ_RELBRb` (`E3 cb`) and, at a 32-bit address size,
   -- `JECXZ_RELBRb_1` (`67 E3 cb`). `jcxz` (16-bit address size) has no 64-bit-mode encoding.
   (`jrcxz, .proved),
   -- `loop` (kraken#366): `LOOP_RELBRb` (`E2 cb`), `LOOPE_RELBRb_2` (`E1 cb`) and
   -- `LOOPNE_RELBRb_2` (`E0 cb`), with a `67` at a 32-bit address size (`loopl`). `loopw` (16-bit
   -- address size) has no 64-bit-mode encoding.
   (`loop, .proved),
   (`jmp, .proved), (`call, .proved), (`ret, .proved),
   -- `nop`: interim spec `interim/NOP.xml` (intel/SDM#11): the one-byte `90`. Sized NOPs
   -- (`.nop n`, `.nops n`) and `.align` are directives since kraken#381, not instructions.
   (`nop, .proved),
   -- `prefetch` (kraken#336): the spec's `PREFETCHh` forms are not translated yet.
   (`prefetch, .unmapped)]

/-- Each constructor of Kraken's `AvxOperation`, in declaration order, with its coverage. -/
def avxCoverage : List (Name × Coverage) :=
  [(`movups, .proved), (`vmovups, .proved), (`movaps, .proved),
   (`vmovaps, .proved), (`vmovdqa, .proved), (`subps, .proved),
   -- `padd`, `vpadd`, `vpror`, the shifts and `vpermi2` (kraken#349, #350, #352), and `vpternlog`
   -- (kraken#422), take the lane width. `padd`, `vpadd` and `vpermi2` are encoded and proved at every
   -- lane width; the shifts (`psll`, `psrl`, `vpsll`, `vpsrl`) at word, doubleword and quadword
   -- lanes; `vpror` and `vpternlog` at doubleword and quadword lanes.
   (`addps, .proved), (`movdqu, .proved), (`movdqa, .proved),
   -- Legacy `movd`/`movq` and `pcmpeq` (kraken#395).
   (`movToAvx, .proved), (`movFromAvx, .proved),
   (`padd, .proved), (`pcmpeq, .proved),
   (`pshufb, .proved),
   -- Legacy SSE2 bitwise and unpack operations (kraken#350, #352).
   (`pand, .proved), (`pandn, .proved), (`por, .proved), (`pxor, .proved),
   -- Packed logical shifts (kraken#350): word, doubleword and quadword lanes, by an immediate, an
   -- xmm register or memory (`pshiftForms`); `vpror` at 32- and 64-bit lanes. Byte lanes have no
   -- encoding the toolchain emits.
   (`psll, .proved), (`psrl, .proved),
   (`punpckl, .proved), (`punpckh, .proved),
   (`pshufd, .proved), (`palignr, .proved), (`pblendw, .proved),
   (`vmovdqu, .proved), (`vmovIn, .proved), (`vmovOut, .proved), (`vmovq, .proved),
   -- No `VZEROUPPER`, `VPRORD` or `VPRORQ` form at the pin (intel/SDM#11); all have interim specs in
   -- `bugfinders/KrakenSDM/interim/`.
   (`vzeroupper, .proved), (`sha256rnds2, .proved), (`sha256msg1, .proved), (`sha256msg2, .proved),
   (`vmovdqu32, .proved), (`vmovdqa32, .proved), (`vpadd, .proved),
   -- `vpcmpeq` (kraken#395, VEX only). `vperm` (kraken#395): encoded and proved at every lane width
   -- (`vpermd`/`vpermq` have no xmm form).
   (`vpcmpeq, .proved), (`vperm, .proved), (`vpror, .proved),
   (`vpternlog, .proved), (`vpshufb, .proved), (`vshufps, .proved),
   (`vpermi2, .proved), (`vinserti64x4, .proved),
   (`vpsll, .proved), (`vpsrl, .proved),
   -- AVX2 bitwise operations (kraken#350): VEX only, proved.
   (`vpand, .proved), (`vpandn, .proved), (`vpor, .proved), (`vpxor, .proved),
   -- AVX2 unpack and permute operations (kraken#352).
   (`vpunpckl, .proved), (`vpunpckh, .proved), (`vperm2i128, .proved),
   -- Carry-less multiplication (kraken#393).
   (`pclmulqdq, .proved), (`vpclmulqdq, .proved)]

check_coverage opCoverage for Operation
check_coverage avxCoverage for AvxOperation

/-- An instruction's entry in the coverage table. -/
def _root_.Kraken.X64.Instr.coverage : Instr → Coverage
  | .regular _ _ op => ((opCoverage[op.ctorIdx]?).map (·.2)).getD .unmapped
  | .avx _ _ op => ((avxCoverage[op.ctorIdx]?).map (·.2)).getD .unmapped

/-- The operand shapes proved for the two-operand ALU operations and for `mov`: a register destination and a
register, memory or immediate source, or a memory destination and a register or immediate source;
every memory operand in scope (`AddrExpr.inScope`). -/
def aluShape {w} : Dst w → Operand w → Bool
  | .reg _, .regOrMem (.reg _) => true
  | .reg _, .regOrMem (.mem m) => m.inScope
  | .mem m, .regOrMem (.reg _) => m.inScope
  | .reg _, .imm _ => true
  | .mem m, .imm _ => m.inScope
  | .mem _, .regOrMem (.mem _) => false

/-- The operand shapes proved for a legacy SSE `op xmm, xmm/m128`: `xmm0` to `xmm15`, and every memory
operand in scope. -/
def xmmShape : AvxDst .W128 → AvxRegOrMem .W128 → Bool
  | .avx (.xmm d), .avx (.xmm s) => d.num < 16 && s.num < 16
  | .avx (.xmm d), .mem m => d.num < 16 && m.inScope
  | _, _ => false

/-- The shapes of two- and three-operand `imul` the encoder emits: `imul r, r/m`, `imul r, imm` and
`imul r, r/m, imm`, with every memory operand in scope. -/
def imulShape {w} : Option (Dst w) → RegOrMem w → Operand w → Bool
  | none, .reg _, .regOrMem s => s.inScope
  | none, .reg _, .imm _ => true
  | some (.reg _), s, .imm _ => s.inScope
  | _, _, _ => false

/-- `Instr.proved` for a legacy operation at 64-bit address size. -/
def opProved : (w : Width) → Operation w → Bool
  | _, .add dst src | _, .adc dst src | _, .sub dst src
  | _, .sbb dst src | _, .and dst src | _, .or dst src
  | _, .xor dst src => aluShape dst src
  | _, .cmp dst src | _, .test dst src => aluShape dst src
  | .W64, .push (.regOrMem (.reg _)) | .W16, .push (.regOrMem (.reg _)) => true
  | .W64, .push (.regOrMem (.mem m)) | .W16, .push (.regOrMem (.mem m)) => m.inScope
  | .W64, .push (.imm _) | .W16, .push (.imm _) => true
  | _, .inc d | _, .dec d | _, .neg d
  | _, .not d => d.inScope
  | .W64, .pop (.reg _) | .W16, .pop (.reg _) => true
  | .W64, .pop (.mem m) | .W16, .pop (.mem m) => m.inScope
  | _, .mul src => src.inScope
  | _, .imul1 src => src.inScope
  | _, .div src | _, .idiv src => src.inScope
  | w, .adcx _ src | w, .adox _ src => (w == .W32 || w == .W64) && src.inScope
  | w, .mulx _ _ src => (w == .W32 || w == .W64) && src.inScope
  | w, .rorx _ src _ | w, .shlx _ src _ | w, .shrx _ src _ | w, .sarx _ src _ =>
    (w == .W32 || w == .W64) && src.inScope
  | w, .andn _ _ src | w, .pdep _ _ src | w, .pext _ _ src => (w == .W32 || w == .W64) && src.inScope
  | w, .bextr _ src _ | w, .bzhi _ src _ => (w == .W32 || w == .W64) && src.inScope
  | w, .blsi _ src | w, .blsmsk _ src | w, .blsr _ src => (w == .W32 || w == .W64) && src.inScope
  | w, .imul dst src1 src2 => w != .W8 && imulShape dst src1 src2
  | _, .jcc _ _ => true
  | _, .jrcxz _ => true
  | _, .loop _ _ => true
  | _, .jmp (.rel _) => true
  | _, .call (.rel _) => true
  | _, .jmp (.reg _) => true
  | _, .call (.reg _) => true
  | _, .jmp (.mem m) => m.inScope
  | _, .call (.mem m) => m.inScope
  | _, .ret => true
  | _, .cld | _, .std => true
  | w, .cbw | w, .cwd => w != .W8
  | .W32, .bswap _ | .W64, .bswap _ => true
  | .W8, .setcc _ (.reg _) => true
  | .W8, .setcc _ (.mem m) => m.inScope
  | w, .cmovcc _ _ src => w != .W8 && src.inScope
  | w, .tzcnt _ src | w, .lzcnt _ src | w, .popcnt _ src | w, .bsf _ src | w, .bsr _ src =>
    w != .W8 && src.inScope
  -- A memory bit offset has no encoding.
  | w, .bt dst (.regOrMem (.reg _)) | w, .bt dst (.imm _) | w, .bts dst (.regOrMem (.reg _))
  | w, .bts dst (.imm _) | w, .btr dst (.regOrMem (.reg _)) | w, .btr dst (.imm _)
  | w, .btc dst (.regOrMem (.reg _)) | w, .btc dst (.imm _) => w != .W8 && dst.inScope
  -- A memory destination is out of scope: the exchange locks implicitly (GAP-3).
  | _, .xchg (.reg _) _ => true
  | _, .nop => true
  | _, .mov dst src => aluShape dst src
  | w, .movsx (.reg _) src | w, .movzx (.reg _) src => w != .W8 && src.inScope
  | w, .movbe dst src => w != .W8 && isMem dst != isMem src && dst.inScope && src.inScope
  | w, .lea _ m => w != .W8 && m.inScope
  | _, .movs _ | _, .stos _ => true
  | _, .shl _ _ | _, .shr _ _ | _, .sar _ _ | _, .rol _ _ | _, .ror _ _ | _, .rcl _ _ | _, .rcr _ _ => true
  | w, .shld _ _ _ | w, .shrd _ _ _ => w != .W8
  | _, _ => false

/-- `Instr.proved` for the VEX move `vmovdqu` (and `vmovups` where VEX reaches): between
`xmm0`..`xmm15`, between `ymm0`..`ymm15`, or between one of them and a memory operand in scope. -/
def vexMovProved : (w : AvxWidth) → AvxDst w → AvxRegOrMem w → Bool
  | .W128, .avx (.xmm d), .avx (.xmm s) | .W256, .avx (.ymm d), .avx (.ymm s) => d.num < 16 && s.num < 16
  | .W128, .avx (.xmm r), .mem m | .W128, .mem m, .avx (.xmm r)
  | .W256, .avx (.ymm r), .mem m | .W256, .mem m, .avx (.ymm r) => r.num < 16 && m.inScope
  | _, _, _ => false

/-- `Instr.proved` for the AVX-512 moves `vmovdqu32` and `vmovdqa32` (EVEX), and for `vmovups` (VEX
where it reaches, EVEX elsewhere): between two of the 32 vector registers, or between one of them
and a memory operand in scope, at every vector length. -/
def evexMovProved : (w : AvxWidth) → AvxDst w → AvxRegOrMem w → Bool
  | _, .avx _, .avx _ => true
  | _, .avx _, .mem m | _, .mem m, .avx _ => m.inScope
  | _, .mem _, .mem _ => false

/-- `Instr.proved` for AVX-512 `vpternlogd` and `vpternlogq` (EVEX): the destination and the second operand two of
the 32 vector registers, the third a register or a memory operand in scope, at every vector length. -/
def ternProved : (w : AvxWidth) → AvxDst w → AvxRegOrMem w → AvxRegOrMem w → Bool
  | _, .avx _, .avx _, .avx _ => true
  | _, .avx _, .avx _, .mem m => m.inScope
  | _, _, _, _ => false

/-- `Instr.proved` for AVX-512 `vprord` and `vprorq` (EVEX): the destination one of the 32 vector registers,
the source a register or a memory operand in scope, at every vector length. -/
def prordProved : (w : AvxWidth) → AvxDst w → AvxRegOrMem w → Bool
  | _, .avx _, .avx _ => true
  | _, .avx _, .mem m => m.inScope
  | _, _, _ => false

/-- `Instr.proved` for AVX `vmovd`/`vmovq` into any xmm register (VEX for `xmm0`..`xmm15`, EVEX
above), from a 32- or 64-bit register or memory. -/
def vmovInProved : (n : Width) → AvxReg .W128 → RegOrMem n → Bool
  | n, .xmm _, .reg (.low _ _) => n == .W32 || n == .W64
  | n, .xmm _, .mem m => (n == .W32 || n == .W64) && m.inScope
  | _, _, _ => false

/-- `Instr.proved` for AVX `vmovd`/`vmovq` out of any xmm register (VEX for `xmm0`..`xmm15`, EVEX
above), into a 32- or 64-bit register or memory. -/
def vmovOutProved : (n : Width) → Dst n → AvxReg .W128 → Bool
  | n, .reg (.low _ _), .xmm _ => n == .W32 || n == .W64
  | n, .mem m, .xmm _ => (n == .W32 || n == .W64) && m.inScope
  | _, _, _ => false

/-- `Instr.proved` for SSE2 `movd`/`movq` into `xmm0`..`xmm15` from a 32- or 64-bit register or
memory. -/
def sseMovInProved : (n : Width) → AvxReg .W128 → RegOrMem n → Bool
  | n, .xmm d, .reg (.low _ _) => (n == .W32 || n == .W64) && d.num < 16
  | n, .xmm d, .mem m => (n == .W32 || n == .W64) && d.num < 16 && m.inScope
  | _, _, _ => false

/-- `Instr.proved` for SSE2 `movd`/`movq` out of `xmm0`..`xmm15` into a 32- or 64-bit register or
memory. -/
def sseMovOutProved : (n : Width) → Dst n → AvxReg .W128 → Bool
  | n, .reg (.low _ _), .xmm s => (n == .W32 || n == .W64) && s.num < 16
  | n, .mem m, .xmm s => (n == .W32 || n == .W64) && s.num < 16 && m.inScope
  | _, _, _ => false

/-- `Instr.proved` for AVX `vpaddd` on any of the 32 registers at every vector length (VEX for xmm
and ymm registers 0 to 15, EVEX elsewhere), the last source also memory. -/
def vpadddProved : (w : AvxWidth) → AvxDst w → AvxRegOrMem w → AvxRegOrMem w → Bool
  | _, .avx _, .avx _, .avx _ => true
  | _, .avx _, .avx _, .mem m => m.inScope
  | _, _, _, _ => false

/-- `Instr.proved` for AVX2 `vpand`, `vpandn`, `vpor`, `vpxor` (VEX only): xmm or ymm registers 0 to 15,
the last source also memory. -/
def vex3Proved : (w : AvxWidth) → AvxDst w → AvxRegOrMem w → AvxRegOrMem w → Bool
  | .W128, .avx (.xmm d), .avx (.xmm a), .avx (.xmm b) | .W256, .avx (.ymm d), .avx (.ymm a), .avx (.ymm b) =>
    d.num < 16 && a.num < 16 && b.num < 16
  | .W128, .avx (.xmm d), .avx (.xmm a), .mem m | .W256, .avx (.ymm d), .avx (.ymm a), .mem m =>
    d.num < 16 && a.num < 16 && m.inScope
  | _, _, _, _ => false

/-- `Instr.proved` for AVX `vpsrld` by an immediate, on any of the 32 registers at every vector length
(VEX for xmm and ymm registers 0 to 15, EVEX elsewhere), the source also memory (EVEX). -/
def vpsrldProved : (w : AvxWidth) → AvxDst w → AvxRegOrMem w → ConstExpr → Bool
  | _, .avx _, .avx _, _ => true
  | _, .avx _, .mem m, _ => m.inScope
  | _, _, _, _ => false

/-- `Instr.proved` for AVX-512 `vinserti64x4` (EVEX, zmm only): the destination and the first source
two of the 32 zmm registers, the second a ymm register or a 256-bit memory operand in scope. -/
def insProved : (w : AvxWidth) → AvxDst .W512 → AvxRegOrMem .W512 → AvxRegOrMem .W256 → Bool
  | .W512, .avx _, .avx _, .avx _ => true
  | .W512, .avx _, .avx _, .mem m => m.inScope
  | _, _, _, _ => false

/-- `Instr.proved` for AVX2 `vperm2i128` (VEX, ymm only): ymm registers 0 to 15, the second source
also a 256-bit memory operand in scope. -/
def vperm2i128Proved : AvxDst .W256 → AvxRegOrMem .W256 → AvxRegOrMem .W256 → Bool
  | .avx (.ymm d), .avx (.ymm a), .avx (.ymm b) => d.num < 16 && a.num < 16 && b.num < 16
  | .avx (.ymm d), .avx (.ymm a), .mem m => d.num < 16 && a.num < 16 && m.inScope
  | _, _, _ => false

/-- `Instr.proved` for legacy SSE2 `psll n`/`psrl n` (`sseShiftRows`): `xmm0`..`xmm15` as the
destination, by an immediate, by one of `xmm0`..`xmm15`, or by a 128-bit memory operand in scope. -/
def sseShiftProved : (w : AvxWidth) → AvxDst w → AvxShiftCount → Bool
  | .W128, .avx (.xmm d), .imm8 _ => d.num < 16
  | .W128, .avx (.xmm d), .regOrMem (.avx (.xmm s)) => d.num < 16 && s.num < 16
  | .W128, .avx (.xmm d), .regOrMem (.mem m) => d.num < 16 && m.inScope
  | _, _, _ => false

/-- `Instr.proved` for AVX `vpsll n`/`vpsrl n` (`vshiftRows`) on any of the 32 registers at every
vector length (VEX for xmm and ymm registers 0 to 15, EVEX elsewhere): by an immediate from a
register or a memory operand in scope (EVEX), or by an xmm register or a memory operand in scope. -/
def vshiftProved : (w : AvxWidth) → AvxDst w → AvxRegOrMem w → AvxShiftCount → Bool
  | _, .avx _, .avx _, .imm8 _ => true
  | _, .avx _, .mem m, .imm8 _ => m.inScope
  | _, .avx _, .avx _, .regOrMem (.avx _) => true
  | _, .avx _, .avx _, .regOrMem (.mem m) => m.inScope
  | _, _, _, _ => false

/-- `Instr.proved` for an SSE or AVX operation at 64-bit address size. -/
def avxProved : (w : AvxWidth) → AvxOperation w → Bool
  | .W128, .padd _ (.avx (.xmm d)) (.avx (.xmm s)) => d.num < 16 && s.num < 16
  | .W128, .padd _ (.avx (.xmm d)) (.mem m) => d.num < 16 && m.inScope
  | .W128, .pand dst src | .W128, .pandn dst src | .W128, .por dst src | .W128, .pxor dst src => xmmShape dst src
  | .W128, .pcmpeq _ dst src => xmmShape dst src
  | .W128, .movdqa (.avx (.xmm d)) (.avx (.xmm s)) => d.num < 16 && s.num < 16
  | .W128, .movdqa (.avx (.xmm d)) (.mem m) => d.num < 16 && m.inScope
  | .W128, .movdqa (.mem m) (.avx (.xmm s)) => s.num < 16 && m.inScope
  | .W128, .movaps (.avx (.xmm d)) (.avx (.xmm s)) => d.num < 16 && s.num < 16
  | .W128, .movaps (.avx (.xmm d)) (.mem m) => d.num < 16 && m.inScope
  | .W128, .movaps (.mem m) (.avx (.xmm s)) => s.num < 16 && m.inScope
  | .W128, .movups (.avx (.xmm d)) (.avx (.xmm s)) => d.num < 16 && s.num < 16
  | .W128, .movups (.avx (.xmm d)) (.mem m) => d.num < 16 && m.inScope
  | .W128, .movups (.mem m) (.avx (.xmm s)) => s.num < 16 && m.inScope
  | .W128, .movdqu (.avx (.xmm d)) (.avx (.xmm s)) => d.num < 16 && s.num < 16
  | .W128, .movdqu (.avx (.xmm d)) (.mem m) => d.num < 16 && m.inScope
  | .W128, .movdqu (.mem m) (.avx (.xmm s)) => s.num < 16 && m.inScope
  | .W128, .addps (.avx (.xmm d)) (.avx (.xmm s)) => d.num < 16 && s.num < 16
  | .W128, .addps (.avx (.xmm d)) (.mem m) => d.num < 16 && m.inScope
  | .W128, .subps (.avx (.xmm d)) (.avx (.xmm s)) => d.num < 16 && s.num < 16
  | .W128, .subps (.avx (.xmm d)) (.mem m) => d.num < 16 && m.inScope
  | .W128, .palignr (.avx (.xmm d)) (.avx (.xmm s)) _ => d.num < 16 && s.num < 16
  | .W128, .palignr (.avx (.xmm d)) (.mem m) _ => d.num < 16 && m.inScope
  | .W128, .pblendw (.avx (.xmm d)) (.avx (.xmm s)) _ => d.num < 16 && s.num < 16
  | .W128, .pblendw (.avx (.xmm d)) (.mem m) _ => d.num < 16 && m.inScope
  | .W128, .pclmulqdq (.avx (.xmm d)) (.avx (.xmm s)) _ => d.num < 16 && s.num < 16
  | .W128, .pclmulqdq (.avx (.xmm d)) (.mem m) _ => d.num < 16 && m.inScope
  | .W128, .pshufd (.avx (.xmm d)) (.avx (.xmm s)) _ => d.num < 16 && s.num < 16
  | .W128, .pshufd (.avx (.xmm d)) (.mem m) _ => d.num < 16 && m.inScope
  | .W128, .pshufb (.avx (.xmm d)) (.avx (.xmm s)) => d.num < 16 && s.num < 16
  | .W128, .pshufb (.avx (.xmm d)) (.mem m) => d.num < 16 && m.inScope
  | .W128, .punpckl _ dst src | .W128, .punpckh _ dst src => xmmShape dst src
  | w, .vpunpckl _ dst a b | w, .vpunpckh _ dst a b => vpadddProved w dst a b
  | w, .vmovdqu dst src => evexMovProved w dst src
  | w, .vmovdqu32 dst src | w, .vmovdqa32 dst src | w, .vmovups dst src => evexMovProved w dst src
  | w, .vmovaps dst src | w, .vmovdqa dst src => evexMovProved w dst src
  | w, .vpternlog .W32 dst a b _ | w, .vpternlog .W64 dst a b _ => ternProved w dst a b
  | w, .vshufps dst a b _ => ternProved w dst a b
  | w, .vpclmulqdq dst a b _ => ternProved w dst a b
  | w, .vpshufb dst a b | w, .vpermi2 _ dst a b => vpadddProved w dst a b
  | w, .vperm n dst a b => permWidth n w && vpadddProved w dst a b
  | w, .vinserti64x4 dst a b _ => insProved w dst a b
  | .W256, .vperm2i128 dst a b _ => vperm2i128Proved dst a b
  | w, .vpror .W32 dst src _ | w, .vpror .W64 dst src _ => prordProved w dst src
  | w, .psll n dst c | w, .psrl n dst c => shiftLane n && sseShiftProved w dst c
  | .W128, .vmovIn n d src => vmovInProved n d src
  | .W128, .vmovOut n dst s => vmovOutProved n dst s
  | .W128, .movToAvx n d src => sseMovInProved n d src
  | .W128, .movFromAvx n dst s => sseMovOutProved n dst s
  | w, .vpadd _ dst a b => vpadddProved w dst a b
  | w, .vpand dst a b | w, .vpandn dst a b | w, .vpor dst a b | w, .vpxor dst a b => vex3Proved w dst a b
  | w, .vpcmpeq _ dst a b => vex3Proved w dst a b
  | w, .vpsrl .W32 dst src (.imm8 c) => vpsrldProved w dst src c
  | w, .vpsrl n dst src c | w, .vpsll n dst src c => shiftLane n && vshiftProved w dst src c
  | _, .vzeroupper => true
  | .W128, .vmovq (.xmm _) (.xmm _) => true
  | .W128, .sha256msg1 dst src | .W128, .sha256msg2 dst src
  | .W128, .sha256rnds2 dst src => xmmShape dst src
  | _, _ => false

/-- The instructions with a `MatchesSDM` and `Placeable` theorem (`proved_matches`), at 64-bit
address size. "A memory operand in scope" is any `AddrExpr.inScope` admits: a base register or
none (an absolute address, or an index alone), with or without an index, or `rip`.

- `add`, `adc`, `sub`, `sbb`, `and`, `or` and `xor` at every width, in the shapes `aluShape`
  admits, with any constant, including labels, as the immediate; also at a 32-bit address size
  (`67`) in the shapes with a memory operand, every operand `AddrExpr.inScope32` admits;
- `cmp` and `test` at every width, in the same shapes (the first operand as the destination), and
  likewise at a 32-bit address size;
- `push` from a register, an immediate (any constant) or memory, at 64 and 16 bits; from memory
  also at a 32-bit address size (`67`), every operand `AddrExpr.inScope32` admits;
- `inc`, `dec`, `neg` and `not` at every width, into a register or a memory operand in scope; into
  memory also at a 32-bit address size (`67`), every operand `AddrExpr.inScope32` admits;
- `pop` into a register or memory, at 64 and 16 bits; into memory also at a 32-bit address size
  (`67`), every operand `AddrExpr.inScope32` admits;
- `mul` and one-operand `imul` at every width from a register or memory operand in scope; from
  memory also at a 32-bit address size (`67`), every operand `AddrExpr.inScope32` admits;
- `div` and `idiv` at every width from a register or memory operand in scope, including the
  divisors and dividends that raise #DE (both sides fault); from memory also at a 32-bit address
  size (`67`), every operand `AddrExpr.inScope32` admits;
- `adcx` and `adox` at 32 and 64 bits from a register or memory operand in scope, on a processor
  with ADX (`Instr.features`); from memory also at a 32-bit address size (`67`), every operand
  `AddrExpr.inScope32` admits;
- `mulx` at 32 and 64 bits from a register or memory operand in scope, any two destinations (the
  same one included), on a processor with BMI2 (`Instr.features`); from memory also at a 32-bit
  address size (`67` before the VEX prefix), every operand `AddrExpr.inScope32` admits;
- `shlx`, `shrx` and `sarx` at 32 and 64 bits from a register or memory operand in scope, any
  destination and count register, and `rorx` likewise with any constant that fits a byte as the
  count, on a processor with BMI2 (`Instr.features`); from memory also at a 32-bit address size,
  every operand `AddrExpr.inScope32` admits;
- `andn` (BMI1), `pdep` and `pext` (BMI2) at 32 and 64 bits from a register or memory operand in
  scope, any three registers, on a processor with the feature (`Instr.features`); from memory also
  at a 32-bit address size, every operand `AddrExpr.inScope32` admits;
- `bextr` (BMI1) and `bzhi` (BMI2) at 32 and 64 bits from a register or memory operand in scope,
  any destination and control or index register, on a processor with the feature
  (`Instr.features`); from memory also at a 32-bit address size, every operand
- `blsi`, `blsmsk` and `blsr` at 32 and 64 bits from a register or memory operand in scope, any
  destination (the source register included), on a processor with BMI1 (`Instr.features`); from
  memory also at a 32-bit address size (`67` before the VEX prefix), every operand
  `AddrExpr.inScope32` admits;
- two- and three-operand `imul` at 16, 32 and 64 bits in the shapes `imulShape` admits (every shape
  an assembler encodes without APX), with any constant as the immediate; with a memory operand also
  at a 32-bit address size (`67`), every operand `AddrExpr.inScope32` admits;
- `jcc` to any label;
- `jrcxz` to any label, and `jecxz` (a 32-bit address size, `67`); only a `rel8` form exists, so
  the encoder accepts only a label in its range;
- `loop`, `loope` and `loopne` to any label, also at a 32-bit address size (`loopl`, `67`); likewise
  `rel8` only;
- `jmp` and `call` to a relative target (any constant), through a register, or through a memory operand in scope; through memory
  also at a 32-bit address size (`67`), every operand `AddrExpr.inScope32` admits;
- `ret`;
- `cld` and `std`;
- `cbw`, `cwde` and `cdqe`, and `cwd`, `cdq` and `cqo` (Kraken's `cbw` and `cwd` at 16, 32 and 64
  bits);
- `bswap` at 32 and 64 bits;
- `setcc` into any 8-bit register or memory operand in scope, every condition; into memory also at
  a 32-bit address size (`67`), every operand `AddrExpr.inScope32` admits;
- `cmovcc` at 16, 32 and 64 bits from a register or memory operand in scope, every condition; from
  memory also at a 32-bit address size (`67`), every operand `AddrExpr.inScope32` admits;
- `tzcnt`, `lzcnt`, `popcnt`, `bsf` and `bsr` at 16, 32 and 64 bits from a register or memory operand in
  scope (`tzcnt` on a processor with BMI1, `lzcnt` with LZCNT, `Instr.features`); from memory also
  at a 32-bit address size (`67`), every operand `AddrExpr.inScope32` admits;
- `bt`, `bts`, `btr` and `btc` at 16, 32 and 64 bits of a register or memory operand in scope, with a register or any
  constant the assembler takes (-128 to 255) as the bit offset; of memory also at a 32-bit address
  size (`67`), every operand `AddrExpr.inScope32` admits;
- `xchg` between two registers at every width (a memory operand is out of scope: Kraken models it
  as one atomic read-modify-write, kraken#368, but the spec's locked access is not connected yet,
  GAP-3);
- `nop` (`90`; sized NOPs are directives since kraken#381), against the interim spec
  `interim/NOP.xml`;
- `mov` at every width, in the shapes `aluShape` admits, with any constant as the immediate, and
  between the accumulator and an absolute address in its `moffs` encoding too (`A0`-`A3`); with a
  memory operand also at a 32-bit address size (`67`), every operand `AddrExpr.inScope32` admits
  (never a `moffs` encoding there: an absolute address is out of scope at that size);
- `movsx` and `movzx` into a register at 16, 32 and 64 bits, from a register or a memory operand
  in scope; from memory also at a 32-bit address size (`67`), every operand `AddrExpr.inScope32`
  admits;
- `movbe` at 16, 32 and 64 bits, from a memory operand in scope into a register and from a register
  into one; also at a 32-bit address size (`67`), every operand `AddrExpr.inScope32` admits;
- `lea` at 16, 32 and 64 bits, every memory operand in scope; also at a 32-bit address size (`67`),
  every operand `AddrExpr.inScope32` admits;
- `movs` and `stos` at every width, with and without `rep`, at a 64-bit address size; without
  `rep` also at a 32-bit one (`67`; with `rep` there they are tested only, GAP-14);
- `shl`, `shr`, `sar`, `rol`, `ror`, `rcl` and `rcr` at every width, of a register (including
  `ah`..`bh` and the REX-only 8-bit registers) or any memory operand, by `cl` or any constant
  (`D3 /digit`, `C1 /digit ib`, `D1 /digit`, and `D2`, `C0`, `D0` at 8 bits); `shl` and `shr` at 8
  and 16 bits sound only (`imprecise`, kraken#302); of memory also at a 32-bit address size (`67`),
  every operand `AddrExpr.inScope32` admits;
- `shld` and `shrd` at 16, 32 and 64 bits, of a register or any memory operand, with bits from a
  register, by `cl` or any constant (`0F A5`/`0F AD /r`, `0F A4`/`0F AC /r ib`); of memory also at a
  32-bit address size (`67`), every operand `AddrExpr.inScope32` admits;
- SSE2 `paddb`, `paddw`, `paddd`, `paddq`, `pand`, `pandn`, `por` and `pxor` into `xmm0` to `xmm15`,
  from one of those registers or a memory operand in scope; from memory also at a 32-bit address size
  (`67`), every operand `AddrExpr.inScope32` admits;
- SSE2 `movdqa` between `xmm0` to `xmm15`, and between one of them and a memory operand in scope;
- SSE `movaps` and `movups`, and SSE2 `movdqu`, likewise;
- SSE `addps` and `subps` into `xmm0` to `xmm15`, from one of those registers or a memory operand
  in scope, with `MXCSR`'s control bits at their default (`Rel.mxcsr`); from memory also at a 32-bit
  address size (`67`), every operand `AddrExpr.inScope32` admits;
- SSSE3 `palignr`, SSE4.1 `pblendw` and SSE2 `pshufd` into `xmm0` to `xmm15`, from one of those
  registers or a memory operand in scope, with any constant that fits a byte;
- SSSE3 `pshufb` into `xmm0` to `xmm15`, from one of those registers or a memory operand in scope;
- SHA `sha256msg1`, `sha256msg2` and `sha256rnds2` into `xmm0` to `xmm15`, from one of those
  registers or a memory operand in scope, on a processor with the SHA extensions (`Instr.features`);
  from memory also at a 32-bit address size (`67`), every operand `AddrExpr.inScope32` admits;
- `paddd`, `movdqa`, `movaps`, `movups`, `movdqu`, `palignr`, `pblendw`, `pshufd` and `pshufb` from or to
  memory also at a 32-bit address size (`67`), every operand `AddrExpr.inScope32` admits;
- SHA `sha256msg1`, `sha256msg2` and `sha256rnds2` likewise, on a processor with the SHA extensions
  (`Instr.features`);
- `vmovdqu` and `vmovups` at every vector length, between two of the 32 vector registers and between
  one of them and a memory operand in scope (VEX where it reaches, EVEX elsewhere, `vmovdqu` as
  `vmovdqu32`), on a processor with AVX-512 enabled (`AvxOperation.features`); to and from memory
  also at a 32-bit address size (`67` before the VEX or EVEX prefix), every operand
  `AddrExpr.inScope32` admits;
- `vmovaps` and `vmovdqa` likewise (EVEX as `vmovaps` and `vmovdqa32`), with their alignment check:
  #GP on a memory operand not aligned to the vector size;
- AVX `vmovd` and `vmovq` between any xmm register (VEX for `xmm0` to `xmm15`, EVEX above) and a 32-
  or 64-bit register or a memory operand in scope, and `vmovq` between two xmm registers, likewise;
  to and from memory also at a 32-bit address size (`67` before the VEX or EVEX prefix), every
  operand `AddrExpr.inScope32` admits;
- AVX `vpaddb`, `vpaddw`, `vpaddd` and `vpaddq` on any of the 32 registers at every vector length
  (VEX for xmm and ymm registers 0 to 15, EVEX elsewhere), the last source a register or a memory
  operand in scope, likewise; from memory also at a 32-bit address size (`67` before the VEX/EVEX
  prefix), every operand `AddrExpr.inScope32` admits;
- AVX2 `vpand`, `vpandn`, `vpor` and `vpxor` (VEX) on xmm and ymm registers 0 to 15, the last source a
  register or a memory operand in scope, likewise; from memory also at a 32-bit address size;
- `vpcmpeq` (VEX, every lane width) likewise (kraken#395), and legacy `pcmpeq` (SSE2, SSE4.1 for
  quadwords) as `pand`;
- SSE2 `movd`/`movq` (kraken#395) between `xmm0`..`xmm15` and a 32- or 64-bit register or a memory
  operand in scope; to and from memory also at a 32-bit address size;
- AVX `vpsrld` by an immediate, on any of the 32 registers at every vector length (VEX for xmm and
  ymm registers 0 to 15, EVEX elsewhere), from a register or a memory operand in scope (EVEX),
  likewise; from memory also at a 32-bit address size (`67` before the EVEX prefix), every operand
  `AddrExpr.inScope32` admits;
- `vzeroupper` (VEX), at every vector width Kraken records, against the interim spec;
- AVX-512 `vmovdqu32` and `vmovdqa32` (EVEX) at every vector length, between two of the 32 vector
  registers and between one of them and a memory operand in scope, likewise; to and from memory also
  at a 32-bit address size (`67` before the EVEX prefix), every operand `AddrExpr.inScope32` admits;
- AVX-512 `vpternlogd` and `vpternlogq` (EVEX) at every vector length on the 32 vector registers,
  the last source a register or a memory operand in scope, with any constant as the immediate,
  likewise; from memory also at a 32-bit address size (`67` before the EVEX prefix), every operand
  `AddrExpr.inScope32` admits;
- AVX-512 `vprord` and `vprorq` (EVEX) at every vector length on the 32 vector registers, the source
  a register or a memory operand in scope, with any constant as the immediate, likewise; from memory
  also at a 32-bit address size (`67` before the EVEX prefix), every operand `AddrExpr.inScope32`
  admits;
- SSE2 `psll` and `psrl` at word, doubleword and quadword lanes into `xmm0` to `xmm15`, by any
  constant that fits a byte, one of those registers or a memory operand in scope (#GP if not
  aligned to 16 bytes); from memory also at a 32-bit address size;
- AVX `vpsll` and `vpsrl` at word, doubleword and quadword lanes on any of the 32 registers at every
  vector length (VEX for xmm and ymm registers 0 to 15, EVEX elsewhere), shifting a register or a
  memory operand in scope by any constant that fits a byte, or by an xmm register or a 128-bit
  memory operand in scope; from memory also at a 32-bit address size (`67` before the VEX/EVEX
  prefix), every operand `AddrExpr.inScope32` admits;
- SSE2 `punpckl` and `punpckh` at every lane width (`bw`, `wd`, `dq`, `qdq`) into `xmm0` to
  `xmm15`, from one of those registers or a memory operand in scope; from memory also at a 32-bit
  address size;
- AVX2 `vperm2i128` (VEX, ymm registers 0 to 15, any constant as the immediate), the second source
  also a memory operand in scope; from memory also at a 32-bit address size;
- AVX `vpshufb`, `vpunpckl`, `vpunpckh` (every lane width) and `vshufps` (any constant as the
  immediate) on any of the 32 registers at every vector length (VEX for xmm and ymm registers 0 to
  15, EVEX elsewhere), and AVX-512 `vpermi2b`, `vpermi2w`, `vpermi2d` and `vpermi2q` (EVEX) at every
  vector length, the last source a register or a memory operand in
  scope, and AVX-512 `vinserti64x4` (EVEX, zmm) with a ymm register or 256-bit memory operand in
  scope as the inserted half, any constant as the immediate; from memory also at a 32-bit address size (`67` before the VEX/EVEX prefix), every operand
  `AddrExpr.inScope32` admits. -/
def _root_.Kraken.X64.Instr.proved : Instr → Bool
  | .regular .W64 w op => opProved w op
  | .avx .W64 w op => avxProved w op
  | .regular .W32 _ (.movs rep) | .regular .W32 _ (.stos rep) => !rep
  | .regular .W32 _ (.jrcxz _) => true
  | .regular .W32 _ (.loop _ _) => true
  | .regular .W32 _ (.inc d) | .regular .W32 _ (.dec d) | .regular .W32 _ (.neg d)
  | .regular .W32 _ (.not d) => memInScope32 d.mem?
  | .regular .W32 _ (.mov dst src) => memInScope32 (memOf? dst src)
  | .regular .W32 _ (.movsx dst src) | .regular .W32 _ (.movzx dst src) => memInScope32 (movxMem? dst src)
  | .regular .W32 w (.movbe dst src) => w != .W8 && memInScope32 (movbeMem? dst src)
  | .regular .W32 _ (.lea _ m) => memInScope32 (some m)
  | .regular .W32 _ (.cmovcc _ _ src) => memInScope32 src.mem?
  | .regular .W32 _ (.setcc _ dst) => memInScope32 dst.mem?
  | .regular .W32 _ (.mul src) | .regular .W32 _ (.imul1 src) => memInScope32 src.mem?
  | .regular .W32 _ (.div src) | .regular .W32 _ (.idiv src) => memInScope32 src.mem?
  | .regular .W32 _ (.adcx _ src) | .regular .W32 _ (.adox _ src) => memInScope32 src.mem?
  | .regular .W32 _ (.andn _ _ src) | .regular .W32 _ (.pdep _ _ src) | .regular .W32 _ (.pext _ _ src) =>
    memInScope32 src.mem?
  | .regular .W32 _ (.push src) => memInScope32 src.mem?
  | .regular .W32 _ (.pop dst) => memInScope32 dst.mem?
  | .regular .W32 _ (.jmp t) | .regular .W32 _ (.call t) => memInScope32 t.mem?
  | .regular .W32 _ (.add dst src) | .regular .W32 _ (.sub dst src) | .regular .W32 _ (.adc dst src)
  | .regular .W32 _ (.sbb dst src) | .regular .W32 _ (.and dst src) | .regular .W32 _ (.or dst src)
  | .regular .W32 _ (.xor dst src) | .regular .W32 _ (.cmp dst src)
  | .regular .W32 _ (.test dst src) => memInScope32 (memOf? dst src)
  | .regular .W32 w (.imul dst src1 src2) => memInScope32 (memOf? src1 src2) && (w != .W8 && imulShape dst src1 src2)
  | .regular .W32 _ (.shl dst _) | .regular .W32 _ (.shr dst _) | .regular .W32 _ (.sar dst _)
  | .regular .W32 _ (.rol dst _) | .regular .W32 _ (.ror dst _)
  | .regular .W32 _ (.rcl dst _) | .regular .W32 _ (.rcr dst _) => memInScope32 dst.mem?
  | .avx .W32 _ (.vmovIn _ _ src) | .avx .W32 _ (.movToAvx _ _ src) => memInScope32 src.mem?
  | .avx .W32 _ (.vmovOut _ dst _) | .avx .W32 _ (.movFromAvx _ dst _) => memInScope32 dst.mem?
  | .regular .W32 _ (.shld dst _ _) | .regular .W32 _ (.shrd dst _ _) => memInScope32 dst.mem?
  | .avx .W32 _ (.padd _ dst src) | .avx .W32 _ (.pcmpeq _ dst src) => memInScope32 (avxMem? dst src)
  | .avx .W32 _ (.pand dst src) | .avx .W32 _ (.pandn dst src) | .avx .W32 _ (.por dst src)
  | .avx .W32 _ (.pxor dst src) => memInScope32 (avxMem? dst src)
  | .avx .W32 _ (.movdqa dst src) | .avx .W32 _ (.movups dst src)
  | .avx .W32 _ (.movaps dst src) | .avx .W32 _ (.movdqu dst src) => memInScope32 (avxMem? dst src)
  | .regular .W32 _ (.mulx _ _ src) => memInScope32 src.mem?
  | .regular .W32 _ (.tzcnt _ src) | .regular .W32 _ (.lzcnt _ src) | .regular .W32 _ (.popcnt _ src)
  | .regular .W32 _ (.bsf _ src) | .regular .W32 _ (.bsr _ src) => memInScope32 src.mem?
  | .regular .W32 _ (.bt dst src) | .regular .W32 _ (.bts dst src) | .regular .W32 _ (.btr dst src)
  | .regular .W32 _ (.btc dst src) => memInScope32 (memOf? dst src)
  | .regular .W32 _ (.rorx _ src _) | .regular .W32 _ (.shlx _ src _) | .regular .W32 _ (.shrx _ src _)
  | .regular .W32 _ (.sarx _ src _) => memInScope32 src.mem?
  | .regular .W32 _ (.bextr _ src _) | .regular .W32 _ (.bzhi _ src _) => memInScope32 src.mem?
  | .regular .W32 _ (.blsi _ src) | .regular .W32 _ (.blsmsk _ src) | .regular .W32 _ (.blsr _ src) =>
    memInScope32 src.mem?
  | .avx .W32 _ (.vmovaps dst src) | .avx .W32 _ (.vmovdqa dst src) => memInScope32 (avxMem? dst src)
  | .avx .W32 _ (.vmovdqu dst src) | .avx .W32 _ (.vmovups dst src)
  | .avx .W32 _ (.vmovdqu32 dst src) | .avx .W32 _ (.vmovdqa32 dst src) => memInScope32 (avxMem? dst src)
  | .avx .W32 _ (.addps dst src) | .avx .W32 _ (.subps dst src)
  | .avx .W32 _ (.sha256msg1 dst src) | .avx .W32 _ (.sha256msg2 dst src)
  | .avx .W32 _ (.sha256rnds2 dst src) => memInScope32 (avxMem? dst src)
  | .avx .W32 _ (.pshufb dst src) | .avx .W32 _ (.palignr dst src _) | .avx .W32 _ (.pblendw dst src _)
  | .avx .W32 _ (.pshufd dst src _) => memInScope32 (avxMem? dst src)
  | .avx .W32 _ (.vpadd _ dst a b) => memInScope32 (avxMem3? dst a b)
  | .avx .W32 _ (.vpternlog n dst a b _) =>
    match n with | .W32 | .W64 => memInScope32 (avxMem3? dst a b) | _ => false
  | .avx .W32 _ (.vpand dst a b) | .avx .W32 _ (.vpandn dst a b) | .avx .W32 _ (.vpor dst a b)
  | .avx .W32 _ (.vpxor dst a b) | .avx .W32 _ (.vpcmpeq _ dst a b) => memInScope32 (avxMem3? dst a b)
  | .avx .W32 _ (.vpermi2 _ dst a b) => memInScope32 (avxMem3? dst a b)
  | .avx .W32 w (.vperm n dst a b) => permWidth n w && memInScope32 (avxMem3? dst a b)
  | .avx .W32 _ (.vpshufb dst a b)
  | .avx .W32 _ (.vshufps dst a b _) => memInScope32 (avxMem3? dst a b)
  | .avx .W32 _ (.vinserti64x4 dst a b _) => memInScope32 (avxMemIns? dst a b)
  | .avx .W32 .W256 (.vperm2i128 dst a b _) => memInScope32 (avxMem3? dst a b)
  | .avx .W32 _ (.pclmulqdq dst src _) => memInScope32 (avxMem? dst src)
  | .avx .W32 _ (.vpclmulqdq dst a b _) => memInScope32 (avxMem3? dst a b)
  | .avx .W32 _ (.punpckl _ dst src) | .avx .W32 _ (.punpckh _ dst src) => memInScope32 (avxMem? dst src)
  | .avx .W32 _ (.vpunpckl _ dst a b) | .avx .W32 _ (.vpunpckh _ dst a b) => memInScope32 (avxMem3? dst a b)
  | .avx .W32 _ (.vpror n dst src _) =>
    match n with | .W32 | .W64 => memInScope32 (avxMem? dst src) | _ => false
  | .avx .W32 _ (.psll n dst c) | .avx .W32 _ (.psrl n dst c) => shiftLane n && memInScope32 (psShiftMem? dst c)
  | .avx .W32 _ (.vpsrl n dst src c) | .avx .W32 _ (.vpsll n dst src c) =>
    shiftLane n && memInScope32 (vshiftMem? dst src c)
  | _ => false

/-! ## Witnesses for the labels

A `.proved` or `.partial` label in `opCoverage` or `avxCoverage` is a claim the build checks: the constructor has
an instruction that the encoder accepts, that an assembler accepts, and that `Instr.proved` covers,
so `proved_matches` gives it `MatchesSDM` and `Placeable`. Without this, a constructor with no
encoder rows could be labelled `.proved` and the headline would hold for it vacuously. -/

/-- The value of every constant in a witness: 0. -/
def witnessVal : Val := fun _ => 0

/-- One instruction of each constructor with a proof, at 64-bit address size: in scope, encodable
with every constant 0 (`witnessVal`), and in `Instr.proved` (`witnesses_ok`). -/
def provedWitnesses : List Instr :=
  let a : Reg .W64 := .rax
  let b : Reg .W64 := .rbx
  let c : Reg .W64 := .rcx
  let r : Operand .W64 := .reg .rbx
  let m : AddrExpr := { base := some (.reg .rbx), idx := none }
  let k : ConstExpr := .int64 1
  let x0 : AvxRegOrMem .W128 := .avx (.xmm .mm0)
  let x1 : AvxRegOrMem .W128 := .avx (.xmm .mm1)
  let x2 : AvxRegOrMem .W128 := .avx (.xmm .mm2)
  let q (op : Operation .W64) : Instr := .regular .W64 .W64 op
  let v (op : AvxOperation .W128) : Instr := .avx .W64 .W128 op
  [q (.mov (.reg a) r), q (.movsx (.reg a) (RegOrMem.reg (Reg.low .rbx .W8))),
   q (.movzx (.reg a) (RegOrMem.reg (Reg.low .rbx .W8))), q (.push r), q (.pop (.reg a)),
   .regular .W64 .W8 (.setcc .z (.reg (.low .rax .W8))), q (.cmovcc .z a (.reg b)),
   q (.movs false), q (.stos false), q (.lea a m), q (.movbe (.reg a) (.mem m)),
   q (.add (.reg a) r), q (.adc (.reg a) r), q (.adcx a (.reg b)), q (.adox a (.reg b)),
   q (.inc (.reg a)), q (.dec (.reg a)), q (.neg (.reg a)), q (.sub (.reg a) r), q (.sbb (.reg a) r),
   q (.cmp (.reg a) r), q (.mul (.reg b)), q (.mulx a b (.reg c)), q (.imul1 (.reg b)),
   q (.imul none (.reg a) r), q (.div (.reg b)), q (.idiv (.reg b)), q (.test (.reg a) r),
   q (.and (.reg a) r), q (.not (.reg a)), q (.or (.reg a) r), q (.xor (.reg a) r),
   q (.shl (.reg a) .cl), q (.shr (.reg a) .cl), q (.sar (.reg a) .cl), q (.shld (.reg a) b .cl),
   q (.shrd (.reg a) b .cl), q (.rol (.reg a) .cl), q (.ror (.reg a) .cl), q (.rcl (.reg a) .cl),
   q (.rcr (.reg a) .cl), q (.bswap a), q (.tzcnt a (.reg b)), q (.lzcnt a (.reg b)),
   q (.bsf a (.reg b)), q (.bsr a (.reg b)), q (.popcnt a (.reg b)), q (.bt (.reg a) r),
   q (.bts (.reg a) r), q (.btr (.reg a) r), q (.btc (.reg a) r), q (.xchg (.reg a) b),
   q (.rorx a (.reg b) k), q (.shlx a (.reg b) c), q (.shrx a (.reg b) c), q (.sarx a (.reg b) c),
   q (.andn a b (.reg c)), q (.pdep a b (.reg c)), q (.pext a b (.reg c)),
   q (.bextr a (.reg b) c), q (.bzhi a (.reg b) c),
   q (.blsi a (.reg b)), q (.blsmsk a (.reg b)), q (.blsr a (.reg b)),
   q .cld, q .std, q .cbw, q .cwd, q (.jcc .z "l"), q (.jrcxz "l"), q (.loop none "l"), q (.jmp (.rel k)),
   q (.call (.rel k)), q .ret, q .nop,
   v (.movups x0 x1), v (.vmovups x0 x1), v (.movaps x0 x1), v (.vmovaps x0 x1), v (.vmovdqa x0 x1),
   v (.subps x0 x1), v (.addps x0 x1), v (.movdqu x0 x1), v (.movdqa x0 x1), v (.padd .W32 x0 x1),
   v (.pshufb x0 x1), v (.pand x0 x1), v (.pandn x0 x1), v (.por x0 x1), v (.pxor x0 x1),
   v (.psll .W32 x0 (.imm8 k)), v (.psrl .W32 x0 (.imm8 k)), v (.punpckl .W32 x0 x1),
   v (.punpckh .W32 x0 x1), v (.pshufd x0 x1 k), v (.palignr x0 x1 k), v (.pblendw x0 x1 k),
   v (.vmovdqu x0 x1), v (.vmovIn .W32 (.xmm .mm0) (.reg (.low .rax .W32))),
   v (.vmovOut .W32 (.reg (.low .rax .W32)) (.xmm .mm0)), v (.vmovq (.xmm .mm0) (.xmm .mm1)),
   v .vzeroupper, v (.sha256rnds2 x0 x1), v (.sha256msg1 x0 x1), v (.sha256msg2 x0 x1),
   v (.vmovdqu32 x0 x1), v (.vmovdqa32 x0 x1), v (.vpadd .W32 x0 x1 x2), v (.vpror .W32 x0 x1 k),
   v (.vpternlog .W32 x0 x1 x2 k), v (.vpshufb x0 x1 x2), v (.vshufps x0 x1 x2 k),
   v (.vpermi2 .W32 x0 x1 x2), v (.vperm .W8 x0 x1 x2),
   .avx .W64 .W512 (.vinserti64x4 (.avx (.zmm .mm0)) (.avx (.zmm .mm1)) (.avx (.ymm .mm2)) k),
   v (.vpsll .W32 x0 x1 (.imm8 k)), v (.vpsrl .W32 x0 x1 (.imm8 k)),
   v (.vpand x0 x1 x2), v (.vpandn x0 x1 x2), v (.vpor x0 x1 x2), v (.vpxor x0 x1 x2),
   v (.vpunpckl .W32 x0 x1 x2), v (.vpunpckh .W32 x0 x1 x2),
   .avx .W64 .W256 (.vperm2i128 (.avx (.ymm .mm0)) (.avx (.ymm .mm1)) (.avx (.ymm .mm2)) k),
   v (.pclmulqdq x0 x1 k), v (.vpclmulqdq x0 x1 x2 k),
   v (.movToAvx .W32 (.xmm .mm0) (.reg (.low .rax .W32))),
   v (.movFromAvx .W32 (.reg (.low .rax .W32)) (.xmm .mm0)), v (.pcmpeq .W8 x0 x1),
   v (.vpcmpeq .W8 x0 x1 x2)]

/-- A witness is in scope, encodable and proved. -/
def witnessOk (i : Instr) : Bool := i.inScope && i.isEncodable witnessVal && i.proved

/-- The labels that claim a proof. -/
def Coverage.claimsProof : Coverage → Bool
  | .proved | .partial => true
  | _ => false

/-- Some witness is an `Operation` with constructor number `k`. -/
def witnessedOp (k : Nat) : Bool :=
  provedWitnesses.any fun | .regular _ _ op => op.ctorIdx == k | .avx .. => false

/-- Some witness is an `AvxOperation` with constructor number `k`. -/
def witnessedAvx (k : Nat) : Bool :=
  provedWitnesses.any fun | .avx _ _ op => op.ctorIdx == k | .regular .. => false

/-- The constructors whose label claims a proof but which have no witness. -/
def missingWitnesses : List Name :=
  ((List.range opCoverage.length).filterMap fun k => match opCoverage[k]? with
    | some (n, c) => if c.claimsProof && !witnessedOp k then some n else none
    | none => none) ++
  ((List.range avxCoverage.length).filterMap fun k => match avxCoverage[k]? with
    | some (n, c) => if c.claimsProof && !witnessedAvx k then some n else none
    | none => none)

/-- The constructors of the witnesses that are not in scope, encodable and proved: if
`witnesses_ok` fails, `#eval badWitnesses` names them. -/
def badWitnesses : List Name :=
  (provedWitnesses.filter (!witnessOk ·)).filterMap fun
    | .regular _ _ op => (opCoverage[op.ctorIdx]?).map (·.1)
    | .avx _ _ op => (avxCoverage[op.ctorIdx]?).map (·.1)

check_witnesses provedWitnesses for opCoverage avxCoverage

/-- Every label that claims a proof has a witness, and every witness is in scope, encodable and in
`Instr.proved`, checked by the kernel. If this fails, `#eval badWitnesses` names the constructors
of the bad witnesses (`check_witnesses` above names the missing ones). -/
theorem witnesses_ok : (provedWitnesses.all witnessOk && missingWitnesses.isEmpty) = true := by
  decide +kernel

end KrakenSDM.Spec
