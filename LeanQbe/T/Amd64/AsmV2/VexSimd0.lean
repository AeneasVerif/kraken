module

public import LeanQbe.T.Asm.CodeBlob
public import LeanQbe.T.Amd64.AsmV2.XedSpec
public import LeanQbe.T.Amd64.AsmV2.XedSubsetTextVec
import LeanQbe.T.Amd64.AsmV2.Sound
import LeanQbe.T.Amd64.AsmV2.RuleTableData
import LeanQbe.T.Amd64.AsmV2.RuleTableDataVec
import Kraken.X64.PrintATT

/-!
# Arch-Isolated x86-64 SSE4.2 / SHA & VEX AVX / AVX2 `SIMD-0` Surface (`VexSimd0`, `<= std3`)

Exports an arch-free (`0` `Kraken.X64` public imports) verification and differential-test surface
over all 22 supported SSE/SSE2/SSSE3/SSE4.1/SHA (`W128`) and VEX AVX/AVX2 (`W128` + `W256`)
operations (`71` verified Intel XED vector forms) so dual-arch leaf tests
(`LeanQbeTest.T.Simd0AsmV2Test`) can combine x86-64 and AArch64 in a single module without
root-namespace collisions.
-/

set_option autoImplicit false

namespace LeanQbe.T.Amd64.AsmV2.VexSimd0

open Kraken.X64
open LeanQbe.T.Asm
open LeanQbe.T.Amd64.AsmV2

/-- Arch-free summary of one x86-64 SSE4.2/SHA/VEX `AsmV2` encoding sample. -/
public structure X64Simd0Sample where
  expectedIclass : String
  asmText : String
  encodedBytes : Option (List UInt8)
  deriving Repr, BEq

private def noRip : Nat → ConstExpr → Except String (BitVec 32) :=
  fun _ _ => .error "no rip oracle in standalone sample"

private def c64 (n : Int) : ConstExpr := .int64 (Int64.ofInt n)

private def xm (r : RegMm) : AvxRegOrMem .W128 := .avx (.xmm r)
private def ym (r : RegMm) : AvxRegOrMem .W256 := .avx (.ymm r)

private def gpr32 (r : Reg64) : RegOrMem .W32 := .reg (.low r .W32)
private def gpr64 (r : Reg64) : RegOrMem .W64 := .reg (.low r .W64)

private def mBase (r : Reg64) (disp : Int := 0) : AddrExpr :=
  { base := some (.reg r), idx := none, disp := c64 disp }

private def mSib (b i : Reg64) (sc : Width) (disp : Int := 0) : AddrExpr :=
  { base := some (.reg b), idx := some ⟨i, sc⟩, disp := c64 disp }

private def mRip (lbl : String) : AddrExpr :=
  { base := some .rip, idx := none, disp := .sub (.label lbl) .after_current_instruction }

private def avx128 (op : AvxOperation .W128) : Instr := .avx .W64 .W128 op
private def avx256 (op : AvxOperation .W256) : Instr := .avx .W64 .W256 op

/-- Exhaustive non-RIP x86-64 SSE4.2/SHA & VEX AVX/AVX2 instruction samples covering all 22
supported `AvxOperation` constructors, `W128` + `W256`, 2-byte (`0xC5`) & 3-byte (`0xC4`) VEX,
`xmm0..15`, `ymm0..15`, `r8..15`, `(%rsp)`, `(%rbp)`, `(%r12)`, `(%r13)`, disp8/disp32, and SIB. -/
private def rawX64Simd0Samples : List (String × Instr) :=
  [ -- 1. Legacy SSE / SSE2 / SSSE3 / SSE4.1 / SHA (`W128`)
    ("MOVUPS", avx128 (.movups (xm .mm0) (xm .mm1)))
  , ("MOVUPS", avx128 (.movups (xm .mm8) (.mem (mBase .rdi 0))))
  , ("MOVUPS", avx128 (.movups (.mem (mBase .rbp 0)) (xm .mm15)))
  , ("MOVAPS", avx128 (.movaps (xm .mm1) (xm .mm2)))
  , ("MOVAPS", avx128 (.movaps (xm .mm9) (.mem (mBase .rsi 16))))
  , ("MOVAPS", avx128 (.movaps (.mem (mBase .rsi 16)) (xm .mm9)))
  , ("MOVDQU", avx128 (.movdqu (xm .mm2) (xm .mm3)))
  , ("MOVDQU", avx128 (.movdqu (xm .mm10) (.mem (mBase .rdx (-16)))))
  , ("MOVDQU", avx128 (.movdqu (.mem (mBase .r12 0)) (xm .mm10)))
  , ("MOVDQA", avx128 (.movdqa (xm .mm3) (xm .mm4)))
  , ("MOVDQA", avx128 (.movdqa (xm .mm11) (.mem (mBase .rcx 256))))
  , ("MOVDQA", avx128 (.movdqa (.mem (mBase .r13 0)) (xm .mm11)))
  , ("ADDPS", avx128 (.addps (xm .mm4) (xm .mm5)))
  , ("ADDPS", avx128 (.addps (xm .mm4) (.mem (mBase .r8 0))))
  , ("SUBPS", avx128 (.subps (xm .mm5) (xm .mm6)))
  , ("SUBPS", avx128 (.subps (xm .mm12) (.mem (mBase .r9 32))))
  , ("PADDD", avx128 (.padd .W32 (xm .mm6) (xm .mm7)))
  , ("PADDD", avx128 (.padd .W32 (xm .mm13) (.mem (mSib .rax .rcx .W32 0))))
  , ("PSHUFB", avx128 (.pshufb (xm .mm7) (xm .mm8)))
  , ("PSHUFB", avx128 (.pshufb (xm .mm14) (.mem (mBase .rbx 0))))
  , ("PSHUFD", avx128 (.pshufd (xm .mm0) (xm .mm1) (c64 0x1B)))
  , ("PSHUFD", avx128 (.pshufd (xm .mm15) (.mem (mBase .rsp 64)) (c64 0xE4)))
  , ("PALIGNR", avx128 (.palignr (xm .mm1) (xm .mm2) (c64 4)))
  , ("PALIGNR", avx128 (.palignr (xm .mm8) (.mem (mBase .rdi 0)) (c64 12)))
  , ("PBLENDW", avx128 (.pblendw (xm .mm2) (xm .mm3) (c64 0xAA)))
  , ("PBLENDW", avx128 (.pblendw (xm .mm9) (.mem (mSib .rsp .rdx .W64 16)) (c64 0x55)))
  , ("SHA256RNDS2", avx128 (.sha256rnds2 (xm .mm1) (xm .mm2)))
  , ("SHA256RNDS2", avx128 (.sha256rnds2 (xm .mm8) (.mem (mBase .rdi 0))))
  , ("SHA256MSG1", avx128 (.sha256msg1 (xm .mm2) (xm .mm3)))
  , ("SHA256MSG1", avx128 (.sha256msg1 (xm .mm9) (.mem (mBase .rsi 0))))
  , ("SHA256MSG2", avx128 (.sha256msg2 (xm .mm3) (xm .mm4)))
  , ("SHA256MSG2", avx128 (.sha256msg2 (xm .mm10) (.mem (mBase .rdx 0))))
    -- 2. VEX AVX / AVX2 (`W128` + `W256`, 2-byte `0xC5` + 3-byte `0xC4`)
  , ("VMOVUPS", avx128 (.vmovups (xm .mm0) (xm .mm1)))
  , ("VMOVUPS", avx128 (.vmovups (xm .mm8) (xm .mm9)))
  , ("VMOVUPS", avx128 (.vmovups (xm .mm0) (.mem (mBase .rdi 0))))
  , ("VMOVUPS", avx128 (.vmovups (.mem (mBase .rdi 0)) (xm .mm0)))
  , ("VMOVUPS", avx256 (.vmovups (ym .mm0) (ym .mm1)))
  , ("VMOVUPS", avx256 (.vmovups (ym .mm9) (ym .mm10)))
  , ("VMOVUPS", avx256 (.vmovups (ym .mm11) (.mem (mBase .rsi 0))))
  , ("VMOVUPS", avx256 (.vmovups (.mem (mBase .r12 0)) (ym .mm11)))
  , ("VMOVDQU", avx128 (.vmovdqu (xm .mm1) (xm .mm2)))
  , ("VMOVDQU", avx128 (.vmovdqu (xm .mm3) (.mem (mBase .rdx 0))))
  , ("VMOVDQU", avx128 (.vmovdqu (.mem (mBase .rdx 0)) (xm .mm3)))
  , ("VMOVDQU", avx256 (.vmovdqu (ym .mm3) (ym .mm4)))
  , ("VMOVDQU", avx256 (.vmovdqu (ym .mm12) (.mem (mBase .rcx 0))))
  , ("VMOVDQU", avx256 (.vmovdqu (.mem (mBase .r13 0)) (ym .mm12)))
  , ("VMOVD", avx128 (.vmovIn .W32 (.xmm .mm0) (gpr32 .rax)))
  , ("VMOVD", avx128 (.vmovIn .W32 (.xmm .mm8) (.mem (mBase .rdi 4))))
  , ("VMOVD", avx128 (.vmovOut .W32 (gpr32 .r10) (.xmm .mm0)))
  , ("VMOVD", avx128 (.vmovOut .W32 (.mem (mBase .rdi 8)) (.xmm .mm9)))
  , ("VMOVQ", avx128 (.vmovIn .W64 (.xmm .mm0) (gpr64 .rax)))
  , ("VMOVQ", avx128 (.vmovIn .W64 (.xmm .mm1) (.mem (mBase .rdi 0))))
  , ("VMOVQ", avx128 (.vmovOut .W64 (gpr64 .r11) (.xmm .mm0)))
  , ("VMOVQ", avx128 (.vmovOut .W64 (.mem (mBase .rdi 0)) (.xmm .mm1)))
  , ("VMOVQ", avx128 (.vmovq (.xmm .mm1) (.xmm .mm2)))
  , ("VMOVQ", avx128 (.vmovq (.xmm .mm9) (.xmm .mm10)))
  , ("VZEROUPPER", avx128 .vzeroupper)
  , ("VPADDD", avx128 (.vpadd .W32 (xm .mm0) (xm .mm1) (xm .mm2)))
  , ("VPADDD", avx128 (.vpadd .W32 (xm .mm8) (xm .mm9) (.mem (mBase .rdi 0))))
  , ("VPADDD", avx256 (.vpadd .W32 (ym .mm1) (ym .mm2) (ym .mm3)))
  , ("VPADDD", avx256 (.vpadd .W32 (ym .mm10) (ym .mm11) (.mem (mBase .r14 32))))
  , ("VPSRLD", avx128 (.vpsrl .W32 (xm .mm1) (xm .mm2) (.imm8 (c64 7))))
  , ("VPSRLD", avx128 (.vpsrl .W32 (xm .mm9) (xm .mm10) (.imm8 (c64 19))))
  , ("VPSRLD", avx256 (.vpsrl .W32 (ym .mm3) (ym .mm4) (.imm8 (c64 5))))
  , ("VPSRLD", avx256 (.vpsrl .W32 (ym .mm12) (ym .mm13) (.imm8 (c64 23))))
  ]

/-- Executable Intel XED round-trip decoder over the 71 verified vector rules. -/
public def decodeX64VecBytes? (ic : String) (bs : List UInt8) : Option (String × Nat) :=
  let ba := ByteArray.mk bs.toArray
  let rules := (ruleChunkVecSse ++ ruleChunkVecAvx ++ ruleChunk17).filter
    (fun e => e.desc.key.iclass == ic)
  (rules.findSome? fun e => decodeWithForm (entryBlkIdx e) e.formIdx ba).map
    (fun d => (d.iclass, d.len))

private def mkSample (ic : String) (ins : Instr) : X64Simd0Sample :=
  let bs? := match encodeNonBranchPacket noRip ins with
    | .ok pkt => some (encodePacket pkt)
    | .error _ => none
  { expectedIclass := ic
    asmText := ATT.instr ins
    encodedBytes := bs? }

/-- Public arch-free list of all 65 standalone x86-64 `SIMD-0` instruction samples. -/
public def x64Simd0Samples : List X64Simd0Sample :=
  rawX64Simd0Samples.map fun (ic, ins) => mkSample ic ins

/-- Total count of verified vector XED rules (`32` SSE + `35` AVX + `4` base `MOVUPS` = `71`). -/
public def x64VecRuleCount : Nat :=
  ruleChunkVecSse.length + ruleChunkVecAvx.length + 4

private def x64Simd0Prog : Program :=
  [ .label "x64_simd0_entry" ] ++
  rawX64Simd0Samples.map (fun (_, ins) => .instr ins) ++
  [ .instr (avx128 (.movdqa (xm .mm3) (.mem (mRip "x64_simd0_vec_const"))))
  , .instr (avx256 (.vmovdqu (ym .mm5) (.mem (mRip "x64_simd0_vec_const"))))
  , .instr (avx256 (.vpadd .W32 (ym .mm1) (ym .mm2) (.mem (mRip "x64_simd0_vec_const"))))
  , .instr (avx128 .vzeroupper)
  , .instr (.regular .W64 .W64 .ret)
  , .label "x64_simd0_vec_const"
  , .word 8 (c64 0x0807060504030201)
  , .word 8 (c64 0x100F0E0D0C0B0A09)
  , .word 8 (c64 0x1817161514131211)
  , .word 8 (c64 0x201F1E1D1C1B1A19) ]

/-- Assemble the complete x86-64 `SIMD-0` suite (including RIP-relative vector constant loads and
`.quad` data pool) into `(CodeBlob, printedAT&T)`. -/
public def assembleX64Simd0Suite : Except String (CodeBlob × String) := do
  let blob ← x64AsmArch.assemble RelaxChoices.allRel32 x64Simd0Prog
  let asmTxt := toATT x64Simd0Prog
  .ok (blob, asmTxt)

/-- Negative fail-closed rejection checks for EVEX (`mm16..mm31`, `.W512`, EVEX-only ops),
mem-to-mem vector moves, invalid `vmovIn` widths, and out-of-range 8-bit immediates. -/
public def x64Simd0NegativesOk : Bool :=
  let m0 := AddrExpr.mk (some (.reg .rdi)) none (c64 0)
  let bads : List Instr :=
    [ avx128 (.movups (.mem m0) (.mem m0))
    , avx128 (.movdqa (.mem m0) (.mem m0))
    , avx256 (.vmovups (.mem m0) (.mem m0))
    , avx256 (.vmovdqu (.mem m0) (.mem m0))
    , avx128 (.movdqa (xm .mm16) (xm .mm0))
    , avx128 (.pshufb (xm .mm0) (xm .mm31))
    , avx256 (.vpadd .W32 (ym .mm16) (ym .mm1) (ym .mm2))
    , avx256 (.vpsrl .W32 (ym .mm0) (ym .mm17) (.imm8 (c64 4)))
    , avx128 (.padd .W32 (.mem m0) (xm .mm1))
    , avx256 (.vpadd .W32 (.mem m0) (ym .mm1) (ym .mm2))
    , avx256 (.vpsrl .W32 (ym .mm0) (.mem m0) (.imm8 (c64 4)))
    , avx128 (.pshufd (xm .mm0) (xm .mm1) (c64 256))
    , avx128 (.palignr (xm .mm0) (xm .mm1) (c64 (-1)))
    , avx256 (.vpsrl .W32 (ym .mm0) (ym .mm1) (.imm8 (c64 300)))
    , avx128 (.vmovIn .W16 (.xmm .mm0) (.reg (.low .rax .W16)))
    , avx128 (.vmovOut .W8 (.reg (.low .rax .W8)) (.xmm .mm0))
    , .avx .W64 .W512 (.vmovdqu32 (.avx (.zmm .mm16)) (.avx (.zmm .mm1)))
    , .avx .W64 .W256 (.vpror .W32 (ym .mm0) (ym .mm1) (c64 7))
    , .avx .W64 .W256 (.vpternlog .W32 (ym .mm0) (ym .mm1) (ym .mm2) (c64 0x96)) ]
  bads.all fun ins => !(encodeNonBranchPacket noRip ins).isOk

private theorem xedDecodes_of_xedKrakenDecodeRel {bs : List UInt8} {sz : Nat}
    {inst : Instr} {pc : Int64} {labels : Kraken.Label → Int64}
    (h : XedKrakenDecodeRel bs sz inst pc labels) :
    ∃ x : XedDecodedInst, XedDecodes (ByteArray.mk bs.toArray) x ∧ x.len = sz := by
  rcases h with ⟨x, hxd, hm⟩
  exact ⟨x, hxd, hm.1⟩

/-- Closed `<= std3` theorem: all 71 vector XED rules are active, all 65 standalone `SIMD-0`
samples encode cleanly, and all 19 negative EVEX/mem-to-mem/range tests fail closed. -/
public theorem x64_simd0_rules_and_negatives_sound :
    x64VecRuleCount = 71 ∧
    x64Simd0Samples.length = 65 ∧
    (x64Simd0Samples.all fun s => s.encodedBytes.isSome) = true ∧
    x64Simd0NegativesOk = true := by
  unfold x64VecRuleCount x64Simd0Samples x64Simd0NegativesOk
  exact ⟨rfl, rfl, by decide, by decide⟩

private theorem refines_instr_slices_of_prog (prog : Program) (blob : CodeBlob)
    (href : CodeBlobRefinesProg x64AsmArch.DecodeRel x64AsmArch.maxInsnSize
      x64AsmArch.evalWord x64LabelsOf prog (mkX64V2Layout RelaxChoices.allRel32 prog 0) blob) :
    ∃ slices : List (Nat × Nat),
      slices.length =
        ((List.range prog.length).filter fun i =>
          match prog[i]? with | some (.instr _) => true | _ => false).length ∧
      ∀ p ∈ slices,
        1 ≤ p.2 ∧ p.2 ≤ 15 ∧ p.1 + p.2 ≤ blob.bytes.size ∧
        ∀ tail : List UInt8,
          ∃ x : XedDecodedInst,
            XedDecodes (ByteArray.mk ((blob.bytes.extract p.1 (p.1 + p.2)).data.toList ++
              tail).toArray) x ∧
            x.len = p.2 := by
  let layout := mkX64V2Layout RelaxChoices.allRel32 prog 0
  let exe := layout.apply prog
  let instrIdxs : List Nat := (List.range prog.length).filter fun i =>
    match prog[i]? with | some (.instr _) => true | _ => false
  let slices : List (Nat × Nat) :=
    instrIdxs.map fun i => (exe.sizeBefore i, layout.size (prog[i]?.getD (.label "")) i)
  refine ⟨slices, by simp [slices]; rfl, ?_⟩
  intro p hp
  rcases List.mem_map.mp hp with ⟨i, hiMem, rfl⟩
  have ⟨hiRange, hiInstr⟩ := List.mem_filter.mp hiMem
  have hiLt : i < prog.length := List.mem_range.mp hiRange
  have hget : prog[i]? = some (prog[i]'hiLt) := List.getElem?_eq_getElem hiLt
  rw [hget] at hiInstr ⊢
  dsimp only [Option.getD]
  cases hdi : prog[i]'hiLt with
  | label _ | byteArray _ | word _ _ | align _ _ | nop _ | nops _ =>
    rw [hdi] at hiInstr; cases hiInstr
  | instr inst =>
    have hcur := href.2.2 i hiLt
    simp only [hdi] at hcur
    have hbound : exe.sizeBefore i + layout.size (.instr inst) i ≤ blob.bytes.size := by
      rw [href.1]
      have hsucc := Kraken.Executable.sizeBefore_succ exe
        (c := ⟨prog[i]'hiLt, layout.size (prog[i]'hiLt) i⟩)
        (by rw [Kraken.LayoutSpec.apply_getElem?, List.getElem?_eq_getElem hiLt]; rfl)
      dsimp only at hsucc
      rw [hdi] at hsucc
      rw [← hsucc]
      exact exe.sizeBefore_mono hiLt
    refine ⟨hcur.1, hcur.2.1, hbound, fun tail => ?_⟩
    simpa [hdi] using xedDecodes_of_xedKrakenDecodeRel (hcur.2.2 tail)

/-- Closed `<= std3` universal soundness theorem instantiated from `x64AsmArch_assemble_refines`
(`assembleX64With_refines`): whenever `assembleX64Simd0Suite` produces `(blob, asmTxt)`, `blob` is
a digest-verified x86-64 `CodeBlob` and there exist instruction byte slices covering all 70
instructions in `x64Simd0Prog` (65 vector samples + 3 RIP-relative vector loads + `vzeroupper` +
`ret`) such that every slice decodes under verbatim Intel XED (`XedDecodes`). -/
public theorem x64_simd0_suite_refines_sound (blob : CodeBlob) (asmTxt : String)
    (h : assembleX64Simd0Suite = .ok (blob, asmTxt)) :
    blob.arch = .x86_64 ∧
    blob.verifyDigest = true ∧
    ∃ slices : List (Nat × Nat),
      slices.length = 70 ∧
      ∀ p ∈ slices,
        1 ≤ p.2 ∧ p.2 ≤ 15 ∧ p.1 + p.2 ≤ blob.bytes.size ∧
        ∀ tail : List UInt8,
          ∃ x : XedDecodedInst,
            XedDecodes (ByteArray.mk ((blob.bytes.extract p.1 (p.1 + p.2)).data.toList ++
              tail).toArray) x ∧
            x.len = p.2 := by
  unfold assembleX64Simd0Suite at h
  dsimp only [bind, Except.bind] at h
  cases hasm : x64AsmArch.assemble RelaxChoices.allRel32 x64Simd0Prog with
  | error _ => rw [hasm] at h; cases h
  | ok b =>
    rw [hasm] at h
    simp only [Except.ok.injEq, Prod.mk.injEq] at h
    rcases h with ⟨hbEq, _⟩
    subst b
    have ⟨har, hdig, _, href⟩ := x64AsmArch_assemble_refines hasm 0
    obtain ⟨slices, hlen, hall⟩ := refines_instr_slices_of_prog x64Simd0Prog blob href
    have h70 : ((List.range x64Simd0Prog.length).filter fun i =>
        match x64Simd0Prog[i]? with | some (.instr _) => true | _ => false).length = 70 := by
      decide
    exact ⟨har, hdig, slices, hlen.trans h70, hall⟩

end LeanQbe.T.Amd64.AsmV2.VexSimd0
