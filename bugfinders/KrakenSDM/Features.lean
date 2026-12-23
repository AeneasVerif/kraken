module

public import Kraken.X64.Syntax

open Kraken.X64

/-!
# Processor features an instruction assumes

Whether an instruction can run at all depends on the processor and on how the operating system set
it up: SHA instructions need a processor with the SHA extensions, and VEX and EVEX instructions need
the AVX-512 register state enabled in `CR4` and `XCR0`. Kraken's semantics do not say which
processor they assume (GAP-4). `Instr.features` says it for each instruction, on our side, and
`Inv σ F` (`Statement.lean`) assumes of the processor exactly the features in `F`, so that the
theorem about an instruction assumes only what that instruction needs.
-/

@[expose] public section

namespace KrakenSDM

/-- A set of processor features, each set up for user code by the operating system. -/
structure Features where
  /-- AVX-512: `CR4.OSXSAVE` and the x87, SSE, AVX, opmask, `ZMM_Hi256` and `Hi16_ZMM` components
  of `XCR0` enabled. -/
  avx512 : Bool := false
  /-- The SHA extensions (`CPUID.(EAX=07H,ECX=0):EBX.SHA`). -/
  sha : Bool := false
  /-- The ADX extensions, `adcx` and `adox` (`CPUID.(EAX=07H,ECX=0):EBX.ADX`). -/
  adx : Bool := false
  /-- The BMI2 extensions, `mulx`, `bzhi`, `pdep`, `pext`, ... (`CPUID.(EAX=07H,ECX=0):EBX.BMI2`). -/
  bmi2 : Bool := false
  /-- The BMI1 extensions, `tzcnt`, `andn`, `bextr`, `blsi`, `blsmsk`, `blsr`
  (`CPUID.(EAX=07H,ECX=0):EBX.BMI1`). -/
  bmi1 : Bool := false
  /-- `lzcnt` (`CPUID.(EAX=80000001H):ECX.LZCNT`). -/
  lzcnt : Bool := false

/-- `F ≤ G`: every feature of `F` is in `G`. -/
instance : LE Features := ⟨fun F G => (F.avx512 → G.avx512) ∧ (F.sha → G.sha) ∧ (F.adx → G.adx) ∧ (F.bmi2 → G.bmi2) ∧
  (F.bmi1 → G.bmi1) ∧ (F.lzcnt → G.lzcnt)⟩

/-- Every feature. -/
def Features.all : Features := { avx512 := true, sha := true, adx := true, bmi2 := true, bmi1 := true, lzcnt := true }

/-- The features a vector instruction needs. Legacy SSE needs none (`Inv` already assumes SSE).
Every VEX or EVEX instruction needs AVX-512, VEX ones included: Kraken clears a register's bits up
to 511 on a VEX write, which the spec does only with `XCR0.ZMM_Hi256` and `XCR0.Hi16_ZMM` set. -/
def _root_.Kraken.X64.AvxOperation.features {w} : AvxOperation w → Features
  | .movups .. | .movaps .. | .subps .. | .addps .. | .movdqu .. | .movdqa .. | .padd .. | .pshufb ..
  | .pshufd .. | .palignr .. | .pblendw .. | .psll .. | .psrl .. => {}
  | .pand .. | .pandn .. | .por .. | .pxor .. => {}
  -- The spec's unpack forms raise on no `CPUID` feature (SSE2).
  | .punpckl .. | .punpckh .. => {}
  | .sha256rnds2 .. | .sha256msg1 .. | .sha256msg2 .. => { sha := true }
  | .vmovups .. | .vmovaps .. | .vmovdqa .. | .vmovdqu .. | .vmovIn .. | .vmovOut .. | .vmovq .. | .vzeroupper | .vmovdqu32 ..
  | .vmovdqa32 .. | .vpadd .. | .vpror .. | .vpsrl .. | .vpternlogd .. | .vpshufb .. | .vshufps ..
  | .vpermi2 .. | .vinserti64x4 .. | .vpsll .. => { avx512 := true }
  | .vpand .. | .vpandn .. | .vpor .. | .vpxor .. => { avx512 := true }
  -- As every VEX or EVEX instruction; the spec's forms raise on no `CPUID` feature (AVX2, AVX512BW
  -- and AVX512_VBMI are only their `cpuid-group`s; GAPS.md, GAP-4).
  | .vpunpckl .. | .vpunpckh .. | .vperm2i128 .. | .vperm .. => { avx512 := true }
  -- The spec's `PCLMULQDQ` forms raise on no `CPUID` feature (PCLMULQDQ, VPCLMULQDQ, AVX and
  -- AVX512F are only their `cpuid-group`s; GAPS.md, GAP-4).
  | .pclmulqdq .. => {}
  | .vpclmulqdq .. => { avx512 := true }
  -- Not mapped yet (`.unmapped`): legacy SSE as the other legacy forms, VEX/EVEX as every VEX or
  -- EVEX instruction. Their own `CPUID` features come with their rows.
  | .movToAvx .. | .movFromAvx .. | .pcmpeq .. => {}
  | .vpcmpeq .. => { avx512 := true }

/-- The processor features instruction `i` assumes. -/
def _root_.Kraken.X64.Instr.features : Instr → Features
  | .regular _ _ (.adcx ..) | .regular _ _ (.adox ..) => { adx := true }
  | .regular _ _ (.mulx ..) | .regular _ _ (.rorx ..) | .regular _ _ (.shlx ..) | .regular _ _ (.shrx ..)
  | .regular _ _ (.sarx ..) => { bmi2 := true }
  | .regular _ _ (.tzcnt ..) | .regular _ _ (.andn ..) | .regular _ _ (.bextr ..) | .regular _ _ (.blsi ..)
  | .regular _ _ (.blsmsk ..) | .regular _ _ (.blsr ..) => { bmi1 := true }
  | .regular _ _ (.bzhi ..) | .regular _ _ (.pdep ..) | .regular _ _ (.pext ..) => { bmi2 := true }
  | .regular _ _ (.lzcnt ..) => { lzcnt := true }
  | .regular .. => {}
  | .avx _ _ op => op.features

end KrakenSDM
