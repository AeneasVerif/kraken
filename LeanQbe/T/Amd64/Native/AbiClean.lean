module

public import Kraken.X64.Syntax
public import LeanQbe.T.Native.AbiCleanCommon
meta import LeanQbe.T.Native.Std3Guard

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Native

open Kraken.X64

public abbrev X64Dir : Type := Kraken.X64.Directive

/-- Explicit check on every `Kraken.X64.Operation` constructor (no catch-all):
rejects `DF`-modifying instructions (`cld`, `std`) and string ops (`movs`, `stos`). -/
@[expose] public def opClean {w : Width} : Operation w → Bool
  | .cld | .std | .movs _ | .stos _ => false
  | .mov .. | .movbe .. | .movsx .. | .movzx .. | .push .. | .pop .. | .setcc .. | .cmovcc ..
  | .lea .. | .add .. | .adc .. | .adcx .. | .adox .. | .inc .. | .dec .. | .neg ..
  | .sub .. | .sbb .. | .cmp .. | .mul .. | .mulx .. | .imul1 .. | .imul ..
  | .div .. | .idiv .. | .test .. | .and .. | .not .. | .or .. | .xor ..
  | .shl .. | .shr .. | .sar .. | .shld .. | .shrd .. | .rol .. | .ror ..
  | .rcl .. | .rcr .. | .bswap .. | .lzcnt .. | .tzcnt .. | .bsf .. | .bsr .. | .popcnt ..
  | .bt .. | .bts .. | .btr .. | .btc .. | .xchg .. | .shlx .. | .shrx .. | .sarx .. | .rorx ..
  | .andn .. | .bextr .. | .blsi .. | .blsmsk .. | .blsr .. | .bzhi .. | .pdep .. | .pext ..
  | .jcc .. | .jrcxz .. | .loop .. | .jmp .. | .call ..
  | .cbw | .cwd | .ret | .nop | .prefetch .. => true

/-- Explicit check on every `Kraken.X64.AvxOperation` constructor (no catch-all):
rejects legacy SSE packed `f32` (`addps`, `subps`); permits AVX VEX scalar `f64` RN-even ops
(SysV ABI default `MXCSR = 0x1F80`, with `ldmxcsr`/`fldcw` permanently rejected by `dirClean`). -/
@[expose] public def avxOpClean {w : AvxWidth} : AvxOperation w → Bool
  | .addps .. | .subps .. => false
  | .movups .. | .vmovups .. | .movaps .. | .vmovaps .. | .movdqu .. | .movdqa .. | .vmovdqa ..
  | .movToAvx .. | .movFromAvx .. | .padd .. | .pcmpeq .. | .pshufb .. | .pand .. | .pandn ..
  | .por .. | .pxor .. | .psll .. | .psrl .. | .punpckl .. | .punpckh ..
  | .pshufd .. | .palignr .. | .pblendw .. | .vmovdqu .. | .vmovIn ..
  | .vmovOut .. | .vmovq .. | .vzeroupper | .sha256rnds2 .. | .sha256msg1 ..
  | .sha256msg2 .. | .vmovdqu32 .. | .vmovdqa32 .. | .vpadd .. | .vpcmpeq .. | .vperm ..
  | .vpror .. | .vpternlog .. | .vpshufb .. | .vshufps .. | .vpermi2 .. | .vinserti64x4 ..
  | .vpsll .. | .vpsrl .. | .vpand .. | .vpandn .. | .vpor .. | .vpxor ..
  | .vpunpckl .. | .vpunpckh .. | .vperm2i128 .. | .pclmulqdq .. | .vpclmulqdq ..
  | .vaddsd .. | .vsubsd .. | .vmulsd .. | .vdivsd .. | .vsqrtsd ..
  | .vfmadd231sd .. | .vucomisd .. | .vcvtsi2sd .. | .vcvttsd2si ..
  | .vaddpd .. | .vsubpd .. | .vmulpd .. | .vfmadd231pd ..
  | .vbroadcastsd .. | .vcvtps2pd .. | .vunpcklpd .. | .vunpckhpd ..
  | .vinsertf128 .. | .vextractf128 ..
  | .vmovupd .. | .vpandq .. | .vpxorq .. | .vinsertf64x4 .. | .vextractf64x4 .. => true

/-- Rejects raw `.byteArray` / `.word` directives that could encode unmodeled opcodes
such as `ldmxcsr` or `fldcw`, and checks instruction constructors via `opClean`/`avxOpClean`. -/
@[expose] public def dirClean : X64Dir → Bool
  | .instr (.regular _ _ op) => opClean op
  | .instr (.avx _ _ op) => avxOpClean op
  | .label _ => true
  | .byteArray _ | .word _ _ | .align _ _ | .nop _ | .nops _ => false

/-- Decidable, kernel-evaluable ABI cleanliness predicate for x86-64 Kraken programs. -/
@[expose] public def abiClean : List X64Dir → Bool :=
  LeanQbe.T.Native.abiCleanList dirClean

/-- Decidable static guard certifying a directive emits zero EVEX/512-bit AVX-512 instructions
(safe for AVX2-only baseline hosts such as Zen 3). -/
@[expose] public def noEvexDir : X64Dir → Bool
  | .instr (.avx _ .W512 _) => false
  | .instr (.avx _ _ (.vmovdqu32 ..)) | .instr (.avx _ _ (.vmovdqa32 ..))
  | .instr (.avx _ _ (.vpror ..)) | .instr (.avx _ _ (.vpternlog ..))
  | .instr (.avx _ _ (.vpandq ..)) | .instr (.avx _ _ (.vpxorq ..))
  | .instr (.avx _ _ (.vinsertf64x4 ..)) | .instr (.avx _ _ (.vextractf64x4 ..)) => false
  | _ => true

/-- Decidable static guard certifying an entire x86-64 Kraken program emits zero EVEX bytes. -/
@[expose] public def noEvexProg : List X64Dir → Bool :=
  LeanQbe.T.Native.abiCleanList noEvexDir

public theorem abiClean_nil : abiClean [] = true := rfl
#assert_std3 abiClean_nil

public theorem abiClean_cons (d : X64Dir) (ds : List X64Dir) :
    abiClean (d :: ds) = (dirClean d && abiClean ds) := rfl
#assert_std3 abiClean_cons

public theorem abiClean_append (xs ys : List X64Dir) :
    abiClean (xs ++ ys) = (abiClean xs && abiClean ys) :=
  LeanQbe.T.Native.abiCleanList_append dirClean xs ys
#assert_std3 abiClean_append

/-- `abiClean` distributes over `List.flatten` for `O(K)` chunked composition. -/
public theorem abiClean_flatten {chunks : List (List X64Dir)}
    (h : ∀ ds ∈ chunks, abiClean ds = true) :
    abiClean chunks.flatten = true :=
  LeanQbe.T.Native.abiCleanList_flatten dirClean h
#assert_std3 abiClean_flatten

public theorem abiClean_iff_forall (prog : List X64Dir) :
    abiClean prog = true ↔ ∀ d ∈ prog, dirClean d = true :=
  LeanQbe.T.Native.abiCleanList_iff_forall dirClean prog
#assert_std3 abiClean_iff_forall

public theorem dirClean_of_mem {prog : List X64Dir} {d : X64Dir}
    (h : abiClean prog = true) (hmem : d ∈ prog) : dirClean d = true :=
  LeanQbe.T.Native.dirClean_of_abiCleanList h hmem
#assert_std3 dirClean_of_mem

public theorem opClean_of_mem {prog : List X64Dir} {asz w : Width} {op : Operation w}
    (h : abiClean prog = true) (hmem : .instr (.regular asz w op) ∈ prog) :
    opClean op = true :=
  dirClean_of_mem h hmem
#assert_std3 opClean_of_mem

public theorem avxOpClean_of_mem {prog : List X64Dir} {asz : Width} {w : AvxWidth}
    {op : AvxOperation w} (h : abiClean prog = true)
    (hmem : .instr (.avx asz w op) ∈ prog) : avxOpClean op = true :=
  dirClean_of_mem h hmem
#assert_std3 avxOpClean_of_mem

public theorem abiClean_no_std {prog : List X64Dir}
    (h : abiClean prog = true) (asz w : Width) :
    .instr (.regular asz w .std) ∉ prog :=
  LeanQbe.T.Native.not_mem_of_abiCleanList_false h rfl
#assert_std3 abiClean_no_std

public theorem abiClean_no_cld {prog : List X64Dir}
    (h : abiClean prog = true) (asz w : Width) :
    .instr (.regular asz w .cld) ∉ prog :=
  LeanQbe.T.Native.not_mem_of_abiCleanList_false h rfl
#assert_std3 abiClean_no_cld

public theorem abiClean_no_movs {prog : List X64Dir}
    (h : abiClean prog = true) (asz w : Width) (rep : Bool) :
    .instr (.regular asz w (.movs rep)) ∉ prog :=
  LeanQbe.T.Native.not_mem_of_abiCleanList_false h rfl
#assert_std3 abiClean_no_movs

public theorem abiClean_no_stos {prog : List X64Dir}
    (h : abiClean prog = true) (asz w : Width) (rep : Bool) :
    .instr (.regular asz w (.stos rep)) ∉ prog :=
  LeanQbe.T.Native.not_mem_of_abiCleanList_false h rfl
#assert_std3 abiClean_no_stos

public theorem abiClean_no_byteArray {prog : List X64Dir}
    (h : abiClean prog = true) (arr : ByteArray) :
    .byteArray arr ∉ prog :=
  LeanQbe.T.Native.not_mem_of_abiCleanList_false h rfl
#assert_std3 abiClean_no_byteArray

public theorem abiClean_no_word {prog : List X64Dir}
    (h : abiClean prog = true) (bytes : Nat) (e : ConstExpr) :
    .word bytes e ∉ prog :=
  LeanQbe.T.Native.not_mem_of_abiCleanList_false h rfl
#assert_std3 abiClean_no_word

end LeanQbe.T.Amd64.Native
