module

public import Kraken.X64.Syntax
meta import LeanQbe.T.Native.Std3Guard

set_option autoImplicit false

namespace LeanQbe.T.Amd64.Native

public abbrev X64Dir : Type := _root_.Directive

/-- Explicit check on every `Kraken.X64.Operation` constructor (no catch-all):
rejects `DF`-modifying instructions (`cld`, `std`) and string ops (`movs`, `stos`). -/
@[expose] public def opClean {w : Width} : Operation w → Bool
  | .cld | .std | .movs _ | .stos _ => false
  | .mov .. | .movsx .. | .movzx .. | .push .. | .pop .. | .setcc .. | .cmovcc ..
  | .lea .. | .add .. | .adc .. | .adcx .. | .adox .. | .inc .. | .dec .. | .neg ..
  | .sub .. | .sbb .. | .cmp .. | .mul .. | .mulx .. | .imul1 .. | .imul ..
  | .div .. | .idiv .. | .test .. | .and .. | .not .. | .or .. | .xor ..
  | .shl .. | .shr .. | .sar .. | .shld .. | .shrd .. | .rol .. | .ror ..
  | .rcl .. | .rcr .. | .bswap .. | .lzcnt .. | .tzcnt .. | .popcnt ..
  | .shlx .. | .shrx .. | .sarx .. | .rorx .. | .jcc .. | .jmp .. | .call ..
  | .ret | .nop _ | .nopalign .. | .prefetch .. => true

/-- Explicit check on every `Kraken.X64.AvxOperation` constructor (no catch-all):
rejects SSE FP arithmetic (`addps`, `subps`) whose hardware behavior depends on/updates `MXCSR`. -/
@[expose] public def avxOpClean {w : AvxWidth} : AvxOperation w → Bool
  | .addps .. | .subps .. => false
  | .movups .. | .vmovups .. | .movaps .. | .movdqu .. | .movdqa .. | .paddd ..
  | .pshufb .. | .pshufd .. | .palignr .. | .pblendw .. | .vmovdqu .. | .vmovIn ..
  | .vmovOut .. | .vmovq .. | .vzeroupper | .sha256rnds2 .. | .sha256msg1 ..
  | .sha256msg2 .. | .vmovdqu32 .. | .vmovdqa32 .. | .vpaddd .. | .vprord ..
  | .vpsrld .. | .vpternlogd .. => true

/-- Rejects raw `.byteArray` / `.word` directives that could encode unmodeled opcodes
such as `ldmxcsr` or `fldcw`, and checks instruction constructors via `opClean`/`avxOpClean`. -/
@[expose] public def dirClean : X64Dir → Bool
  | .instr (.regular _ _ op) => opClean op
  | .instr (.avx _ _ op) => avxOpClean op
  | .label _ => true
  | .byteArray _ | .word _ _ => false

/-- Decidable, kernel-evaluable ABI cleanliness predicate for x86-64 Kraken programs. -/
@[expose] public def abiClean : List X64Dir → Bool
  | [] => true
  | d :: ds => dirClean d && abiClean ds

public theorem abiClean_nil : abiClean [] = true := rfl
#assert_std3 abiClean_nil

public theorem abiClean_cons (d : X64Dir) (ds : List X64Dir) :
    abiClean (d :: ds) = (dirClean d && abiClean ds) := rfl
#assert_std3 abiClean_cons

public theorem abiClean_append (xs ys : List X64Dir) :
    abiClean (xs ++ ys) = (abiClean xs && abiClean ys) := by
  induction xs with
  | nil => simp [abiClean]
  | cons d ds ih => simp [abiClean, ih, Bool.and_assoc]
#assert_std3 abiClean_append

/-- `abiClean` distributes over `List.flatten` for `O(K)` chunked composition. -/
public theorem abiClean_flatten :
    ∀ {chunks : List (List X64Dir)},
      (∀ ds ∈ chunks, abiClean ds = true) →
      abiClean chunks.flatten = true
  | [], _ => rfl
  | ds :: rest, h => by
    simp only [List.flatten_cons, abiClean_append, Bool.and_eq_true]
    exact ⟨h ds List.mem_cons_self,
      abiClean_flatten fun c hc => h c (List.mem_cons_of_mem _ hc)⟩
#assert_std3 abiClean_flatten

public theorem abiClean_iff_forall (prog : List X64Dir) :
    abiClean prog = true ↔ ∀ d ∈ prog, dirClean d = true := by
  induction prog with
  | nil => simp [abiClean]
  | cons d ds ih =>
    constructor
    · intro h x hx
      simp only [abiClean, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hx with rfl | hx
      · exact h.1
      · exact ih.1 h.2 x hx
    · intro h
      simp only [abiClean, Bool.and_eq_true]
      exact ⟨h d (by simp), ih.2 fun x hx => h x (by simp [hx])⟩
#assert_std3 abiClean_iff_forall

public theorem dirClean_of_mem {prog : List X64Dir} {d : X64Dir}
    (h : abiClean prog = true) (hmem : d ∈ prog) : dirClean d = true :=
  (abiClean_iff_forall prog).1 h d hmem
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
    .instr (.regular asz w .std) ∉ prog := by
  intro hm
  exact Bool.false_ne_true (dirClean_of_mem h hm)
#assert_std3 abiClean_no_std

public theorem abiClean_no_cld {prog : List X64Dir}
    (h : abiClean prog = true) (asz w : Width) :
    .instr (.regular asz w .cld) ∉ prog := by
  intro hm
  exact Bool.false_ne_true (dirClean_of_mem h hm)
#assert_std3 abiClean_no_cld

public theorem abiClean_no_movs {prog : List X64Dir}
    (h : abiClean prog = true) (asz w : Width) (rep : Bool) :
    .instr (.regular asz w (.movs rep)) ∉ prog := by
  intro hm
  exact Bool.false_ne_true (dirClean_of_mem h hm)
#assert_std3 abiClean_no_movs

public theorem abiClean_no_stos {prog : List X64Dir}
    (h : abiClean prog = true) (asz w : Width) (rep : Bool) :
    .instr (.regular asz w (.stos rep)) ∉ prog := by
  intro hm
  exact Bool.false_ne_true (dirClean_of_mem h hm)
#assert_std3 abiClean_no_stos

public theorem abiClean_no_byteArray {prog : List X64Dir}
    (h : abiClean prog = true) (arr : ByteArray) :
    .byteArray arr ∉ prog := by
  intro hm
  exact Bool.false_ne_true (dirClean_of_mem h hm)
#assert_std3 abiClean_no_byteArray

public theorem abiClean_no_word {prog : List X64Dir}
    (h : abiClean prog = true) (bytes : Nat) (e : ConstExpr) :
    .word bytes e ∉ prog := by
  intro hm
  exact Bool.false_ne_true (dirClean_of_mem h hm)
#assert_std3 abiClean_no_word

end LeanQbe.T.Amd64.Native
