# regex_c0: verified regex membership by derivatives

`regex_c0!` proves goals `r.lang w` and `¬ r.lang w`, for a closed extended regular expression
`r : RegexSpec.RE` (with intersection and complement) and a closed string `w` over Unicode code
points, by running a C0 membership checker whose correctness is proved in Lean. The checker
runs as native code (x86-64, AArch64) or in LeanQbe's verified interpreter.

```lean
open RegexSpec in
theorem ident : (RE.cat (.range 97 122) (.star (.alt (.range 97 122) (.range 48 57)))).lang
    "x42abc".toList := by
  regex_c0!
```

## Design

* **Semantics.** `RegexSpec/Basic.lean` defines `RE`, its language `RE.lang` by structure (no
  derivatives, no automata), and proves Brzozowski derivatives correct (`lang_deriv`,
  `matchesCodes_iff`). This is the only trusted definition.
* **The checker** (`c/rxm.c0`, `c/rx.h`) keeps regex terms in a hash-consed arena of `u64`
  words (node `i` = `tag, a, b, nullable`). Smart constructors normalize as they build:
  unions and intersections are merged sorted spines (associativity, commutativity,
  idempotence), with units and zeros of `·`, `|`, `&`, and `~~r = r`, `∅* = ε* = ε`,
  `r** = r*`. Derivatives are Antimirov-style (a union of parts) and computed by an
  explicit-stack post-order walk with a per-(node, code point) cache. Every function takes one
  pointer to the context struct `RxCtx` (counters and buffer pointers), which keeps all
  functions within the backend's register-only calling convention (at most 6 arguments on
  x86-64). Hash-table hits are re-checked against the arena, so the hash table carries no
  invariant.
* **Contracts** (`RegexC0/Model.lean`, `RegexC0/Specs.lean`): `den ws i` is the term of node
  `i`; each function returns a node whose term is equivalent (`RE.Equiv`) to the intended one
  unless the out-of-memory flag is set; the arena only grows (`Grows`).
* **Wire format** (`RegexC0/Decode.lean`): the regex buffer is six header words
  `r, cap, hb, tcap, cb, kcap` followed by `r` post-order records `tag, a, b`; the string buffer
  holds one code point per word. The kernel checks that the buffers encode the goal's `r` and
  `w`; for the regex it re-encodes `r` (`encP`) rather than decoding the buffer, which is
  several times cheaper at large sizes; for a string literal `s` it matches
  `String.ofList L = s` syntactically instead of reducing `s.toList` (UTF-8 decoding).

## Files

| File | Contents |
|---|---|
| `RegexSpec/Basic.lean` | `RE`, `RE.lang`, `nullable`, `deriv`, their correctness |
| `c/rx.h`, `c/rxm.c0` | the C0 checker (10 functions) |
| `RegexC0/Elab.lean`, `Program.lean`, `Ctx.lean` | elaboration of the C0 files; the `RxCtx` record view |
| `RegexC0/Model.lean`, `Lemmas.lean` | meaning of the arena; language identities |
| `RegexC0/Specs.lean` | the contract of every C0 function |
| `RegexC0/Proofs/*.lean` | one WP proof per function (`rx_<fn>_wp`) |
| `RegexC0/Proc.lean` | module correctness, `QbeUnit`, ABI, `NativeProc`, soundness of a run |
| `RegexC0/Native.lean` | `qbe_realize`: the checked native image |
| `RegexC0/Decode.lean` | kernel-fast encoders/decoders of the buffers |
| `RegexC0/Tactic.lean`, `RegexC0Demo.lean` | `regex_c0!`; examples and the axiom audit |
| `c/cli_match.c`, `examples/regex_c0/scripts/GenMatch.lean` | differential test of the C0 file against `RE.matchesCodes` (see below) |

## What is proved

| Theorem | Statement |
|---|---|
| `rx_<fn>_wp` (`Proofs/`) | each C0 function body satisfies its contract (`Func.wp`) |
| `rxModule_ok` (`Proc.lean`) | the module is a verified `QbeUnit` |
| `rx_callSpec` | `rx_match` on byte buffers establishes `rxPost` for every scratch size |
| `rx_lang`, `rx_not_lang` (and `*_str`) | an observed run with return code 1 (0) gives `r.lang w` (`¬ r.lang w`) for the regex and string the buffers encode |

All of these depend only on `propext`, `Classical.choice` and `Quot.sound`.

**Trust boundary.** The statement you rely on is `RE.lang` (`RegexSpec/Basic.lean`). The
contracts, the arena model, the tactic's encoding, its buffer sizing and its probing runs are
not trusted: a wrong encoding or a wrong buffer only makes the kernel check or the run fail.
A proof by `regex_c0!` depends on one observation axiom stating the run:

| execution | axiom | what it trusts |
|---|---|---|
| native (default when a realization for the host exists) | `…_native_obs` | Kraken's ISA model of the CPU and the W^X loader |
| verified interpreter (fallback: `LEANQBE_NATIVE_HOST=none`, other architectures, W^X denied, or `-Dleanqbe.exec.policy=interp`) | `…_interp_obs` | the Lean compiler and runtime evaluating the interpreter |

`RegexC0Demo.lean` also contains a kernel-only regression check (`kernel_only`, the C0 code evaluated
by the kernel, no observation axiom); it is too slow for anything but a trivial input and is not
exposed as tactic syntax.

**Not proved.** Completeness: return codes 2 (input rejected) and 3 (scratch buffer too small;
the tactic retries with a larger one up to `regex_c0.maxScratchBytes`, default `2^32` bytes) carry
no meaning, and the derivative loop's fuel can make the checker give up. That the C0 file means what
C99 says it means: the meaning of the code is its elaboration to LeanQbe's IR. On AArch64 the
realization is built and checked, but has not been run on AArch64 hardware yet.

## Measurements

Per goal, `lake lean RegexC0Demo.lean -- -DElab.async=false -Dtrace.profiler=true`
(x86-64 Linux, as of `nightly-2026-11-08`), elaboration time of the theorem in seconds:

| goal | native (default) | interpreter (`-Dleanqbe.exec.policy=interp`) |
|---|---|---|
| small goals (`ident`, `evenNoA`, Unicode, `ε`, `∅`) | 0.68 | 1.44 to 1.57 |
| 2000-character string (`long_pos`, `long_neg`) | 1.15 to 1.18 | 2.51 to 2.57 |
| first run out of scratch, then retry (`sixth_pos`, `sixth_neg`) | 1.70 | 4.98 |
| all of `RegexC0Demo.lean` (wall clock) | 30 s | 47 s |

Most of this is a fixed cost per execution, not the checker: the machine code takes under 15 ms
even on 4000 characters. While `attest/LeanQbeAttest.lean` caches `Code.load` (`loaded`) and
`decodeFlatModule` (`loadedFlat`), on the native path it still runs `verifyReal` (`Std3Guard`) on
every call (about 0.67 s), and on the interpreter path it still evaluates `kInterpTarget` (`kNatLit`
over `InterpRealization.ofUnit`, about 1.3 s). Both per-call kernel check costs are shared by every
user of `LeanQbe.Attest.runExec`.

Kernel cost of tying the buffers to the goal, from the whole-theorem check:

| input | kernel |
|---|---|
| `(ab)*` on 5000 characters | 0.20 s |
| `(ab)*` on 8000 characters | 0.29 s |
| balanced `cat` of 8000 leaves (16k records) | 0.83 s |
| balanced `cat` of 16000 leaves (32k records) | 1.98 s |

Comparing the goal string with `String.ofList L` costs about 2 ms at 20000 characters, against
about 2.5 s for reducing `s.toList` (UTF-8 decoding in the kernel), which the tactic avoids.

## Build and check

```
lake build --wfail                       # the proofs and the native realization
lake build RegexC0Demo --wfail           # build the full demo and axiom checks
lake lean RegexC0Demo.lean               # run the demo (lake lean loads the native loader)
LEANQBE_NATIVE_HOST=none lake -R build   # interpreter only; `lake -R build` to go back
LEANQBE_NATIVE_HOST=arm64 lake -R build RegexC0.Native   # build/check the AArch64 image
```

Differential test of the C0 file, compiled by a C compiler, against the Lean specification:

```
cc -O2 -Ic -o /tmp/rx_cli_match c/cli_match.c
lake env lean --run scripts/GenMatch.lean 2000 5 1 | /tmp/rx_cli_match   # cases, length, seed
```

Repo-root `scripts/native_ci.sh` runs `RegexDemo.lean` in every execution mode.
