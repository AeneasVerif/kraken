# C++0 Frontend & Verified Runtime Gap Audit for Lean 4 `src/kernel/`

**Scope:** Audit of the implemented C++0 (`Cpp0`) frontend (`LeanQbe/T/Frontend/C0/Cpp/`), recursive linking (`LinkRec.lean`, `MainLinkScc.lean`), bytecode VM (`FastInterp/`), verified allocator/containers (`Std/Alloc/`, `Std/Containers/`), Perceus runtime (`LeanLCNF/LcnfC0Rt.lean`), and `Examples/LeanKernelPrep/` against `/tmp/l4cpp.md` and the ~8k LOC Lean 4 C++ kernel (`type_checker.cpp`, `environment.cpp`, `inductive.cpp`, `quot.cpp`, `instantiate.cpp`, `abstract.cpp`, `level.cpp`, `expr.cpp`, `declaration.cpp`, `for_each_fn.cpp`, `replace_fn.cpp`, `equiv_manager.cpp`).

---

## 1. What C++0 + LeanQbe Already Supports Out-of-the-Box

As demonstrated by `Examples/LeanKernelPrep/{Runtime,Ast}.lean`, the 7-pass C++0 pipeline (`Cpp/Lower.lean`, `Cpp/Elab.lean`) already compiles and verifies idiomatic Lean 4 kernel-style C++11/17 code (`<= std3`, `0` sorry):

- **Lexing, preprocessing, namespaces, & linkage (`Lexer.lean`, `Parser.lean`, `Mangle.lean`, `Cxx17Sugar.lean`):**
  C99 preprocessing via `C0.tokenizeWithMacros` + `encodeScopeOp` (`::`); nested/reopened `namespace lean`, anonymous namespaces (`anon_tu<idx>_*`), `extern "C"` unmangled entry points (`lean_rt_slab_alloc_entry`), `using` directives/aliases, `typedef`, `enum class`, `constexpr` functions & constants, `if constexpr`, `static_assert`, `static_cast`/`reinterpret_cast`, and East/West `const &` (`QualType`).
- **8-byte `.regHandle` & `.sroa` classes + lexical RAII (`ClassRaii.lean`, `ClassRaiiLower.lean`, `ConstRef.lean`):**
  Classes `<= 8B` without bitfields/arrays/`f64` (`Name`, `Level`, `Expr`, `ConstantInfo`) classify as `.regHandle` and pass `const T &` in 1 GPR (`refAbiOf` `.valueReg`), with compile-time alias freezing (`checkNotFrozenVar`). Classes with `<= 7` flattened scalar fields classify as `.sroa`. Two-field RAII guards (`ScopedDiagnostics`) lower via SROA with deterministic destructors across all 8 exit paths (`return`, `TRY`, `break`, `continue`, `switch`, forward `goto`).
- **Value templates, sugar, & static overloading (`StdTypes.lean`, `OverloadStd.lean`, `cpp0.h`):**
  Zero-allocation SROA `optional<T>`, `expected<T, E>`, `expected<void, E>`, `span<T>`, `std::nullopt`, `TRY(decl, expr)` / `TRY_VOID(expr)`, range-based `for` over `span<T>`/`T[N]`, `auto` / structured bindings `auto [a, b] = ...`, trailing default arguments, 2-rank static overload resolution, and member/free operator overloading (`==`, `!=`, `<`, `[]`, `()`, `explicit operator bool()`).
- **Templates, lambdas, containers, & virtual dispatch (`MonoTemplates.lean`, `LambdaDesugar.lean`, `FnPtrLower.lean`, `BoringContainers.lean`, `MoveSem.lean`, `Obj/ObjLower.lean`):**
  Pass 0.6 template monomorphization (type/non-type params, variadic packs, fold expressions, explicit/partial specialization), stateless & capturing lambdas (lowering to `.regHandle`/`.sroa` closure structs; `[]` decays to closed-world `Expr.callTable`), linear move semantics (`T&&`, `std::move`, use-after-move rejection), `UniquePtr<T>`/`Array<T>`/`InplaceVector<T, N<=64>`, and single-inheritance virtual dispatch + `cpp0::is_a`/`dyn_cast`.
- **Cyclic linking, memory substrate, & allocator/containers (`ElabCore.lean`, `LinkRec.lean`, `MainLinkScc.lean`, `LeanLCNF/LcnfC0Rt.lean`, `Std/Alloc/`, `Std/Containers/`):**
  `cpp0_decl! (cyclic := true)` bypasses acyclicity checks; `LinkRec` (`checkCyclic`, `ModuleRecOk`, `Env.ofModuleRec`, `compileModuleRecTables`) and `MainLinkScc` (`BudgetModule`, `BudgetEnv.lfp`, `Chunk.recBudgetSCC`) prove recursive soundness and stack bounds across x86-64/ARM64/Wasm. `LeanKernelPrep` already aligns `LeanObjHdr` (`m_rc`, `m_cs_sz`, `m_other`, `m_tag` in 8B) with `LcnfC0Rt.lean`, while `Std/Alloc` (`C0Alloc` slab+buddy `c0_malloc`/`c0_free`) and `Std/Containers/GenMap.lean` (`c0_fxmap!`, `c0_fxset!`, `c0_undo_trail!` with `RepSpec.FxMapSlotsWf`) provide verified heap & Robin-Hood map substrates.

---

## 2. Concrete Gaps for Porting Full ~8k LOC `src/kernel/*.cpp`

We classify gaps into **Tier-1** (C++0 frontend ergonomics), **Tier-2** (IR/runtime/verification prerequisites), and **Tier-3** (permanently excluded C++ features).

### 2.1 `FastInterp` Cyclic & Stack-Alloc Soundness Bridge (Tier-2)
- **Current gap:** `FastInterp.compile` (`FastInterp/Compile.lean:409,549`) traps on `.stackalloc`, and both `FlatInterpDet.interpFn_terminates_of_wp` (`Det/FlatInterpDet.lean:607`) and `FastInterp.VerifiedProg.ofSpec` (`FastInterp/Entry.lean:493`) require acyclic `ModuleOk` (`M.externs = []`). Meanwhile `FastInterp/CompileStackSound.lean:26` handles `.stackalloc` only for acyclic `ModuleOk`.
- **Needed for `src/kernel/`:** Mutual recursion (`whnf_core` ↔ `is_def_eq_core` ↔ `infer_type_core`) plus `.memOnly` stack locals (`type_checker`) require a `ModuleRecOk` / `Env.ofModuleRec` termination & `AVM`/`Pack64VM` soundness bridge (`interpFn_terminates_of_wp_rec` + cyclic `compileStack` frame accounting bounded by `BudgetModule` depth).

### 2.2 Stack `alloca`, `&local`, and `> 7`-Field Mutable Local Aggregates (Tier-1 + Tier-2)
- **Current gap:** `isMemOnlyStackQualTy` (`ConstRef.lean:971`) + `lowerMemOnlyLocalDecl` (`ClassRaiiLower.lean:1604`) + `C0.Lower.lowerMemOnlyDecl` (`C0/Lower.lean:1099`) **do** lower `.memOnly` locals (`> 8B` structs with `> 7` scalar fields or nested arrays) via `Expr.stackalloc` when constructed as `TypeChecker tc(args);` or `= {0}`. However:
  1. Scalar, `.regHandle`, and `.sroa` locals have `isMemBacked = false`: `&local_scalar` (`ConstRef.lean:1097`), binding mutable `T &` (`ConstRef.lean:744`), and `[&local]` lambda captures (`LambdaDesugar.lean:1049`) fail closed (`"C0 has no stack alloca"`).
  2. `.memOnly` types (`type_checker`, `type_checker::state` holding `env` + `local_ctx` + caches) cannot be returned by value, constructed as temporaries (`ClassRaii.lean:759`), stored in `optional<T>`/`expected<T, E>` (`StdTypes.lean:133`), or flattened inside `.sroa` classes (`ClassRaiiLower.lean:1732`), and `C0.Lower` requires `.zeroInit` + `checkStackAllocOk` (`size < 2 GiB`).
- **Needed for `src/kernel/`:** Opt-in address-taken local promotion (`alloca` flag promoting referenced scalar/SROA locals to `Expr.stackalloc` in `ConstRef`/`LambdaDesugar`), plus keeping `type_checker` as a `.memOnly` class passed by `type_checker &`/`*` with in-place construction.

### 2.3 Hash-Consing & Memoization Caches (`equiv_manager`, `expr_map`, `whnf` caches) (Tier-1 + Tier-2)
- **Current gap:** `Std/Containers/GenMap.lean` (`c0_fxmap!`, `c0_fxset!`) generates non-templated Robin-Hood tables over scalar/pointer keys using 64-bit SplitMix (`emitFxHashBody`). It lacks: (a) composite keys (`(Expr, Expr)` for `equiv_manager`, `(Expr, Levels)`), (b) custom `hash_key`/`eq_key` hooks for structural DAG equivalence vs pointer identity, (c) `> 8B` value payloads without manual pointer indirection, and (d) an idiomatic C++0 `C0Alloc` allocator handle adapter so `type_checker` caches don't hand-roll `GenMap` C-style `init`/`free` calls.

### 2.4 `lean_object*` Perceus RC & RAII `object_ref` Smart Handle (Tier-1 + Tier-2)
- **Current gap:** `LeanKernelPrep/Runtime.lean` uses a bump-only `SlabArena` (`m_rc = 1`, no deallocation), while `LeanLCNF/LcnfC0Rt.lean` implements verified `lcnf_alloc`, `lcnf_free_obj`, `lcnf_dec_ref_cold`, and `lcnf_mark_persistent` in pure C0 (`33,672 B` `LcnfC0Rt` state). C++0 has **no** `object_ref` / `expr` / `name` / `level` RAII smart handle bridging `LcnfC0Rt` (`inc` on copy ctor/assign, steal+null on move ctor/assign, `dec` on dtor with `(raw & 1) == 0` scalar bypass and `m_rc == 0` persistent bypass, and `is_exclusive()` for in-place Perceus reuse in `instantiate.cpp`/`abstract.cpp`).
- **Note on `ClassRaii`:** `ClassRaii` treats any class with a user dtor as non-copyable unless move-enabled (`MoveSem.lean:173`), and does not yet support custom copy-ctor `inc` on `.regHandle` (`8B`) types cleanly in `checkSigNoDtorByVal` (`ClassRaii.lean:1084`: `.regHandle` bypasses move-only only if copyable!). Supporting copyable RC `8B` handles (`inc` on copy, `dec` on dtor, elided on `const T &`) is essential so `expr const &` avoids RC traffic just like Lean 4's `object_ref`.

### 2.5 `std::function` vs Static Template/Functor Closures (`for_each_fn`, `replace_fn`) (Tier-1)
- **Current gap:** `FnPtrLower.lean` lowers stateless lambdas (`[]`) to `CallTable` tags, but capturing lambdas (`LambdaDesugar.lean`) produce concrete un-erased closure structs and cannot convert to `std::function<bool(expr const &)>` (which requires type-erased heap/SBO dispatch). Moreover, `for_each_fn.cpp` and `replace_fn.cpp` traverse `Expr` DAGs using recursive `apply(e, offset)` methods calling a user callback/visitor.
- **Workaround / Tier-1 fix:** Keep `for_each_fn` and `replace_fn` as **header templates** `template <typename Fn>` (matching `Logic/Rep/Functor.lean`'s `forEachConstSpec`/`forEachRefSpec` pattern) instantiated by `MonoTemplates.lean`, and ensure `MonoTemplates` + `LambdaDesugar` + `ClassRaii` compose cleanly when a capturing lambda is passed by `Fn &` into a recursive template helper with `(cyclic := true)` (today `MonoTemplates` runs in Pass 0.6 *before* `LambdaDesugar` in Pass 1b.5, so template functions taking lambda `auto`/template params already instantiate per closure type, **provided** `&local_cache` capture doesn't hit the non-`stackalloc` error).

### 2.6 `throw kernel_exception` -> `expected<T, KernelErr>` + `TRY` (Tier-1 + Tier-3)
- **Current gap:** `throw`/`try`/`catch` are permanently Tier-3 rejected (`ParseBase.lean:496`). Replacing `throw` with `expected<T, E>` + `TRY` works well (`LeanKernelPrep/Runtime.lean`), **except** `StdTypes.lean:133` forbids `> 8B` error types in `expected<T, E>` (`<= 7` regs total). Rich Lean exceptions (`unknown_constant_exception(env, name)`, `app_type_mismatch_exception(env, app, fn_type, arg_type)`) cannot be stored inline in `E`.
- **Fix:** Use a `<= 8B` `KernelErr` code or tagged `KernelDiag *` handle (`u64`), recording rich `(err_kind, expr1, expr2, name)` payloads into the caller's `Diagnostics` / `KernelDiag` state (`Runtime.lean:109`) before returning `expected<T, KernelErr>::err(...)`.

### 2.7 Multi-TU Header/Inline Deduplication, Reopened Namespaces, & Globals (Tier-1)
- **Current gaps found in `Lower.lean`, `Mangle.lean`, `Obj/Hierarchy.lean`, `Parser.lean`:**
  1. **Cross-TU non-inline methods:** `compileCpp0MultiToC0` (`Lower.lean:801`) compiles each TU independently before `mergeC0TranslationUnits` (`Lower.lean:641`). If a `.hpp` declares a non-inline method (`body = none`) on a `.regHandle`/`.sroa` class and `.cpp` B calls it, `ClassRaiiLower` (`ClassRaiiLower.lean:1950`) synthesizes `__val`/`__sroa` using `md.body.getD []` (empty stub!) instead of deferring linkage.
  2. **Per-TU mangling vs inline dedup:** `mergeC0TranslationUnits` (`Lower.lean:649`) deduplicates `inline` `fnDef`s only on exact AST equality (`prev == fd`), which fails if an inline header helper contains `anon_tu<idx>_*`, `__Lambda_tu<idx>_*`, or `call_table` indices (`tuIdx`-dependent).
  3. **Out-of-line method scope & return checks:** `Mangle.lean:1323` resolves out-of-line `Ret Cls::m(...)` signatures in enclosing namespace scope rather than `Cls`'s `clsUsings` (missing nested `Cls::Sub` aliases), and `Obj/Hierarchy.lean:127` uses structural `orig.retTy != fd.retTy` instead of `canonTypeEq`.
  4. **Mutable globals:** `Parser.lean:2098` rejects mutable top-level globals (requiring Lean's `g_nat_zero`, `g_bool_true`, etc. to be `constexpr` constants or passed via explicit `Environment` / `LcnfC0Rt` global slots).

### 2.8 Big-SCC Stack-Budgeting & Automated `BudgetFn` Inference (Tier-2)
- **Current gap:** `MainLinkScc.lean` (`BudgetFn`, `BudgetModule`, `BudgetEnv.lfp`) and `LinkRec.lean` prove machine stack safety for mutual recursion, but callers must manually supply `maxFrame`/`minEntry` per `BudgetFn` (`LcnfC0RecDemo.lean`, `LcnfC0TreeDemo.lean`) and manually partition SCCs. Porting `type_checker.cpp` + `inductive.cpp` (dozens of mutually recursive functions across `whnf`/`is_def_eq`/`infer_type`) needs an automated pre-elaboration tool computing Tarjan SCCs + per-function `Rega.effFrame` (`maxFrame`) + acyclic callee DAG `minEntry` bounds.

### Summary Classification

| Tier | Features | Status for `src/kernel/` |
|---|---|---|
| **Tier-1 (Ergonomic wins)** | Address-taken local `alloca` promotion, copyable RC `8B` handles, `GenMap` composite-key/C++0 wrapper, `KernelDiag` error payload, multi-TU symbol merge before lowering, `clsUsings` in out-of-line methods | Actionable C++0 pass upgrades |
| **Tier-2 (IR/Proof prereqs)** | `FastInterp` cyclic `ModuleRecOk` + `compileStack` bridge, `LcnfC0Rt` Perceus `object_ref` soundness, automated Tarjan SCC + `BudgetFn` bound inference | Required for verified full-kernel execution |
| **Tier-3 (Excluded)** | C++ `throw`/`try`/`catch`, RTTI (`dynamic_cast`/`typeid`), `new`/`delete`, `const_cast`, heap STL (`std::vector`/`unordered_map`), `std::function`, mutable globals | Permanently out of scope; replace by `expected`+`TRY`, `cpp0::dyn_cast`, `C0Alloc`/`GenMap`, template visitors, explicit state |

---

## 3. Prioritized Roadmap (M4 .. M6)

1. **M4 — Pure Kernel Core + `FastInterp` Cyclic Bridge (`level.cpp`, `expr.cpp`, `instantiate.cpp`, `abstract.cpp`, `for_each_fn.cpp`, `replace_fn.cpp`):**
   - Land **Tier-2**: `ModuleRecOk` termination & `compileStack` bridge in `FastInterp/Entry.lean` + `Det/FlatInterpDet.lean`.
   - Land **Tier-1**: opt-in `&local` `stackalloc` promotion (`ConstRef`/`LambdaDesugar`), composite-key `FxMap` (`GenMap.lean`) + `KernelDiag` side-channel for `expected<T, KernelErr>`, and pre-lowering multi-TU merge (`ClassRaiiLower` / `Lower.lean`) + `clsUsings` out-of-line resolution.
   - Verify template-based `for_each_expr<Fn>` / `replace_expr<Fn>` + hash-consing/memoization caches over `SlabArena` / `C0Alloc` on `LeanKernelPrep`.
2. **M5 — Perceus `object_ref` & Core Type Checker (`equiv_manager.cpp`, `declaration.cpp`, `environment.cpp`, `type_checker.cpp`):**
   - Land **Tier-2**: C++0 RAII `object_ref` (`inc`/`dec`/`is_exclusive`) verified against `LcnfC0Rt.lean` (`LeanLCNF/Perceus`) and `C0Alloc` (`Std/Alloc/Spec/Slab.lean`), lifting copyable-dtor restrictions for `8B` RC handles.
   - Land **Tier-2**: Automated Tarjan SCC + `BudgetFn` (`maxFrame`/`minEntry`) generator for `MainLinkScc.lean`.
   - Port & verify `whnf_core` ↔ `is_def_eq_core` ↔ `infer_type_core` + `environment::add` (pure & quotient/definitional reduction) using `BudgetEnv.lfp` + `FrameCalc`.
3. **M6 — Full Trusted Kernel Parity (`quot.cpp`, `inductive.cpp`) & Dual-Arch + `FastInterp` Attestation:**
   - Port `quot.cpp` and `inductive.cpp` (positivity, recursor generation, K-like elimination) on top of M5 `TypeChecker` + `Environment`.
   - Connect closed `MainLinkScc.Chunk.recBudgetSCC` + `FastInterp` cyclic proofs to differential tests against upstream Lean 4 `src/kernel/` across x86-64, ARM64, and Wasm.
