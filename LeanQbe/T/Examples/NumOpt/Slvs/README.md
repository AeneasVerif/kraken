# Verified Nonlinear Constraint Certification (`LeanQbe.T.Examples.NumOpt.Slvs`)

Machine-checked **a posteriori Krawczyk root certification**, **Neumann-series rank & exact DOF**,
and **High-$m$ Parametric GD&T `#certifyBox` sheet-persistence** theory over Bishop constructive
Cauchy reals (`Flint.Ref.CReal`, `<= std3`, `0` Mathlib, `0` Brouwer topology, `0` `sorry`), paired
with two closed pure-GPR dual-arch (`Amd64` + `Arm64` `Realization byteSem`) verified C0 verifiers
targeting SolveSpace & Dune 3D constraint systems $F(y; p) = 0$:

1. **`SLVS1` (v1, algebraic 9-op DAG, `33` functions, frozen):** `CONST..SQUARE`.
2. **`SLVS2` (v2, transcendental 13-op DAG, `56` functions, 100% additive):** extends `SLVS1` with
   certified pure-GPR `SIN=9`, `COS=10`, `ASIN=11`, `ACOS=12` (114-bit Machin $\pi/2$ 3-part range
   reduction, 10-term alternating Leibniz Taylor bounds, 4-fold half-angle `atan` reduction, strict
   $|x| < 1$ domain guards, and MVT 2-point interval-slope AD) while remaining **100% wire
   backward-compatible** with `SLVS1` v1 tapes.

---

## 1. Architecture & Module Map

```text
LeanQbe/T/Examples/NumOpt/
├── Slvs/
│   ├── README.md                          # Architecture, theorem inventory, & trust boundary
│   ├── runtime/
│   │   ├── slvs1_krawczyk_abi.h           # Frozen S0 SLVS1 C11 ABI header (verbatim)
│   │   └── slvs2_trig_abi.h               # Additive SLVS2 v2 magic/version & trig opcodes 9..12
│   ├── Ref/
│   │   └── Slvs2.lean                     # Pure [P-Ref] 13-op Slvs2Dag, Slvs2Problem, & wire defs
│   ├── Spec/
│   │   ├── CRealMat.lean                  # CReal Cauchy completeness, Neumann, DOF, Banach box
│   │   ├── KrawczykMath.lean              # 9-op SlvsDag, algebraic slopes, KrawIv, Krawczyk
│   │   ├── CertifyBox.lean                # High-m parametric GD&T #certifyBox & Lipschitz sheet
│   │   ├── WireSlvs1.lean                 # Frozen SLVS1 wire decoders & certified witnesses
│   │   ├── Slvs2Wire.lean                 # Pure [P-Spec] 13-op Slvs2DagValIvOk/Slope & witnesses
│   │   └── Slvs2CheckSpecs.lean           # Pure [P-Spec] canonical 56-fn SLVS2 C0 specs & env
│   ├── Src/
│   │   ├── c0/slvs1_krawczyk_checker.h    # Frozen SLVS1 pure-GPR C0 checker (33 fns)
│   │   ├── KrawczykCheck.lean             # Frozen SLVS1 elaborated LeanQbe C0 IR
│   │   ├── c0/slvs2_krawczyk_checker.h    # Additive SLVS2 pure-GPR C0 checker (56 fns, 0 f64 IR)
│   │   └── Slvs2KrawczykCheck.lean        # Elaborated 56-fn SLVS2 LeanQbe C0 IR (0 f64/vec ops)
│   ├── Build/
│   │   ├── KrawczykCheck/Flat.lean        # Arch-free SLVS1 TFlatFn materialization (33 fns)
│   │   └── Slvs2Krawczyk/Flat.lean        # Arch-free SLVS2 TFlatFn materialization (56 fns)
│   ├── Proofs/
│   │   ├── Krawczyk*.lean                 # Frozen SLVS1 33-fn proofs, ModuleOk, QbeUnit, Bridge
│   │   ├── Slvs2TrigMath.lean             # cSin/cCos/cAsin/cAcos MVT, derivatives, & 2-pt slopes
│   │   ├── Slvs2BallTrigMath.lean         # 114-bit Machin pi/2, Taylor, & half-angle ball math
│   │   ├── Slvs2KrawczykMath.lean         # 13-op slope identity, Krawczyk, & #certifyBox proofs
│   │   ├── Slvs2Wire.lean                 # SLVS2 wire soundness + v1 backward-compat theorem
│   │   ├── Slvs2Bridge.lean               # Slvs2CheckBytesWitness -> CReal Krawczyk/#certifyBox
│   │   ├── Slvs2CheckHelpers.lean         # FrameCalc V2.10 Slvs2ScrMem (512 B tmp) & slice lemmas
│   │   ├── Slvs2CheckBaseReuseWp.lean     # 17 reused BRep/SLVS1 WPs via c0_kernel_rfl
│   │   ├── Slvs2CheckAbsF64Wp.lean        # slvs_ball_abs_hi_f64_bits WP (1 fn)
│   │   ├── Slvs2CheckTrigBaseWp.lean      # 8 trig ball helper WPs (pack, floor, abs_lt_one, ...)
│   │   ├── Slvs2CheckSinCosWp.lean        # 5 range-reduction & sin/cos Taylor WPs
│   │   ├── Slvs2CheckAtanAsinWp.lean      # 7 half-angle atan, asin, hull, & acos WPs
│   │   ├── Slvs2CheckValWp.lean           # 3 scratch sizing & v1/v2 DAG/var validation WPs
│   │   ├── Slvs2CheckEvalWp.lean          # 3 forward 13-op interval DAG eval WPs
│   │   ├── Slvs2CheckResGuardWp.lean      # 2 residual & GD&T guard check WPs
│   │   ├── Slvs2CheckAdWp.lean            # 4 forward-mode 13-op interval-slope AD WPs
│   │   ├── Slvs2CheckKrawWp.lean          # 4 Neumann & centered Krawczyk row WPs
│   │   ├── Slvs2CheckMainWp.lean          # 2 top-level header & entrypoint WPs
│   │   └── Slvs2CheckUnit.lean            # Closed 56-fn ModuleOk, QbeUnit, & NativeProc
│   └── test/
│       ├── test_slvs1_krawczyk.c          # Frozen SLVS1 C11 suite (27/27 vs x86-64 .o)
│       └── test_slvs2_krawczyk.c          # SLVS2 C11 ASan+UBSan suite (18/18 vs x86-64 .o)
├── Amd64/
│   ├── NativeSlvs1Krawczyk{,Soundness}.lean # SysV x86-64 SLVS1 byteSem (11,694 B, 33 fns)
│   ├── NativeSlvs2Krawczyk/{...}            # Sharded SysV x86-64 LinkedCert & ImageCheck
│   ├── NativeSlvs2Krawczyk.lean             # SysV x86-64 SLVS2 byteSem (16,343 B, 56 fns)
│   └── NativeSlvs2KrawczykSoundness.lean    # x86-64 byteSem -> 13-op CReal Krawczyk/#certifyBox
└── Arm64/
    ├── NativeSlvs1Krawczyk{,Soundness}.lean # AAPCS64 Arm64 SLVS1 byteSem (9,120 B, 33 fns)
    ├── NativeSlvs2Krawczyk/{...}            # Sharded AAPCS64 Arm64 LinkedCert & ImageCheck
    ├── NativeSlvs2Krawczyk.lean             # AAPCS64 Arm64 SLVS2 byteSem (13,724 B, 56 fns)
    └── NativeSlvs2KrawczykSoundness.lean    # Arm64 byteSem -> 13-op CReal Krawczyk/#certifyBox
```

Manifests & emitters:
- `scripts/manifests/slvs1_native.json` (`gen_native_sharded.py`, 67 sharded dual-arch files)
- `scripts/manifests/slvs2_native.json` (`gen_native_sharded.py`, 100 sharded dual-arch files)
- `scripts/EmitSlvs2Asm.lean` (emits zero-relocation SysV x86-64 `.S` directly from
  `Amd64.NativeSlvs2Krawczyk.slvs2KrawczykImg`)

---

## 2. Verified Theorem Inventory (`<= std3`, `0` Mathlib, `0` `sorry`)

Every `public theorem` across `Slvs/{Spec,Proofs}/**` and `{Amd64,Arm64}/NativeSlvs{1,2}Krawczyk*`
is `#assert_std3`-audited (`propext`, `Classical.choice`, `Quot.sound` only), with `0` Mathlib,
`0` Brouwer topology, `0` `maxHeartbeats` overrides, and `0` `sorry`:

| Layer | Headline Modules & Theorems | Verified Guarantee |
|---|---|---|
| **Constructive `CReal` Analysis & Linear Algebra** | `Spec/CRealMat.lean`: `cReal_cauchy_limit`, `neumann_invertible`, `mat_left_inv_imp_right_inv`, `neumann_factor_invertible`, `full_row_rank_and_dof`, `banach_contraction_box` | Bishop `RegSeq` Cauchy completeness on `CReal`, `VecC m`, `MatC m n`; `‖I - R·J‖_∞ < 1` implies two-sided invertibility of `R` and `J` and explicit linear bijection `VecC (n - m) ≃ ker(J_full)` (`DOF = n - m`); constructive Banach contraction on closed boxes. |
| **9-Op Algebraic & 13-Op Transcendental Krawczyk** | `Spec/KrawczykMath.lean`, `Spec/CertifyBox.lean`, `Proofs/Slvs2TrigMath.lean`, `Proofs/Slvs2BallTrigMath.lean`, `Proofs/Slvs2KrawczykMath.lean`: `cSin_mvt`, `cCos_mvt`, `cAsin_mvt`, `cAcos_mvt_inIv`, `slvs2Dag_slope_identity`, `slvs2CertifyBox_parametric_krawczyk`, `slvs2CertifyBox_root_sheet` | MVT 2-point interval slopes for all 13 ops (`CONST..SQUARE` + `SIN`, `COS`, `ASIN`, `ACOS`), strict `|x| < 1` domain guards for `ASIN`/`ACOS`, 114-bit Machin $\pi/2$ 3-part enclosure, 10-term alternating Leibniz Taylor bounds, 4-fold half-angle `atan` reduction, and uniform parametric `#certifyBox` root existence, uniqueness, regularity, exact `DOF = n - m`, and strict guard positivity across `[P]`. |
| **Backward Compatibility (`SLVS1` v1 in `SLVS2`)** | `Proofs/Slvs2Wire.lean`: `decodeSlvs1Bytes_to_decodeSlvs2Bytes`, `decodeSlvs2Words_valid_and_extract` | Every valid `SLVS1` v1 tape decodes identically under `SLVS2` with `isV2 = false` and `P2.toSlvs2Dag = Slvs2Dag.ofSlvsDag P1.toSlvsDag`, while v1 tapes smuggling opcodes `9..12` are rejected fail-closed with `SLVS1_ERR_BAD_WIRE`. |
| **Pure-GPR C0 WPs, `ModuleOk`, & `QbeUnit`** | `Proofs/KrawczykCheck*Wp.lean`, `Proofs/KrawczykCheckUnit.lean`, `Proofs/Slvs2Check*Wp.lean`, `Proofs/Slvs2CheckUnit.lean`, `Proofs/Slvs2Bridge.lean`: `slvs1KrawczykMod_ok`, `slvs2KrawczykMod_ok`, `slvs2KrawczykUnit`, `slvs2Krawczyk_callSpec`, `slvs2CheckBytesWitness_krawczyk_sound` | FrameCalc V2.10 WP proofs for all `33/33` `SLVS1` functions and all `56/56` `SLVS2` pure-GPR C0 functions (`0` `bv_omega`, `0` `sep_ac`, `0` exits, `0` externs, `0` rodata), closing `ModuleOk`, `QbeUnit`, `@[interp_realization]`, `NativeProc`, and the `CReal` soundness bridge. |
| **Closed Dual-Arch `byteSem` Realizations** | `{Amd64,Arm64}/NativeSlvs{1,2}Krawczyk{,Soundness}.lean`: `slvs{1,2}KrawczykReal`, `slvs{1,2}Krawczyk_{x64,arm64}_{spec,total_returns,residual_sound,krawczyk_sound}` | Host-free kernel-validated machine code on **both SysV x86-64 (`11,694` B `SLVS1`, `16,343` B `SLVS2`)** and **AAPCS64 Arm64 (`9,120` B `SLVS1`, `13,724` B `SLVS2`)**, `0` relocations: observed `Returns byteSem` with `rc = SLVS1_OK_KRAWCZYK` directly proves the full `CReal` Krawczyk + `#certifyBox` theorem! |

---

## 3. Dual-Arch Pure-GPR Architecture & Live Silicon Validation

`LeanQbe.T.Arm64.armLegalTarget` (`LegalTarget.aarch64`) is pure-GPR (`no vectors/floats`). Both
`slvs1_krawczyk_checker.h` (`33` fns, `160` B temp scratch) and `slvs2_krawczyk_checker.h` (`56`
fns, `512` B temp scratch) decode incoming IEEE-754 `double` bit patterns losslessly into pure-GPR
60-bit shared-exponent dyadic balls (`BrepFb64`, 128× tighter mantissa precision than 53-bit `f64`,
zero MXCSR, zero `f64` or vector IR ops, zero `malloc`, `<= 6` GPR args/fn) and encode
outward-rounded `double` report fields into `Slvs1CertOut`.

**Live Verified x86-64 Silicon Tests (`verified_slvs2_krawczyk_x64.o`: `16,343` B, `0` relocations):**
- Emitted directly from `Amd64.NativeSlvs2Krawczyk.slvs2KrawczykImg` via
  `lake env lean --run scripts/EmitSlvs2Asm.lean` (`6` exported verified symbols:
  `leanqbe_slvs2_check_krawczyk_iv64`, `leanqbe_slvs2_expected_bytes`,
  `leanqbe_slvs2_scratch_bytes`, `leanqbe_slvs2_ball_sin_cos`, `leanqbe_slvs2_ball_asin`,
  `leanqbe_slvs2_ball_acos`).
- **`test/test_slvs2_krawczyk.c` (`-DSLVS2_LINK_VERIFIED_OBJ`):** **18/18 PASS** at `-O3`
  (`126.14 us/check` on the verified x86-64 `.o` for a coupled `m = 3`, `n_nodes = 25` crank-slider
  using `cos`/`sin`/`acos`) AND **18/18 PASS** under `-Wall -Wextra -Werror -fsanitize=address,undefined`
  (`ASAN_OPTIONS=detect_leaks=1`), with **100% bit-for-bit parity** on all trig ball outputs,
  return codes, and 48-byte `Slvs1CertOut` structs across: quadrant & large-angle trig accuracy
  (width `< 1e-14`), coupled crank-slider (`DOF = 2`, `#certifyBox`), coupled four-bar using all 4
  trig ops (`SIN`, `COS`, `ASIN`, `ACOS`, `DOF = 4`, transmission-angle guard pass & reject),
  small-angle transcendental defect rejection, dead-center toggle fold singularity (`SLVS1_ERR_RANK`),
  strict `|x| < 1` `ASIN`/`ACOS` domain guards (boundary `±1`, `> 1`, straddling box), v1/v2 wire
  discipline, and 200-iteration microbenchmark.
- **`test/test_slvs1_krawczyk.c` (backward-compatible v1 regression against `verified_slvs2_krawczyk_x64.o`):**
  **27/27 PASS** at `-O3` AND **27/27 PASS** under `-Wall -Wextra -Werror -fsanitize=address,undefined`
  (`ASAN_OPTIONS=detect_leaks=1`) with 100% bit-for-bit parity on every algebraic v1 test case,
  adversarial IEEE-754 edge case (`NaN`/`±Inf`/`-0.0`/`2^-1074`), and `m = 8` `#certifyBox` test.

---

## 4. Trust Boundary & Explicit Non-Claims

1. **Tier-0 Formal Proof Trust Base (`<= std3`)**:
   - Lean 4 kernel + `LeanQbe.T` QBE/Kraken `Amd64` (`byteSem`) and `Arm64` (`byteSem`) semantics
     + `Flint.Ref.CReal` (`Init`-only, zero Mathlib, zero `sorry`, zero custom axioms, zero
     `@[extern]`/`@[implemented_by]`).
2. **Verified `byteSem` Checker vs. Unverified Tape Producer & Upstream Solver**:
   - `slvs{1,2}Krawczyk_{x64,arm64}_{krawczyk,residual}_sound` formally certifies the mathematical
     properties of the flat `SLVS1`/`SLVS2` DAG serialized in `inBs`.
   - Any upstream SolveSpace / Dune 3D C++/C11 constraint-to-DAG serializer (`pack_slvs*`) and
     `System::Solve()` integration hook is **unverified**: semantic translation fidelity from host
     CAD sketches into wire bytes is outside the checker's formal proof. Conversely, the upstream
     numerical solver's candidate `(x*, R)` is completely **untrusted** and checked fail-closed by
     the verified machine code.
3. **Caller ABI & Precondition Obligations**:
   - Callers of `slvs{1,2}_check_krawczyk_iv64` must satisfy `slvs{1,2}KrawczykDom`: pairwise-disjoint,
     non-overlapping `(in_buf, scr_buf, out_buf)` memory buffers with
     `in_len + scr_len + out_len ≤ 2^40` (and 8-byte alignment of `scr_buf` if compiling the C0
     header directly under host C11). `SLVS2` requires `slvs2_scratch_bytes` (`+352` B over `SLVS1`
     for the 512 B trig scratch workspace).
   - Direct callers of `slvs{1,2}_scratch_bytes` must validate header dimensions via
     `slvs{1,2}_expected_bytes` first (`n_vars ≤ 2048`, `m_eqs ≤ 2048`, `n_nodes ≤ 65536`) to
     avoid `u64` multiplication wrap.
4. **Host Silicon Test Execution**:
   - Executing the emitted x86-64 `.o` binary from C11 additionally relies on the assembler
     (`clang -c`), linker, and host x86-64 CPU faithfully executing the emitted bytes under the
     System V AMD64 ABI.
5. **Explicit Non-Claims**:
   - **Posterior certification, not global nonlinear convergence:** Nonlinear geometric constraint
     systems are non-convex and may admit multiple branches or fold singularities; `SLVS1`/`SLVS2`
     certify local existence, uniqueness, regularity, DOF, and parametric sheet persistence on the
     certified box `[Y]` (or `[Y] × [P]`), and fail closed when a candidate is inaccurate, singular,
     domain-invalid (`div 0`, `sqrt ≤ 0`, `|asin/acos| ≥ 1`), or too close to a fold.
   - **Lipschitz sheet continuity parameter slopes:** `slvs{1,2}KrawczykWitness_root_sheet` proves
     global Lipschitz continuity of the unique root sheet `p ↦ y*(p)` given a sound parameter-slope
     enclosure `paramSlopeIv` (`L_p`); the C0 checker certifies the active Jacobian slopes
     `J_y([Y], [P])` and universal existence/uniqueness/regularity/DOF/guards across `[P]` without
     yet computing `paramSlopeIv` on-device.
   - **Audit scope note:** All public `SLVS2` theorems carry in-file `#assert_std3` guards (0 custom
     axioms, 0 `sorry`). Three pre-existing frozen upstream `CReal` helper definitions
     (`Slvs.Spec.finSumC`, `Slvs.Spec.cPow`, `Flint.Proofs.CReal.pow`) are computable rather than
     `noncomputable`, which triggers `audit_axioms --strict-std3`'s isolated IR recompilation check
     on downstream `CReal` theorems; only `audit_axioms --strict-std3` `bad=0` headlines are
     registered in `scripts/headlines.d/numopt_slvs_native.txt`.
