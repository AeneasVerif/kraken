# Verified Nonlinear Constraint Certification (`LeanQbe.T.Examples.NumOpt.Slvs`)

Machine-checked **a posteriori Krawczyk root certification**, **Neumann-series rank & exact DOF**,
and **High-$m$ Parametric GD&T `#certifyBox` sheet-persistence** theory over Bishop constructive
Cauchy reals (`Flint.Ref.CReal`, `<= std3`, `0` Mathlib, `0` Brouwer topology, `0` `sorry`), paired
with a closed **33-function pure-GPR dual-arch (`Amd64` + `Arm64` `Realization byteSem`)** verified
C0 verifier for the frozen `SLVS1` flat-tape algebraic DAG wire ABI targeting SolveSpace & Dune 3D
constraint systems $F(y; p) = 0$.

---

## 1. Architecture & Module Map

```text
LeanQbe/T/Examples/NumOpt/
├── Slvs/
│   ├── README.md                          # Architecture, theorem inventory, & trust boundary
│   ├── runtime/
│   │   └── slvs1_krawczyk_abi.h           # Frozen S0 SLVS1 C11 ABI header (verbatim)
│   ├── Spec/
│   │   ├── CRealMat.lean                  # CReal Cauchy completeness, Neumann, DOF, Banach box
│   │   ├── KrawczykMath.lean              # 9-op SlvsDag, algebraic slopes, KrawIv, Krawczyk
│   │   ├── CertifyBox.lean                # High-m parametric GD&T #certifyBox & Lipschitz sheet
│   │   └── WireSlvs1.lean                 # Frozen SLVS1 wire decoders & certified witnesses
│   ├── Src/
│   │   ├── c0/slvs1_krawczyk_checker.h    # Pure-GPR 60-bit BrepFb64 C0 checker (33 fns)
│   │   └── KrawczykCheck.lean             # Elaborated LeanQbe C0 IR (0 f64/vector IR ops)
│   ├── Build/KrawczykCheck/
│   │   └── Flat.lean                      # Arch-free TFlatFn materialization (33 fns)
│   ├── Proofs/
│   │   ├── KrawczykBridge.lean            # WireSlvs1 -> KrawczykMath / CertifyBox bridge
│   │   ├── KrawczykCheckBallMath.lean     # Extended pure-GPR ball math (inv, sqrt, abs_hi)
│   │   ├── KrawczykCheckSpecs.lean        # Canonical 33-fn specs, acyclicity, & wf
│   │   ├── KrawczykCheckHelpers.lean      # FrameCalc V2.8 Slvs1ScrMem & array helpers
│   │   ├── KrawczykCheckBallReuseWp.lean  # 9 reused BRep BrepFb64 WPs (c0_kernel_rfl)
│   │   ├── KrawczykCheckAbsF64Wp.lean     # slvs_ball_abs_hi_f64_bits WP (1 fn)
│   │   ├── KrawczykCheckBallWp.lean       # 7 extended pure-GPR ball WPs (inv, sqrt, ...)
│   │   ├── KrawczykCheckValWp.lean        # Wire sizing & DAG/var validation WPs (4 fns)
│   │   ├── KrawczykCheckEvalWp.lean       # Forward interval DAG eval WPs (2 fns)
│   │   ├── KrawczykCheckResGuardWp.lean   # Residual & GD&T guard check WPs (2 fns)
│   │   ├── KrawczykCheckAdWp.lean         # Forward-mode interval-slope AD WPs (3 fns)
│   │   ├── KrawczykCheckKrawWp.lean       # Neumann & centered Krawczyk row WPs (4 fns)
│   │   ├── KrawczykCheckMainWp.lean       # Top-level slvs1_check_krawczyk_iv64 WP (1 fn)
│   │   └── KrawczykCheckUnit.lean         # Closed 33-fn ModuleOk, QbeUnit, & NativeProc
│   └── test/
│       └── test_slvs1_krawczyk.c          # C11 ASan+UBSan+LSan suite (21/21 vs x86-64 .o)
├── Amd64/
│   ├── NativeSlvs1Krawczyk/{...}          # Sharded SysV x86-64 LinkedCert & ImageCheck
│   ├── NativeSlvs1Krawczyk.lean           # SysV x86-64 Realization byteSem (11,694 B)
│   └── NativeSlvs1KrawczykSoundness.lean  # x86-64 byteSem -> CReal Krawczyk/#certifyBox
└── Arm64/
    ├── NativeSlvs1Krawczyk/{...}          # Sharded AAPCS64 Arm64 LinkedCert & ImageCheck
    ├── NativeSlvs1Krawczyk.lean           # AAPCS64 Arm64 Realization byteSem (9,120 B)
    └── NativeSlvs1KrawczykSoundness.lean  # Arm64 byteSem -> CReal Krawczyk/#certifyBox
```

Manifest: `scripts/manifests/slvs1_native.json` (`gen_native_sharded.py`, 67 sharded dual-arch
files).

---

## 2. Verified Theorem Inventory (`<= std3`, `0` Mathlib, `0` `sorry`)

Every `public theorem` across `Slvs/Spec/**`, `Slvs/Proofs/**`, and
`{Amd64,Arm64}/NativeSlvs1Krawczyk*` is `#assert_std3`-audited (`propext`, `Classical.choice`,
`Quot.sound` only), with `0` Mathlib, `0` Brouwer topology, and `0` `sorry`:

| Layer | Headline Modules & Theorems | Verified Guarantee |
|---|---|---|
| **Constructive `CReal` Analysis & Linear Algebra** | `Spec/CRealMat.lean`: `cReal_cauchy_limit`, `neumann_invertible`, `mat_left_inv_imp_right_inv`, `neumann_factor_invertible`, `full_row_rank_and_dof`, `banach_contraction_box` | Bishop `RegSeq` Cauchy completeness on `CReal`, `VecC m`, `MatC m n`; `‖I - R·J‖_∞ < 1` implies two-sided invertibility of `R` and `J` and explicit linear bijection `VecC (n - m) ≃ ker(J_full)` (`DOF = n - m`); constructive Banach contraction on closed boxes. |
| **9-Op Flat DAG Algebraic Slopes & Krawczyk** | `Spec/KrawczykMath.lean`: `dag_slope_identity`, `dag_iv_eval_sound`, `dag_iv_slope_sound`, `krawczyk_core`, `krawczyk_existence_uniqueness_dof` | Pure algebraic 2-point slopes for all 9 ops (`CONST..SQUARE`); centered Krawczyk `K([Y]) ⊆ [Y]` + `κ < 1` certifies unique exact root `y_exact ∈ [Y]`, uniform nonsingularity of `J_y(y)`, and exact `DOF = n - m`. |
| **High-$m$ Parametric GD&T `#certifyBox`** | `Spec/CertifyBox.lean`: `certifyBox_parametric_krawczyk`, `certifyBox_root_lipschitz`, `param_sensitivity_of_dag_slopes`, `certifyBox_root_sheet` | Uniform Krawczyk + guard positivity `g_j([Y], [P]) > 0` certifies simultaneously for **every** `p ∈ [P]` a unique exact root `y*(p) ∈ [Y]`, uniform nonsingularity, exact `DOF = n - m`, strict guard feasibility `g_j(y*(p), p) > 0`, and global Lipschitz sheet continuity (zero branch flips). |
| **Pure-GPR C0 WP, `ModuleOk`, & `QbeUnit`** | `Proofs/KrawczykCheck*Wp.lean`, `Proofs/KrawczykCheckUnit.lean`, `Proofs/KrawczykBridge.lean`: `slvs1KrawczykMod_ok`, `slvs1KrawczykUnit`, `slvs1Krawczyk_callSpec`, `slvs1CheckBytesWitness_krawczyk_sound` | FrameCalc V2.8 WP proofs for all `33/33` pure-GPR C0 functions (`0` `bv_omega`, `0` `sep_ac`, `0` exits, `0` externs, `0` rodata), closing `ModuleOk`, `QbeUnit`, `@[interp_realization]`, `NativeProc`, and `CReal` soundness bridge. |
| **Closed Dual-Arch `byteSem` Realizations** | `Amd64/NativeSlvs1Krawczyk{,Soundness}.lean`, `Arm64/NativeSlvs1Krawczyk{,Soundness}.lean`: `slvs1KrawczykReal`, `slvs1Krawczyk_{x64,arm64}_{spec,total_returns,residual_sound,krawczyk_sound}` | Host-free kernel-validated machine code on **both SysV x86-64 (`11,694` bytes)** and **AAPCS64 Arm64 (`9,120` bytes)** exporting `slvs1_expected_bytes`, `slvs1_scratch_bytes`, and `slvs1_check_krawczyk_iv64`: observed `Returns byteSem` with `rc = SLVS1_OK_KRAWCZYK` directly proves the full `CReal` Krawczyk + `#certifyBox` theorem! |

---

## 3. Dual-Arch Pure-GPR Architecture & Live Silicon Validation

`LeanQbe.T.Arm64.armLegalTarget` (`LegalTarget.aarch64`) is pure-GPR (`no vectors/floats`). To
close **both** SysV x86-64 (`Amd64`) and AAPCS64 (`Arm64`) `Realization byteSem` while keeping the
frozen `SLVS1` IEEE-754 `double` wire ABI (`runtime/slvs1_krawczyk_abi.h`) **100% verbatim**,
`Src/c0/slvs1_krawczyk_checker.h` decodes incoming IEEE-754 `double` bit patterns losslessly into
pure-GPR 60-bit shared-exponent dyadic balls (`BrepFb64`, 128× tighter mantissa precision than
53-bit `f64`, zero MXCSR, zero `f64` or vector IR ops) and encodes outward-rounded `double` report
fields into `Slvs1CertOut`.

**Live Verified x86-64 Silicon Test (`test/test_slvs1_krawczyk.c`):**
- Linked directly against the kernel-verified `11,694`-byte SysV x86-64 `.o` emitted from
  `Amd64.NativeSlvs1Krawczyk.slvs1KrawczykImg` (`-DSLVS1_LINK_VERIFIED_OBJ -std=c11 -O2 -g -Wall
  -Wextra -Werror -fsanitize=address,undefined`, `ASAN_OPTIONS=detect_leaks=1`).
- **21/21 PASS** with **100% bit-for-bit parity** on return code and all 48 bytes of
  `Slvs1CertOut`, covering: circle-circle residual & full Krawczyk (`DOF = 0`), underdetermined
  linkage (`DOF = 2`), 3D all-9-opcodes sketch, tangent-circle singular rejection
  (`SLVS1_ERR_RANK`), Krawczyk box failure (`SLVS1_ERR_KRAWCZYK`), residual failure
  (`SLVS1_ERR_RESIDUAL`), `DIV 0` / `SQRT < 0` / `SQRT(0)` AD fail-closed (`SLVS1_ERR_DOMAIN`),
  malformed wire / cycle / duplicate `free_idx` / `out_len < 48` (`SLVS1_ERR_BAD_WIRE`), scratch
  undersize (`SLVS1_ERR_SCRATCH`), `m = 8` `#certifyBox` parametric GD&T box + guards passing &
  failing (`DOF = 4`), the upstream SolveSpace `Expr::FoldConstants` (`Tol = 0.001`) soundness
  regression test, and adversarial wire/IEEE-754 edge cases (`NaN`/`±Inf` in all payload fields,
  truncated/oversized tapes, `NULL` buffer pointers, malformed headers, `-0.0`/subnormal doubles,
  and combined `flags = 3` residual + GD&T guards).

---

## 4. Trust Boundary & Explicit Non-Claims

1. **Tier-0 Formal Proof Trust Base (`<= std3`)**:
   - Lean 4 kernel + `LeanQbe.T` QBE/Kraken `Amd64` (`byteSem`) and `Arm64` (`byteSem`) semantics
     + `Flint.Ref.CReal` (`Init`-only, zero Mathlib, zero `sorry`, zero custom axioms, zero
     `@[extern]`/`@[implemented_by]`).
2. **Verified `byteSem` Checker vs. Unverified Tape Producer & Upstream Solver**:
   - `slvs1Krawczyk_{x64,arm64}_{krawczyk,residual}_sound` formally certifies the mathematical
     properties of the flat `SLVS1` DAG serialized in `inBs` (`decodeSlvs1Bytes inBs = some P`).
   - Any upstream SolveSpace / Dune 3D C++/C11 constraint-to-DAG serializer (`pack_slvs1`) is
     **unverified**: semantic translation fidelity from host CAD sketches into `SLVS1` bytes is
     outside the checker's formal proof. Conversely, the upstream numerical solver's candidate
     `(x*, R)` is completely **untrusted** and checked fail-closed by the verified machine code.
3. **Caller ABI & Precondition Obligations**:
   - Callers of `slvs1_check_krawczyk_iv64` must satisfy `slvs1KrawczykDom`: pairwise-disjoint,
     non-overlapping `(in_buf, scr_buf, out_buf)` memory buffers with
     `in_len + scr_len + out_len ≤ 2^40` (and 8-byte alignment of `scr_buf` if compiling
     `slvs1_krawczyk_checker.h` directly under host C11).
   - Direct callers of the exported helper `slvs1_scratch_bytes` must validate header dimensions
     via `slvs1_expected_bytes` first (`n_vars ≤ 2048`, `m_eqs ≤ 2048`, `n_nodes ≤ 65536`) to
     satisfy `slvs1ScratchBytesSpec` and avoid `u64` multiplication wrap.
4. **Host Silicon Test Execution**:
   - Executing the emitted x86-64 `.o` binary from C11 (`test_slvs1_krawczyk.c`) additionally relies
     on the assembler (`gcc -c`), linker, and host x86-64 CPU faithfully executing the emitted
     bytes under the System V AMD64 ABI.
5. **Explicit Non-Claims**:
   - **Algebraic opcodes only (Phase 1):** `SLVS1` v1 covers the 9 algebraic DAG ops
     (`CONST..SQUARE`); transcendental ops (`SIN`, `COS`, `ASIN`, `ACOS`) are deferred to Phase 2
     over `Flint/Arb`.
   - **Posterior certification, not global nonlinear convergence:** Nonlinear geometric constraint
     systems are non-convex and may admit multiple branches or fold singularities; `SLVS1`
     certifies local existence, uniqueness, regularity, DOF, and parametric sheet persistence on
     the certified box `[Y]` (or `[Y] × [P]`), and fails closed when a candidate is inaccurate,
     singular, domain-invalid, or too close to a fold.
   - **Lipschitz sheet continuity parameter slopes:** `slvs1KrawczykWitness_root_sheet` proves
     global Lipschitz continuity of the unique root sheet `p ↦ y*(p)` given a sound parameter-slope
     enclosure `paramSlopeIv` (`L_p`); the Phase 1 C0 checker certifies the active Jacobian slopes
     `J_y([Y], [P])` and universal existence/uniqueness/regularity/DOF/guards across `[P]` without
     yet computing `paramSlopeIv` on-device.
