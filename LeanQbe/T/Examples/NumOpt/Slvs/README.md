# Verified Nonlinear Constraint Certification (`LeanQbe.T.Examples.NumOpt.Slvs`)

Machine-checked **a posteriori Krawczyk root certification**, **Neumann-series rank & exact DOF**,
and **High-$m$ Parametric GD&T `#certifyBox` sheet-persistence** theory over Bishop constructive
Cauchy reals (`Flint.Ref.CReal`, `<= std3`, `0` Mathlib, `0` Brouwer topology, `0` `sorry`), paired
with the frozen `SLVS1` flat-tape algebraic DAG wire ABI for SolveSpace & Dune 3D constraint
systems $F(y; p) = 0$.

---

## 1. Architecture & Module Map

```text
LeanQbe/T/Examples/NumOpt/Slvs/
├── README.md                          # Architecture, theorem inventory, & trust boundary
└── Spec/
    ├── CRealMat.lean              # Constructive CReal Cauchy completeness, VecC/MatC l_inf,
    │                              # Neumann-series invertibility, DOF = n - m, Banach box
    ├── KrawczykMath.lean          # 9-op flat topological SlvsDag, algebraic slope identities,
    │                              # KrawIv/RatBall enclosures, krawczyk_existence_uniqueness_dof
    └── CertifyBox.lean            # High-m parametric GD&T #certifyBox & Lipschitz sheet
```

*(Wave 1b in progress under Subtask 3a-2: `Spec/WireSlvs1.lean`, `runtime/slvs1_krawczyk_abi.h`,
pure-GPR 60-bit dyadic ball C0 checker `Src/KrawczykCheck.lean`, FrameCalc V2.8 WP proofs, closed
`ModuleOk`/`QbeUnit`, `Proofs/KrawczykBridge.lean`, dual-arch `Amd64` + `Arm64` `Realization
byteSem`, and live x86-64 `.o` C11 ASan+UBSan test linkage.)*

---

## 2. Verified Mathematical Theorem Inventory (`<= std3`, `0` Mathlib, `0` `sorry`)

All theorems below are `#assert_std3`-audited (`propext`, `Classical.choice`, `Quot.sound` only),
with zero Mathlib and zero topological degree / Brouwer fixed-point dependencies:

| Module | Headline Theorems | Mathematical Guarantee |
|---|---|---|
| `Spec/CRealMat.lean` | `cReal_cauchy_limit`, `cReal_geom_cauchy_limit`, `vec_geom_cauchy_limit`, `mat_geom_cauchy_limit` | Constructive Bishop `RegSeq` Cauchy completeness on `CReal`, `VecC m`, and `MatC m n` under `‖·‖_∞`, with closed-interval stability and arithmetic continuity. |
| `Spec/CRealMat.lean` | `neumann_invertible`, `mat_left_inv_imp_right_inv`, `neumann_factor_invertible`, `full_row_rank_and_dof` | If `‖I - R · J‖_∞ ≤ κ < 1`, both `R` and `J` have two-sided inverses over `CReal`; full `m × n` Jacobian is surjective with an explicit linear bijection `VecC (n - m) ≃ ker(J_full)` (exact `DOF = n - m`). |
| `Spec/CRealMat.lean` | `banach_contraction_box` | Constructive Banach Fixed-Point Theorem on closed boxes `InBox yStar r ⊂ CReal^m` under `‖·‖_∞` via Cauchy iteration `T^k(yStar)`. |
| `Spec/KrawczykMath.lean` | `dag_slope_identity`, `dag_slope_diag_eq_deriv`, `dag_iv_eval_sound`, `dag_iv_strict_eval_sound`, `dag_iv_slope_sound` | Pure algebraic 2-point slope identities for all 9 `SLVS1` ops (`CONST`, `PARAM`, `ADD`, `SUB`, `MUL`, `DIV`, `NEG`, `SQRT`, `SQUARE`) and sound rational-interval / `RatBall` enclosure propagation on flat topological DAGs. |
| `Spec/KrawczykMath.lean` | `krawczyk_core`, `krawczyk_existence_uniqueness_dof` | Centered Krawczyk inclusion `K([Y]) ⊆ [Y]` + contraction `κ = ‖I - R · J_y([Y])‖_∞ < 1` certifies: (1) unique exact root `y_exact ∈ [Y]` solving `F(y_exact) = 0`, (2) `J_y(y)` two-sided invertible for every `y ∈ [Y]`, (3) `R` invertible, and (4) exact `DOF = n - m` everywhere in `[Y]`. |
| `Spec/CertifyBox.lean` | `certifyBox_parametric_krawczyk`, `certifyBox_root_lipschitz`, `param_sensitivity_of_dag_slopes`, `certifyBox_root_sheet` | High-$m$ Parametric GD&T `#certifyBox`: uniform Krawczyk + guard positivity `g_j([Y], [P]) > 0` certifies that for **every** parameter realization `p ∈ [P]` simultaneously, there exists a unique exact root `y*(p) ∈ [Y]` with nonsingular `J_y`, exact `DOF = n - m`, strict guard satisfaction `g_j(y*(p), p) > 0`, and global Lipschitz sheet continuity `‖y*(p₁) - y*(p₂)‖_∞ ≤ (‖R‖_∞ · L_p / (1 - κ)) · ‖p₁ - p₂‖_∞` (zero branch flips). |

---

## 3. Planned Dual-Arch Pure-GPR Checker Architecture (Subtask 3a-2)

`LeanQbe.T.Arm64.armLegalTarget` (`LegalTarget.aarch64`) is pure-GPR (`no vectors/floats`). To
support **both** SysV x86-64 (`Amd64`) and AAPCS64 (`Arm64`) `Realization byteSem` while keeping
the frozen `SLVS1` IEEE-754 `double` wire ABI **100% verbatim**, Subtask 3a-2 implements the C0
checker by decoding incoming IEEE-754 `double` bit patterns losslessly into pure-GPR 60-bit
shared-exponent dyadic balls (`BrepFb64`, 128× tighter mantissa precision than 53-bit `f64`, zero
MXCSR, zero `f64` IR ops) and encoding certified outward-rounded `double` report fields into
`Slvs1CertOut`.

---

## 4. Trust Boundary & Explicit Non-Claims

1. **Tier-0 Mathematical Proof Base (`Spec/{CRealMat,KrawczykMath,CertifyBox}.lean`)**:
   - Machine-checked solely by the Lean 4 kernel under `<= std3` (`propext`, `Classical.choice`,
     `Quot.sound`) over `Flint.Ref.CReal` (`Init`-only, zero Mathlib, zero `sorry`, zero axioms).
2. **Scope of Current Ship (Subtask 3a-1 vs. Subtask 3a-2)**:
   - **Shipped & closed in Subtask 3a-1:** The complete `CReal` mathematical foundation —
     `Spec/CRealMat.lean` (`1,969` LOC), `Spec/KrawczykMath.lean` (`1,181` LOC), and
     `Spec/CertifyBox.lean` (`573` LOC), all `<= std3`, `0` `sorry`, `0` Mathlib, `0` Brouwer
     topology.
   - **Not yet landed in Subtask 3a-1 (tracked in Subtask 3a-2):** The `SLVS1` wire codec, pure-GPR
     C0 checker, FrameCalc V2.8 WP proofs, closed `ModuleOk`/`QbeUnit`, the
     `Proofs/KrawczykBridge.lean` link from `slvs1_check_krawczyk_iv64` return code
     `SLVS1_OK_KRAWCZYK` to `krawczyk_existence_uniqueness_dof` / `certifyBox_parametric_krawczyk`,
     dual-arch `Amd64`/`Arm64` `Realization byteSem`, and the C11 ASan+UBSan test suite linked
     against the LeanQbe-emitted x86-64 `.o`.
3. **Explicit Non-Claims**:
   - **Algebraic opcodes only (Phase 1):** `SLVS1` v1 covers the 9 algebraic DAG ops
     (`CONST..SQUARE`); transcendental ops (`SIN`, `COS`, `ASIN`, `ACOS`) are deferred to Phase 2
     over `Flint/Arb`.
   - **Posterior certification, not global nonlinear convergence:** Nonlinear geometric constraint
     systems are non-convex and may admit multiple branches or fold singularities; `SLVS1`
     certifies local existence, uniqueness, regularity, DOF, and parametric sheet persistence on
     the certified box `[Y]` (or `[Y] × [P]`), and fails closed when a candidate is inaccurate,
     singular, domain-invalid, or too close to a fold.
