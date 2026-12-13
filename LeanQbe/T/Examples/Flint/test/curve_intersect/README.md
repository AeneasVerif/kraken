# Verified FLINT 3 Exact Curve-Intersection & Parametric CGS / CAD Demo

Exact 2D algebraic curve-curve intersection (`cci`, inspired by
`JDLamkin/Curve-Intersect`) and parametric computational algebraic geometry
(**Comprehensive Gröbner Systems** and **Exact 1D Real Bifurcation CAD**)
built directly on LeanQbe's verified FLINT 3 / Arb / QQbar / `fmpz_mpoly` C0 stack.

## Architecture

- [`flint_cci.h`](flint_cci.h): Public C11 API and types for bivariate
  polynomials in $\mathbb{Z}[x][y]$, exact intersections (`cci_result_t`),
  parametric polynomials in $\mathbb{Z}[a_1, \dots, a_k][y, x]$, CGS strata
  (`cgs_system_t`), and real bifurcation cells (`cgs_cad_result_t`).
- [`flint_cci_core.c`](flint_cci_core.c):
  - Exact Collins/Cohen Algorithm 3.3.1 Subresultant PRS (`cci_biv_subresultant`)
    producing $\operatorname{Res}_y(f, g)$, bivariate $\gcd(f, g)$, and the
    exact linear subresultant $S_1(x, y) = s_1(x) y + t_1(x)$.
  - Zero-degree-blowup pairing via the Subresultant Specialization Theorem,
    exact derivative root multiplicity over generic shears $u = x + k y$,
    Yun squarefree-layer root isolation, rational-factor deflation, and exact
    `BigRat` bisection tightening for stalled near-double roots.
  - Parametric & cubic Bézier intersection (`cci_intersect_parametric`) with
    optional $[0, 1]^2$ domain certification and Desmos export (`cci_print_desmos`).
- [`flint_cgs.c`](flint_cgs.c):
  - Fraction-free parametric Buchberger branch-and-split **Comprehensive
    Gröbner System** engine (`cgs_compute`) over $\mathbb{Q}[a][x, y]$ and
    $\mathbb{Q}[a, b][x, y]$, partitioning parameter space into disjoint
    constructible strata $(E_k, N_k)$ with auto-reduced lex Gröbner bases and
    Dickson dimension classification (`dim in {-1, 0, 1}`).
  - **Exact 1D Real Bifurcation & Cylindrical Cell Decomposition**
    (`cgs_real_bifurcation_cad`), isolating all critical bifurcation parameters
    $a_1 < \dots < a_r \in \overline{\mathbb{Q}} \cap \mathbb{R}$ (including
    **irrational algebraic bifurcations** solved and Jacobian-certified directly
    in `qqbar_t`) and sampling exact rational points in every open cell.
- [`demo_main.c`](demo_main.c): 10-scenario exact verification suite, expression
  parser CLI (`--cci`, `--cgs1`, `--desmos`), and JSON exporter (`--json`).
- [`run_curve_intersect_demo.py`](run_curve_intersect_demo.py): Extracts the
  verified FLINT C0 stack from `LeanQbe/T/Examples/Flint/Src/*.lean`, builds
  and verifies under strict C11 GCC `-O2 -Wall -Wextra -Werror -Wpedantic` with
  UBSan+ASan+LSan, and benchmarks LeanQbe-emitted native x86-64 (`369` fns)
  against GCC `-O3`.

## Usage

```bash
# Run all 10 scenarios under GCC -O2 + UBSan + ASan + LSan with detailed math & Desmos output
python3 -B LeanQbe/T/Examples/Flint/test/curve_intersect/run_curve_intersect_demo.py --verbose --desmos

# Benchmark LeanQbe native x86-64 (369 FLINT/Arb/QQbar/FmpzMpoly fns) vs GCC -O3
python3 -B LeanQbe/T/Examples/Flint/test/curve_intersect/run_curve_intersect_demo.py --leanqbe --runs 3

# Intersect arbitrary bivariate integer curves with Desmos output
python3 -B LeanQbe/T/Examples/Flint/test/curve_intersect/run_curve_intersect_demo.py \
  --cci "y^2 - x^3" "x^2 - x + y^2" --desmos

# Compute 1-parameter CGS + Exact Real Bifurcation CAD (including irrational bifurcations)
python3 -B LeanQbe/T/Examples/Flint/test/curve_intersect/run_curve_intersect_demo.py \
  --cgs1 "y - x^2" "(x - 1)^2 + y^2 - a"
```
