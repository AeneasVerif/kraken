# Clean-Room SolveSpace Regression Fixtures (`studio/fixtures/`)

Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Licensed under the Apache License, Version 2.0 (see repository root `LICENSE` and `../../LICENSE`).

## Provenance

Every fixture in this directory is an **original, clean-room synthetic parametric model**
authored from scratch for the LeanQbe Verified Exact B-Rep integration test suite and WebGL Studio.
**Zero** upstream SolveSpace `.slvs` test files or GPL-licensed assets were copied or derived.

To keep git history 100% pure UTF-8 ASCII, each fixture is stored as `*.slvs.txt` (without
SolveSpace's 3-byte binary magic header `\xb1\xb2\xb3`). `build_solvespace.sh` automatically
materializes `$BUILD_DIR/solvespace_src/studio/fixtures/*.slvs` by prepending `\xb1\xb2\xb3`
during out-of-tree staging.

## Fixtures

| File | Scenario | Expected Verified Kernel Behavior |
| :--- | :--- | :--- |
| `ss738_tangent_coplanar_boss.slvs.txt` | Coplanar/tangent cylindrical boss & rectangular block Boolean (modeled after issue `#738`) | `VERIFIED (CERT OK)` · `0` naked edges |
| `ss1091_countersink_block.slvs.txt` | Flush $90^\circ$ countersunk cone lathe + coaxial cylindrical bore on block (modeled after issue `#1091`) | `VERIFIED (CERT OK)` · `0` naked edges |
| `ss472_skew_hyperboloid.slvs.txt` | Off-plane skew-line revolution (one-sheeted hyperboloid) differenced against a box (modeled after issue `#472`) | `VERIFIED (CERT OK)` · `0` naked edges |
| `ss550_gear90_45deg.slvs.txt` | Cylindrical hub + $8\times 45^\circ$ `ROTATE` gear teeth + central bore cut (modeled after issue `#550`) | `VERIFIED (CERT OK)` · `0` naked edges |
| `r03_transcendental_helix.slvs.txt` | Constant-pitch `Group::Type::HELIX` (non-rational $\cos\theta,\sin\theta$ vs linear $z$ pitch) | Explicit `FAIL_CLOSED (TRANSCENDENTAL_HELIX)` (`[X]` badge, `runningBrep == null`, upstream fallback renders cleanly without corruption) |
