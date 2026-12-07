# Feasibility Note: Promoting `418`-Fn `KissatFidelity` to Closed `byteSem` (`AsmV2` `stepB`)

**Baseline commit:** `37596ed12` (post P0-1+P0-5 Kissat cleanup: `454 → 418` fns, `299` `SegChunks` per ISA)
**Scope:** Exact technical blockers, module/LOC footprint, and build-time / RAM estimates for lifting `KissatFidelity` (`kissat_solve_bytes`) from Kraken assembly directives (`step1 Host.exe`) to host-free machine-byte realizations (`Realization byteSem`, `stepB`/`ByteSteps`, `abiClean`), plus the empirically confirmed `37596ed12` blockers for `Cec` / `CecFrontDoor` `Claims/{X64,Arm64}/ByteSemCec.lean`.

---

## 1. Executive Summary

Promoting `418`-fn `KissatFidelity` onto closed host-free `byteSem` (`Amd64.Native.byteSem` over `292` verbatim Intel XED blocks and `Arm64.Native.byteSem` over `148` official Arm `ISA_A64_xml` rows) is **architecturally ready with zero ISA or ABI-model gaps**, because:

1. **Zero C0/QBE wrapper needed:** `kissat_solve_bytes(cnf_ptr, cnf_len, work_ptr, work_len, fuel) -> rc` takes 5 `i64` arguments. `LeanQbe.T.Native.NativeArg` already provides `.imm (v : UInt64)` (`LeanQbe/T/Native/Spec.lean:51`), so `kissatAbi (workCap : Nat) (fuel : UInt64)` maps directly to `#[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0, .imm fuel]` with scratch `#[workCap]`.
2. **Zero missing x86-64/Arm64 `AsmV2` instructions for Kissat:** Although Compiler C1 `CopyWiden` (`71c922f60`) enables SSE2 `movups` (`Instruction.avx _ .w128 (.movups ...)`) on `u64` copy loops for `x64LegalTarget` while `LeanQbe/T/Amd64/AsmV2/Codec.lean:712` currently rejects `.avx` instructions, all `41/41` `LeanQbe/T/Examples/Kissat/Build/Oracle/Amd64/*.lean` oracle files (generated after `71c922f60`) have `_vregs : Array x64Isa.VReg := #[]`. Kissat's `11` widened loops are strictly `u32 → i64` scalar widenings, and Arm64 `LDP`/`STP` is already encoded and proved in `LeanQbe/T/Arm64/AsmV2/{ArmXmlSpec,Encode,Sound}.lean` and `LeanQbe/T/Arm64/Native/{AbiClean,ByteSemDecode}.lean`.
3. **Direct sharding precedent:** Prior to `37596ed12`, `NativeCec` already realized all `454` Kissat functions inside `LeanQbe/T/Amd64/Examples/NativeCec.lean` (`49/54` shards were Kissat) and `LeanQbe/T/Arm64/Examples/NativeCec.lean` (`45/50` shards were Kissat) using `Amd64.AsmV2.ImageCheck` and `Arm64.AsmV2.ImageCheck`.
4. **Stack bounds already fit comfortably:** `fullCert.bound "kissat_solve_bytes"` is `1,816 B` (X64) / `1,600 B` (Arm64), well below `maxNativeStack = 32,768 B` (`2048 B` ceiling in `Full.fullCert`).

**What blocks immediate landing today (`37596ed12`):**

- **Pre-existing oracle drift on `37596ed12`:** `5ecd798af` (P0-1+P0-5) did not include `fa46bd863` (Compiler CMP-5 `ZeroPeelAffine`, modifying `LeanQbe/T/ZeroPeel.lean` on `6` Kissat/Kitten loops), so `LeanQbe/T/Examples/Kissat/Build/Amd64/Kitten/KittenInit.lean:25` currently fails `fn_cert!: kitten_init: let: op` on `37596ed12`. Downstream `Bitblast`, `Cec`, `CecFrontDoor`, and `Arisca` oracles also fail `jump: pre/entry` (Section 5).
- **Shard generation & build budget:** Realizing `418`-fn Kissat down to `Nat`-literal `CodeImage` requires `~42–45` X64 and `~38–42` Arm64 `ImageCheck` shards (`~83` files, `~4.8k–5.2k` LOC, ~90% auto-generable) and a warmed `Kissat.Build.{Amd64,Arm64}.Full` cache.

---

## 2. Exact Blockers & Engineering Work Items for `KissatFidelity` `byteSem`

### 2.1 Prerequisite: Refresh `Kissat.Build.{Amd64,Arm64}.Full` Oracles & Cache

- Re-run `python3 scripts/regen_all_certs.py --stage kissat` on post-`fa46bd863` HEAD so all `41` subsystems / `299` `SegChunks` per arch compile cleanly against `ZeroPeelAffine`.
- Warm `LAKE_CACHE_DIR` (`scripts/warm_main_cache.sh`) for `LeanQbe.T.Examples.Kissat.Build.{Amd64,Arm64}.Full`.

### 2.2 Arch-Free `NativeProc` Packaging (`LeanQbe/T/Examples/Native/KissatProc.lean`)

Does not yet exist. Needs:

- `kissatUnit : QbeUnit` over `mod := Full.inlMod` (`kissatModule.inlinePlan fullPlan`), `env := fullEnv`, `modOk := Module.inlinePlan_ok fullPlan full_moduleOk` (`0` externs, `0` exits, `418` fns).
- `kissatAbi (workCap : Nat) (fuel : UInt64) : NativeAbi`:
  `NativeAbi.ofArgs #[.ptr 0, .len 0, .scratchPtr 0, .scratchLen 0, .imm fuel] #[workCap]`.
- `kissatDom (workCap : Nat) (fuel : UInt64) : NativeDom := nativeArenaDom (kissatAbi workCap fuel) maxNativeArenaBytes`.
- `kissatPost : NativePost` (dual SAT+UNSAT):
  `(obs.rc = 0#64 ∨ obs.rc = 10#64 ∨ obs.rc = 20#64) ∧ (obs.rc = 20#64 → (h : 0 < ins.size) → ∃ cnf, parseDimacs ins[0] = some cnf ∧ cnf.Unsat) ∧ (obs.rc = 10#64 → (h : 0 < ins.size) → ∃ cnf α, parseDimacs ins[0] = some cnf ∧ cnf.Sat α)`.
- `kissat_callSpec`: `QbeCallSpec` proved directly from `fullEnv_solve_bytes_dual_of` and `solveBytesDualSpec` (~90 LOC, mirroring `LeanQbe/T/Examples/Native/AriscaCheck.lean:72-128` and `LeanQbe/T/Examples/Native/CecProc.lean:123-180`).
- `kissatProc`, `kissatProc_consistent`, `kissatProc_exists_returns`, and domain helpers for `nvM6UnsatBytes`, `phpBytes`, `cdclBytes`, `satBytes`.
- **Estimated size:** `1` file, `~220–260` LOC, `< 5 s` build time.

### 2.3 Sharded `AsmV2.ImageCheck` Realization (`Amd64` & `Arm64`)

Both architectures assemble `Full.fullCert.code` (`418` fns, `~365–375 KB` X64 / `~330–340 KB` Arm64 unaligned `.text` after `-36` fns from the `454`-fn `400.6 KB` / `363.2 KB` baseline) using the 3-pass `ImageCheckElab` pipeline (`≤ 2,800` directives/shard to stay comfortably within Lean kernel heartbeat and RSS budgets):

| Component | X64 (`Amd64/Examples/NativeKissat*`) | Arm64 (`Arm64/Examples/NativeKissat*`) | Notes |
| :--- | :---: | :---: | :--- |
| `Chunks.lean` | `1` file (`~100–420` LOC) | `1` file (`~110–430` LOC) | Partition `299` `Full.allSegChunks` into `ds0..ds(N-1)` + `kissatCode_eq_flatten` (+ `kissatCode_unique` on Arm64) |
| `Sketch*.lean` | `7` files (`~30` LOC ea.) | `7` files (`~30` LOC ea.) | Pass-1 `x64_sketch_shard` / `arm64_meta_shard` (`~6–7` shards/file) |
| `Meta.lean` | `1` file (`~45` LOC) | `1` file (`~45` LOC) | `x64_img_meta` (`deferSorted`) / `arm64_img_meta` (`allowDup`), `exports ["kissat_solve_bytes"]` |
| `Sort0..3.lean` | `4` files (`~26` LOC ea.) | — | X64-only `x64_sorted_shard` (`4`-way label-table sort) |
| `Enc*.lean` | `14` files (`~30` LOC ea.) | `13` files (`~30` LOC ea.) | Pass-2 `x64_encode_shard` / `arm64_encode_shard` (`~3–4` shards/file) |
| `Lit.lean` | `1` file (`~75` LOC) | `1` file (`~60` LOC) | `x64_chain_sorted` + `x64_img_lit` / `arm64_img_lit` (`Nat`-literal `CodeImage`) |
| `Check*.lean` | `14` files (`~48` LOC ea.) | `13` files (`~48` LOC ea.) | Pass-3 `x64_check_shard` / `arm64_walk_shard` + `abiClean` + `noBareRelLabelProg` / `noLitAddrProg` (`t_kernel_rfl`) |
| Top-level `NativeKissat.lean` | `1` file (`~450–550` LOC) | `1` file (`~450–550` LOC) | `x64_chain_image` / `arm64_chain_image`, `realizeLinked`, `spec`, `consistent`, `exists_returns`, concrete `ByteSteps` `Returns` witnesses |
| **Subtotal** | **~43 files, ~2,200–2,400 LOC** | **~37 files, ~2,000–2,200 LOC** | **~80 files, ~4,200–4,600 LOC** (compare `NativeCec`: `48+44 = 92` files, `5,190` LOC) |

**Critical design improvement (avoiding `NativeCec/Chunks.lean` drift):**
`LeanQbe/T/{Amd64,Arm64}/Examples/NativeCec/Chunks.lean` hardcoded `152` / `140` subsystem `.cert` names manually, so P0-1+P0-5 (`299` `SegChunks`) broke `37` deleted names and omitted `205` new ones. For `NativeKissat`, either:
- Slice `Full.allSegChunks` directly by index ranges (`Full.allSegChunks.drop k |>.take n`) with an index-partition lemma (`~80` LOC, zero hardcoded subsystem names), **and/or**
- Generate the shard directory mechanically from a small stage in `scripts/regen_all_certs.py` (measuring exact directive counts per `SegChunks` so shard boundaries stay `≤ 2,800` directives automatically across refactors).

### 2.4 Host-Parametric NV Lift for `ByteSteps` `Returns` Witnesses

- `run_unsat` already has a host-parametric entry theorem `CertParamCommon.run_unsat_of_fnspec` (`LeanQbe/T/Examples/Kissat/Build/Common/CertParamCommon.lean:248`).
- `run_unsat_php`, `run_unsat_cdcl`, and `run_sat` in `LeanQbe/T/Examples/Kissat/Build/Common/FidelityNvCommon.lean:52-165` currently pin `cert.host` via `cert.eventually_ret1_sep_i64_inlinePlan`.
- Lifting them onto `kissatImg.hostOf 0x400000` (then `x64V2_returns_of_eventually` / `arm64V2_returns_of_eventually` → `returns_byteSem_of_pinned`) requires a `~30`-LOC host-parametric generalization `kissat_nv_run_of_host` in `FidelityNvCommon.lean` (identical pattern to `CecCertCommon.cec_check_bytes_nv_accept_of_host`), plus `~70` LOC per concrete witness in `NativeKissat.lean` to construct `X64ConformingCall`/`Arm64ConformingCall` (`~280` LOC per arch for all 4 witnesses, or `~140` LOC for `run_unsat` + `run_sat` minimal dual-verdict pair).

### 2.5 Audit Modules (`Claims/{X64,Arm64}/ByteSemKissat.lean`) & Wiring

- `2` self-contained `≤ 400`-line audit modules (`~180–220` LOC each, 1-to-1 X64/Arm64 parity, `section KeyDefinitions`, inline `#guard_msgs in #print axioms`, `0` `ModuleOk`/`LinkedCert` binders, `0` `MainHints`/`Spill` imports for `[H1]` cleanliness).
- Wiring: `LeanQbeClaimsX64.lean`, `LeanQbeClaimsArm64.lean`, `scripts/headlines.d/claims/{x64,arm64}/ByteSemKissat.txt`, `scripts/check_claims_parity.py`, `docs/claims.d/kissat_fidelity.json`, and `<!-- count:claims_modules -->` in `LeanQbe-README.md`.

### 2.6 Non-Blocker Caveat: `loopAlign = false` vs `obj-certified` (`loopAlign = true`)

`x64_chain_image` and `arm64_chain_image` currently certify unaligned (`loopAlign = false`) code images, matching `fid_{x64,arm64}_obj_sound` (`LeanQbe/T/{Amd64,Arm64}/KissatFidelityObj.lean`). The flagship Suite A benchmark binary uses `--emit obj-certified` with `loopAlign = true` (`fid_{x64,arm64}_obj_sound_aligned`, `DirsNopPadded`). Extending `byteSem` to `loopAlign = true` is a follow-up (`~150–250` LOC) requiring `realizeLinked` to accept `DirsNopPadded fullCert.code dirsAligned` (or `NOP`-preserving `FnSpec` transport across `DirsNopPadded`).

---

## 3. Total Effort, LOC & Build-Time / RAM Budget

| Phase | Files | Est. LOC | Build Time (`-j 2 -m 14G`, warm `Full` cache) | Peak RSS / Worker |
| :--- | :---: | :---: | :---: | :---: |
| `KissatProc.lean` (arch-free `QbeUnit`/`NativeProc`) | `1` | `~240` | `~5 s` | `< 1.5 GiB` |
| `FidelityNvCommon.lean` (`_of_host` helper) | `0` (edit) | `~35` | `~15 s` | `< 2 GiB` |
| X64 `NativeKissat` (`~44` shards + `NativeKissat.lean`) | `~43` | `~2,300` | `~10–16 min` (`~6–10 s`/Enc, `~12–20 s`/Check) | `~3–5 GiB` |
| Arm64 `NativeKissat` (`~40` shards + `NativeKissat.lean`) | `~37` | `~2,100` | `~9–14 min` (`~5–9 s`/Enc, `~10–18 s`/Check) | `~3–5 GiB` |
| `Claims/{X64,Arm64}/ByteSemKissat.lean` + wiring | `2` (+meta) | `~400` | `~20 s` | `< 2 GiB` |
| **Total (warm `Full` cache)** | **~83** | **~5,075** | **~20–31 min** (`~8–12 min` at `-j 6`) | **≤ 10 GiB @ `-j 2`** |

**Cold-cache warning:** If `Kissat.Build.{Amd64,Arm64}.Full` (`299 × 2 = 598` `SegChunks`) is NOT warmed in `LAKE_CACHE_DIR`, empirical timing on `37596ed12` at `-j 2 -m 14G` showed `Float64` (`7` `SegChunks`) alone took `4m41s` and `Internal.KissatZeroTablesPart1` (`1` heavy fn) took `59s`. A cold `-j 2` build of all `598` Kissat `SegChunks` takes **`~60–120+ min`** before `NativeKissat` even starts, exceeding a `1200 s` timeout by `3–6×`. Always run `scripts/warm_main_cache.sh` (or Tier-1 higher `-j`) before building `NativeKissat` or `NativeCec`.

---

## 4. Confirmed `37596ed12` Blockers for `Cec` / `CecFrontDoor` (`ByteSemCec`)

During W3-BYTESEM-CEC investigation on `37596ed12` (with `LeanQbe/T/Arm64/*` read-only and `-j 2 -m 14G -t 1200`), five concrete blockers prevented promoting `LeanQbe/Claims/{X64,Arm64}/ByteSemCec.lean`:

1. **Stale Kissat oracle under CMP-5 `ZeroPeelAffine` (`fa46bd863`):**
   - `LeanQbe/T/Examples/Kissat/Build/Amd64/Kitten/KittenInit.lean:25`:
     `error: fn_cert!: kitten_init: let: op` (`5ecd798af` did not contain `fa46bd863`).
2. **Stale downstream precomputed oracles (`Bitblast`, `Cec`, `CecFrontDoor`, `Arisca`) on both ISAs:**
   - `LeanQbe/T/Examples/Bitblast/Build/Amd64/Core/S0.lean:29`: `seg_cert!: bv_count_atoms: jump: pre/entry`
   - `LeanQbe/T/Examples/Bitblast/Build/Arm64/Core/S0.lean:29`: `seg_cert!: bv_count_atoms: jump: pre/entry`
   - `LeanQbe/T/Examples/Cec/Build/Amd64/Core.lean:37`: `seg_cert!: cec_rd32_at: jump: pre/entry`
   - `LeanQbe/T/Examples/Cec/Build/Arm64/Core.lean:37`: `seg_cert!: cec_rd32_at: jump: pre/entry`
   - `LeanQbe/T/Examples/Cec/Build/Amd64/FrontDoor.lean:36`: `seg_cert!: fd_rd32_at: jump: pre/entry`
   - `LeanQbe/T/Examples/Cec/Build/Arm64/FrontDoor.lean:36`: `seg_cert!: fd_rd32_at: jump: pre/entry`
   - `LeanQbe/T/Amd64/AriscaCertS0.lean:31`: `seg_cert!: ar_aalloc: jump: pre/entry`
   *(Note: if `Arisca` x86-64 oracles are regenerated with C1 `CopyWiden` active on any `u64` copy loops, `Amd64/AsmV2/Codec.lean:712` will reject emitted `.avx _ .w128 (.movups ...)` until either `MOVUPS` XED support is added to `Amd64/AsmV2` or `Arisca` uses `x64ScalarTarget`.)*
3. **Broken `NativeCec/Chunks.lean` on both ISAs (post-P0-1+P0-5 `SegChunks` drift):**
   - `LeanQbe/T/Amd64/Examples/NativeCec/Chunks.lean` (`152` Kissat refs) and `LeanQbe/T/Arm64/Examples/NativeCec/Chunks.lean` (`140` Kissat refs) still target pre-P0-1+P0-5 `454`-fn Kissat (`fa084a7c4`), referencing `37` deleted/renamed `SegChunks` (including `Float64.cert`, `Dimacs.cert`, `Definition.KissatDefKittenAnalyzeFallback.cert`, `Definition.KissatDefKittenCoreFallback.cert`, `Definition.KissatFindDefinitionFallback.cert`) and omitting `205` of the `299` `Full.allSegChunks`.
   - `LeanQbe/T/Arm64/Examples/NativeCec/Chunks.lean` is inside `LeanQbe/T/Arm64/*` (file-disjointness lock).
4. **`NativeCecFd` violates `[H1]` Hints Firewall (`scripts/check_firewall.py --modsys`):**
   - `LeanQbe/T/Amd64/Examples/NativeCecFd/Chunks.lean:14,40` and `LeanQbe/T/Arm64/Examples/NativeCecFd/Chunks.lean:14,40` compile the 1-fn `FDP1` wrapper `cecFdWrapMod` with `(hints := live)` and `meta import LeanQbe.T.MainHints` (transitively importing `LeanQbe.T.Spill`).
   - Any `LeanQbe/Claims/{X64,Arm64}/*.lean` file importing `NativeCecFd` triggers `[H1]` (`H1_CLAIMS_GF` is shrink-only, enforced by `scripts/test_check_firewall.py:838`).
   - `NativeCecFd` also lacks concrete `ByteSteps` `Returns` witnesses (it exposes `spec`, `consistent`, and `exists_returns` only).
5. **Uncached `Kissat.Build.{Amd64,Arm64}.Full`:** cold build of `598` `SegChunks` exceeds `-j 2 -m 14G -t 1200`.

### Recommended Unblock Sequence for `ByteSemCec`

1. Run `python3 scripts/regen_all_certs.py --stage kissat` and `--stage downstream` (`bitblast`, `cec`, `cec-frontdoor`, `arisca`) on main, and warm `LAKE_CACHE_DIR` via `scripts/warm_main_cache.sh`.
2. Update `LeanQbe/T/{Amd64,Arm64}/Examples/NativeCec/Chunks.lean` (ideally using index slices of `Full.allSegChunks`) and rebuild `LeanQbe.T.{Amd64,Arm64}.Examples.NativeCec` (H1-clean: `0` `MainHints`/`Spill` imports; already provides `cec{X64,Arm64}_spec`, `_consistent`, `_exists_returns`, `_returns_accept`, `_returns_cex`, and `cecProc_{x64,arm64}_returns_{accept,cex}`).
3. Optionally migrate the 1-fn `cecFdWrapCert` in `LeanQbe/T/{Amd64,Arm64}/Examples/NativeCecFd/Chunks.lean` from `(hints := live)` to a 1-fn precomputed oracle so `NativeCecFd` clears `[H1]` cleanly.
4. Promote `LeanQbe/Claims/{X64,Arm64}/ByteSemCec.lean` (`≤ 400` lines each, 1-to-1 parity, `#guard_msgs in #print axioms`), wire `LeanQbeClaims{X64,Arm64}.lean`, `scripts/headlines.d/claims/{x64,arm64}/ByteSemCec.txt`, `scripts/check_claims_parity.py`, `docs/claims.d/cec.json`, and bump `<!-- count:claims_modules -->` in `LeanQbe-README.md` (`79 → 81`).
