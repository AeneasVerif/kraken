# Baochip-1x BIO Crypto Verification Stack (`BioCrypto/KrakenKit`)

Practical index of the converged Tier-0 (`<= [propext, Classical.choice, Quot.sound]`)
proof stack for verifying Baochip-1x 4-core BIO cryptographic firmware (`qPicoRv32` /
`BioIsa` / `BioSystem`). Top-level theorem statements expose zero `Kraken.*` types;
Kraken semantics are confined strictly inside internal proofs.

## Converged Pipeline

```text
  Firmware .S
    -> BioImageElab (GMP-Nat packed image, SHA-256 checked)
    -> PackedRomTree (<= 4-hop O(log_4 N) halfword/word ROM tree)
    -> BioSymExec (+ BioSymTree) -> BioExecBundle (CoreIoExec + CT + qPicoRv32 RTL)
       ├── RelocBioKit (PC-relocatable & FIFO-parametric BioFifo{1,2}Template)
       └── SymDagToCarry -> LimbPolyCert / LimbGrindExt / PrimeFieldKit / SafeGcdKit
    -> KahnSystemFunctor (KahnWaveBundle, KahnStreamWave, KahnClusterSystemSpec)
    -> ParamThreePlusOne ⊗ Ghash/Core3ClusterBundle -> 4-core Ghash3Plus1Package
```

## Module Index & Entry Points

All paths are relative to `LeanQbe/T/Examples/Quartz/Bao1x/Verify/BioCrypto/`.

| Layer | Module | Key Types & Entry-Point Theorems |
| :--- | :--- | :--- |
| **1. Firmware Images** | `BioImageTypes.lean`, `BioImageElab.lean` | `BioCryptoImage`; `bio_crypto_image!`, `bio_p256_image!`, `bio_pqc_image!` (GMP-Nat word packing, SHA-256 checked at elab). |
| **2. O(log_4 N) ROM** | `PackedRomTree.lean` | `PackedRomTree.ofBioCryptoImage`, `getHalf_ofBioCryptoImage`, `getWord_ofBioCryptoImage`. |
| **3. Execution Bundle** | `KrakenKit/BioExecBundle.lean` | `BioExecBundle` (`nil`, `single`, `append`, `repeat`), `to_coreIoExec`, `toExactCycleTrace`, `to_rtl_lift`, `to_stream_lift`. |
| **4. Symbolic Exec** | `KrakenKit/BioSymTree.lean`, `KrakenKit/BioSymExec.lean` | `SymDag` (`SymVal`, `SymBank16`, `SymQuad`, `intern_sound`, `applyBinOp_sound`); `execBioBlockTree` / `execBioBlockRom` / `execBioBlockImg`; `bioExecBundle_of_execBioBlock{Tree,Rom,Img}`. |
| **5. Relocation & FIFOs** | `KrakenKit/RelocBioKit.lean` | `BioSubrAt`, `bioSubrAt_of_romTree`, `execBioBlock_shiftPc`, `BioFifo1Template.instantiate_sound`, `BioFifo2Template.instantiate_sound`. |
| **6. Carry Extraction** | `KrakenKit/SymDagToCarry.lean` | `extractCarryEqs_holds`, `evalPoly_eq_of_checkExtractedCarryElim`, `bioSymExec_carryElim_sound`. |
| **7. Limb & Field Math** | `KrakenKit/LimbPolyCert.lean`, `LimbGrindExt.lean`, `PrimeFieldKit.lean`, `KrakenKit/SafeGcdKit.lean` | `evalPoly_eq_of_checkCarryElim` (`by rfl` carry cert); `@[fc_limb]` + `c0_limb` (`bv32_wmac_exact`, `bv32_mac3_exact`); `bezout_of_prime`, `exists_modInv_of_prime`, `p25519_*`/`p384_*`; `SafeGcdParams`, `SafeGcdImpl`, `safeGcdImpl_sound`, `safeGcdImpl_scaled_inv`, `mkSwar2FoldImpl`. |
| **8. Multi-Core Kahn** | `KrakenKit/KahnSystemFunctor.lean` | `KahnWaveBundle` (`toKahnPlanExec`, `toBioSystemSteps`, `pc_obs_ct`, `rtl_exact_at`), `KahnStreamWave.rtl_stream_at`, `KahnClusterSystemSpec` (`standalone_all`, `composeWithGhash`). |
| **9. 3+1 Composition** | `KrakenKit/ParamThreePlusOneCore.lean`, `KrakenKit/ParamThreePlusOne.lean` | `PartitionCfg3Plus1` (`baoWebDma`), `bioBusObs`, `ParamThreePlusOneSpec`, `param3Plus1_trace_projection`, `param3Plus1_universal_ct_compose`, `param3Plus1_coreFair_liveness_compose`, `Cluster012Bundle`, `Cluster3Bundle`, `compose_clusters_3plus1`. |
| **10. Core 3 GHASH** | `Ghash/Core3ClusterBundle.lean` | `ghashCore3Bundle`, `Ghash3Plus1Package`, `compose_with_ghash_core3`, `ghashCore3_init_components`, `ghashCore3_qPicoRv32_lift`. |

Supporting low-level modules in `KrakenKit/`: `SeqCore.lean` & `ByteCtStep.lean`
(single-core ISA/CT stepping), `RtlCycle*.lean` (`qPicoRv32` cycle-exact soundness),
`KahnMultiCore.lean` & `CoreFairLiveness.lean` (Kahn interleaving & fairness), and
`StaticThreePlusOneCore.lean` / `StaticThreePlusOne.lean` (legacy fixed-FIFO-3 `3+1`).

## Recipe: Verifying a New BIO Crypto Kernel End-to-End

1. **Pack firmware**: emit `ImageData*.lean` with `bio_crypto_image!` (or `bio_p256_image!` /
   `bio_pqc_image!`) and build a `PackedRomTree.ofBioCryptoImage` ROM tree.
2. **Symbolically execute blocks**: run `execBioBlockTree` (or `BioFifo{1,2}Template` in
   `RelocBioKit` when a subroutine is instantiated across multiple PCs/FIFOs — proved once at
   `pc = 0`, instantiated everywhere via `instantiate_sound`) to obtain `BioExecBundle`s.
3. **Discharge arithmetic**: feed `endState.dag` into `SymDagToCarry`
   (`evalPoly_eq_of_checkExtractedCarryElim`), closing limb/carry algebra with `LimbPolyCert`
   and `LimbGrindExt` (`c0_limb`), modular inverses with `PrimeFieldKit`, and divstep loops
   with `SafeGcdKit`.
4. **Lift to 3-core Kahn + RTL + CT**: compose per-core `BioExecBundle`s into
   `KahnWaveBundle` / `KahnStreamWave`, package a `KahnClusterSystemSpec .baoWebDma`, and
   call `standalone_all` for functional correctness, trace CT, contention-freedom, liveness,
   and `qPicoRv32` RTL stream refinement.
5. **Compose 3+1 with Core 3 GHASH**: call `KahnClusterSystemSpec.composeWithGhash` (or
   `compose_with_ghash_core3` directly on a `Cluster012Bundle .baoWebDma`) to obtain the
   full 4-core `Ghash3Plus1Package` (trace projection, `Safely`, contention-freedom, BDMA
   filter isolation, 4-core CT, `AllCoresFair` liveness, and overlay reload preservation).

## Architecture & TCB Invariants

- **Zero Kraken in top-level statements**: public theorem signatures use only `BioIsa`,
  `BioSystem` / `BioSystemSteps`, `qPicoRv32`, `CoreIoExec`, and `FiveCoreState`; Kraken
  separation/stepping proofs remain strictly internal.
- **Module-system discipline**: every `.lean` file opens with `module` and exposes only the
  needed public surface via `@[expose] public section`; `ParamThreePlusOne.lean` re-exports
  `ParamThreePlusOneCore.lean` via `public import` so downstream consumers import a single
  entry point without duplicate FQNs.
- **No `simp` bombs**: avoid rewriting `opwp`, `Operation.interp`, `ArrVals`, or
  `ArrayFieldTag` with `simp`; keep every `BioCrypto/` module below `5.0 MB` `.olean.private`
  and `4.0 KB/LOC`.

## Verification & Size-Budget Gates

- **Build**: `scripts/build_bounded.sh -t 900 <Module>` (`--wfail`, 0 warnings).
- **Axioms & TCB**: `lake env .lake/build/bin/audit_axioms --strict-std3 <Theorem>...`
  (`<= std3`, 0 `sorry`/`admit`/`unsafe`/`native_decide`/`bv_decide`, 0 Kraken leakage).
- **Hygiene**: `python3 scripts/lean_imports.py preflight-hygiene --base <ref> --root .`
  (`<= 100` cols, declarations `<= 450` LOC, files `< 2,500` LOC, 0 `;`-chained tactics).
- **`.olean.private` budget**:
  ```bash
  python3 scripts/audit_olean_bloat.py --check-simp-bombs --fail-on-simp-bombs \
    --check-biocrypto-budget --fail-on-biocrypto-budget --fail-on-biocrypto-unbuilt \
    --base <ref>
  ```
  Default limits for new `BioCrypto/` modules: `<= 4.0 KB/LOC` and `<= 5.0 MB` `.olean.private`.
