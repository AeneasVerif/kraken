/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Umbrella include for Track G2 + G6 Live Silicon Witness-Bridge Discharges:
 *   1. `brep_cert_live_alg.inc`:  Exact algebraic UV certifier primitives (R182-P1-1 & R182-P1-2)
 *   2. `brep_cert_live_uv.inc`:   `uv_loops_ok` (`NativeBRepDcel2D` + exact non-crossing & nesting)
 *   3. `brep_cert_live_bvh.inc`:  `hBvhModels`  (exact `[0,1]^2` curved domain, `BrepFb64`/`nfe_cmp`,
 *                                                exact planar ALG bbox, & `NativeBRepBezierCert`)
 *   4. `brep_cert_live_rays.inc`: `RaySamplesCoverSolids` (`+-eps*n` face-side `PointInFace` witness
 *                                 checks + verified `NativeBRepBsp3D` `point_in_tree` probes)
 *
 * Included by `brep_exact_core.c` right before `brep_cert_check`.
 */
#ifndef BREP_CERT_LIVE_BRIDGE_INC
#define BREP_CERT_LIVE_BRIDGE_INC

#include "brep_cert_live_alg.inc"
#include "brep_cert_live_alg_cross.inc"
#include "brep_cert_live_uv.inc"
#include "brep_cert_live_bvh.inc"
#include "brep_cert_live_rays.inc"

#endif /* BREP_CERT_LIVE_BRIDGE_INC */
