/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Umbrella include for Track G2 Live Silicon Witness-Bridge Discharges:
 *   1. `brep_cert_live_uv.inc`:  `uv_loops_ok` (`NativeBRepDcel2D` + exact non-crossing & nesting)
 *   2. `brep_cert_live_bvh.inc`: `hBvhModels`  (exact `[0,1]^2` curved domain, `BrepFb64`/`nfe_cmp`,
 *                                               & `NativeBRepBezierCert`)
 *
 * Included by `brep_exact_core.c` right before `brep_cert_check`.
 */
#ifndef BREP_CERT_LIVE_BRIDGE_INC
#define BREP_CERT_LIVE_BRIDGE_INC

#include "brep_cert_live_uv.inc"
#include "brep_cert_live_bvh.inc"

#endif /* BREP_CERT_LIVE_BRIDGE_INC */
