/*
 * Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
 * Released under Apache 2.0 license as described in the file LICENSE.
 *
 * Stage V5c Optional Certified-Only Freeform NURBS Plugin Boundary
 * (`libbrep_freeform_certified.a`):
 *
 * This header is the explicit, opt-in interface for the optional certified-only
 * freeform NURBS / rational Bezier solid-modeling plugin archive
 * (`libbrep_freeform_certified.a`), packaged by `runtime/Makefile` from:
 *   1. `brep_freeform.o`                  (unverified pure-C11 freeform producer:
 *                                          cubic-Bezier extrude, C^2 loft, Bishop
 *                                          cubic-rail pipe, R01 bicubic corner blend,
 *                                          variable-radius canal fillet)
 *   2. `verified_brep_bezier_cert_x64.o`  (kernel-verified `NativeBRepBezierCert`:
 *                                          5 pure-GPR SysV x86-64 cert symbols)
 *   3. `verified_brep_step_verify_x64.o`  (kernel-verified `NativeBRepStepVerify`:
 *                                          8 pure-GPR SysV x86-64 `--strict` STEP
 *                                          on-disk verifier symbols)
 *
 * STRICT SEPARATION FROM `-DBREP_STRICT_VERIFIED_ONLY` (TRUST BOUNDARY):
 *   - `-DBREP_STRICT_VERIFIED_ONLY` builds (Dune 3D `--strict-verified-only`,
 *     `make strict_test`) link EXCLUSIVELY kernel-verified SysV x86-64 machine
 *     code (ZERO OCCT, ZERO unverified C11 B-Rep producers) and MUST NEVER
 *     include this header or link `libbrep_freeform_certified.a`.
 *   - Inclusion under `-DBREP_STRICT_VERIFIED_ONLY` fails at compile time via
 *     the preprocessor guard below, and linkage of any `brep_freeform_*` or
 *     `verified_brep_bezier_cert_x64.o` symbol into a strict binary fails closed
 *     in `LeanQbe/T/Examples/BRep/scripts/check_strict_verified_only.sh`.
 *   - Consumers that explicitly opt into `libbrep_freeform_certified.a` receive
 *     fail-closed runtime certification of every emitted rational Bezier patch
 *     (via `NativeBRepBezierCert`) and every exported AP214/AP242 STEP file
 *     (via `NativeBRepStepVerify --strict`).
 */
#ifndef LEANQBE_BREP_FREEFORM_CERTIFIED_PLUGIN_H
#define LEANQBE_BREP_FREEFORM_CERTIFIED_PLUGIN_H

#if defined(BREP_STRICT_VERIFIED_ONLY)
#error "brep_freeform_certified_plugin.h (libbrep_freeform_certified.a) MUST NOT be included in -DBREP_STRICT_VERIFIED_ONLY builds!"
#endif

#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>

#include "brep_freeform.h"
#include "brep_step_v2_proto.h"

#ifdef __cplusplus
extern "C" {
#endif

#define BREP_FREEFORM_CERTIFIED_PLUGIN_ABI_VERSION 1U
#define BREP_FREEFORM_CERTIFIED_PLUGIN_NAME        "brep_freeform_certified"

/*
 * Returns true iff the mandatory kernel-verified x86-64 cert gates bundled in
 * `libbrep_freeform_certified.a` (`NativeBRepBezierCert` + `NativeBRepStepVerify`)
 * are actively linked into the calling binary.
 */
static inline bool brep_freeform_certified_plugin_has_x64_certs(void) {
#if defined(BREP_LINK_VERIFIED_X64_CERTS) && \
    (defined(BREP_LINK_VERIFIED_X64_STEP_V2) || defined(BREP_LINK_VERIFIED_STEP_VERIFY_X64))
    return true;
#elif defined(BREP_LINK_VERIFIED_X64) && (defined(__GNUC__) || defined(__clang__))
    return (leanqbe_brep_step_verify_bytes != NULL);
#else
    return false;
#endif
}

#ifdef __cplusplus
}
#endif

#endif /* LEANQBE_BREP_FREEFORM_CERTIFIED_PLUGIN_H */
