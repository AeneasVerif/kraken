# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.

CC := gcc
AR := ar
REPO_ROOT := $(abspath $(CURDIR)/../../../../..)
BUILD_DIR ?= /tmp/leanqbe_brep_build
X64_OBJ_DIR ?= $(BUILD_DIR)
VERIFIED_X64_OBJ_DIR ?=
VBREP_OBJ_DIR := $(if $(strip $(VERIFIED_X64_OBJ_DIR)),$(VERIFIED_X64_OBJ_DIR),$(X64_OBJ_DIR))
BEZIER_X64_OBJ ?= $(X64_OBJ_DIR)/verified_brep_bezier_cert_x64.o
STEP_VERIFY_X64_OBJ ?= $(VBREP_OBJ_DIR)/verified_brep_step_verify_x64.o
X64_LINK ?= 1
CFLAGS := -std=c11 -O3 -Wall -Wextra -Werror -I.
ifeq ($(X64_LINK),1)
CFLAGS += -DBREP_LINK_VERIFIED_X64
endif
FREEFORM_CERT_CFLAGS := -std=c11 -O3 -Wall -Wextra -Werror -I. \
  -DBREP_LINK_VERIFIED_X64 -DBREP_LINK_VERIFIED_X64_CERTS -DBREP_LINK_VERIFIED_X64_STEP_V2

# Stage V5d / Wave G5 / Stage P4-P5 / Tracks A-G / Extensions 1-3 Unified Verified-Only Static Library (`libvbrep.a`):
# Bundles ALL 27 kernel-verified pure-GPR SysV x86-64 B-Rep `.o` images (`329`
# exported `leanqbe_brep_*` symbols; `335` with `NativeSlvs2Krawczyk`). Strictly
# EXCLUDES all unverified C11 producers (`brep_exact_core.o`, `brep_profiles.o`,
# `brep_minkowski.o`, `brep_hlr.o`, `brep_freeform.o`) and optional
# `verified_brep_bezier_cert_x64.o`.
VBREP_VERIFIED_OBJS := \
  $(VBREP_OBJ_DIR)/verified_brep_profile_prod_x64.o \
  $(VBREP_OBJ_DIR)/verified_brep_xform_prod_x64.o \
  $(VBREP_OBJ_DIR)/verified_brep_minkowski_prod_x64.o \
  $(VBREP_OBJ_DIR)/verified_brep_poly_bool_total_x64.o \
  $(VBREP_OBJ_DIR)/verified_brep_vkernel_poly_x64.o \
  $(VBREP_OBJ_DIR)/verified_brep_vkernel_alg_x64.o \
  $(VBREP_OBJ_DIR)/verified_brep_vkernel_curved_ssi_x64.o \
  $(VBREP_OBJ_DIR)/verified_brep_quadric_csg_prod_x64.o \
  $(VBREP_OBJ_DIR)/verified_brep_analytic_total_x64.o \
  $(VBREP_OBJ_DIR)/verified_brep_vkernel_analytic_bool_x64.o \
  $(VBREP_OBJ_DIR)/verified_brep_vkernel_analytic_xform_x64.o \
  $(VBREP_OBJ_DIR)/verified_brep_vkernel_curved_bool_x64.o \
  $(VBREP_OBJ_DIR)/verified_brep_vkernel_curved_eval_x64.o \
  $(VBREP_OBJ_DIR)/verified_brep_vkernel_ssi_trace_x64.o \
  $(VBREP_OBJ_DIR)/verified_brep_vkernel_cad3d_x64.o \
  $(VBREP_OBJ_DIR)/verified_brep_vkernel_hlr_x64.o \
  $(VBREP_OBJ_DIR)/verified_brep_vkernel_fillet_x64.o \
  $(VBREP_OBJ_DIR)/verified_brep_step_export_x64.o \
  $(VBREP_OBJ_DIR)/verified_brep_step_export_v3_x64.o \
  $(VBREP_OBJ_DIR)/verified_brep_step_verify_x64.o \
  $(VBREP_OBJ_DIR)/verified_brep_step_import_x64.o \
  $(VBREP_OBJ_DIR)/verified_brep_nurbs_ssi_x64.o \
  $(VBREP_OBJ_DIR)/verified_brep_freeform_prod_x64.o \
  $(VBREP_OBJ_DIR)/verified_brep_helix_sweep_x64.o \
  $(VBREP_OBJ_DIR)/verified_brep_shell_offset_x64.o \
  $(VBREP_OBJ_DIR)/verified_brep_bsp3d_x64.o \
  $(VBREP_OBJ_DIR)/verified_brep_dcel2d_x64.o

.PHONY: all libbrep_freeform_certified.a libvbrep.a verified_flint_qqbar_x64.o clean

all: $(BUILD_DIR)/brep_exact_core.o $(BUILD_DIR)/brep_profiles.o $(BUILD_DIR)/brep_minkowski.o \
     $(BUILD_DIR)/brep_hlr.o $(BUILD_DIR)/brep_freeform.o

libbrep_freeform_certified.a: $(BUILD_DIR)/libbrep_freeform_certified.a

libvbrep.a: $(BUILD_DIR)/libvbrep.a

verified_flint_qqbar_x64.o: $(VBREP_OBJ_DIR)/verified_flint_qqbar_x64.o

$(BUILD_DIR)/brep_exact_core.o: brep_exact_core.c brep_exact_core.h brep_tier0_proto.h \
  brep_bsp3d_proto.h brep_bsp3d_fastpath.inc brep_poly_bool_total_proto.h \
  brep_poly_bool_total_live.inc brep_analytic_total_proto.h \
  brep_analytic_total_live.inc brep_quadric_csg_prod_proto.h \
  brep_quadric_csg_prod_live.inc brep_step_v2_proto.h brep_step_v2_live.inc \
  brep_cert_live_bridge.inc brep_cert_live_alg.inc brep_cert_live_alg_cross.inc \
  brep_cert_live_uv.inc brep_cert_live_bvh.inc brep_cert_live_rays.inc \
  brep_superpowers_certs_proto.h
	@mkdir -p $(BUILD_DIR)
	$(CC) $(CFLAGS) -c -o $@ $<

$(BUILD_DIR)/brep_profiles.o: brep_profiles.c brep_profiles.h brep_profiles_extrude.inc \
  brep_profiles_revolve.inc brep_profiles_xform.inc brep_profiles_polar.inc \
  brep_xform_prod_proto.h brep_xform_prod_live.inc \
  brep_profile_prod_proto.h brep_profile_prod_live.inc \
  brep_exact_core.h brep_tier0_proto.h
	@mkdir -p $(BUILD_DIR)
	$(CC) $(CFLAGS) -c -o $@ $<

$(BUILD_DIR)/brep_minkowski.o: brep_minkowski.c brep_minkowski.h brep_minkowski_poly.inc \
  brep_minkowski_round.inc brep_minkowski_prod_proto.h brep_minkowski_prod_live.inc \
  brep_minkowski_ops.inc brep_minkowski_step.inc \
  brep_exact_core.h brep_tier0_proto.h brep_bsp3d_proto.h
	@mkdir -p $(BUILD_DIR)
	$(CC) $(CFLAGS) -c -o $@ $<

$(BUILD_DIR)/brep_hlr.o: brep_hlr.c brep_hlr.h brep_hlr_geom.inc brep_hlr_silh.inc \
  brep_hlr_vis.inc brep_exact_core.h brep_tier0_proto.h
	@mkdir -p $(BUILD_DIR)
	$(CC) $(CFLAGS) -c -o $@ $<

$(BUILD_DIR)/brep_freeform.o: brep_freeform.c brep_freeform.h brep_freeform_core.inc \
  brep_freeform_step.inc brep_freeform_local.inc brep_freeform_r01.inc \
  brep_freeform_pipe.inc brep_freeform_loft_bez.inc brep_exact_core.h brep_profiles.h \
  brep_minkowski.h brep_superpowers_certs_proto.h brep_tier0_proto.h
	@mkdir -p $(BUILD_DIR)
	$(CC) $(CFLAGS) -c -o $@ $<

# Stage V5c Optional Certified-Only Freeform NURBS Plugin Archive
# Explicitly isolated from `-DBREP_STRICT_VERIFIED_ONLY` builds: packages
# `brep_freeform.o` (with mandatory Bezier + STEP --strict cert gates enabled)
# alongside kernel-verified `verified_brep_bezier_cert_x64.o` and
# `verified_brep_step_verify_x64.o`.
$(BUILD_DIR)/freeform_certified/brep_freeform.o: brep_freeform.c brep_freeform.h \
  brep_freeform_certified_plugin.h brep_freeform_core.inc brep_freeform_step.inc \
  brep_freeform_local.inc brep_freeform_r01.inc brep_freeform_pipe.inc \
  brep_freeform_loft_bez.inc brep_exact_core.h brep_profiles.h brep_minkowski.h \
  brep_superpowers_certs_proto.h brep_step_v2_proto.h brep_tier0_proto.h
	@mkdir -p $(BUILD_DIR)/freeform_certified
	$(CC) $(FREEFORM_CERT_CFLAGS) -c -o $@ $<

$(X64_OBJ_DIR)/verified_brep_bezier_cert_x64.o:
	@mkdir -p $(@D)
	@[ -f "$(REPO_ROOT)/.lake/build/lib/lean/scripts/EmitAsmCommon.olean" ] || (cd "$(REPO_ROOT)" && lake build EmitAsmCommon)
	(cd "$(REPO_ROOT)" && lake env lean --run scripts/EmitBRepAsm.lean --targets bezier_cert --out-dir "$(X64_OBJ_DIR)")
	$(CC) -c "$(X64_OBJ_DIR)/verified_brep_bezier_cert_x64.S" -o "$@"

$(BUILD_DIR)/libbrep_freeform_certified.a: $(BUILD_DIR)/freeform_certified/brep_freeform.o \
  $(BEZIER_X64_OBJ) $(STEP_VERIFY_X64_OBJ)
	@mkdir -p $(BUILD_DIR)
	rm -f $@
	$(AR) rcs $@ $^

# Stage V5d / Wave G5 / Stage P4-P5 / Tracks A-G / Extensions 1-3 Unified Verified-Only Static Library (`libvbrep.a`, 27 `.o` images, 329 syms)
# Uses pre-emitted `.o` objects from `VERIFIED_X64_OBJ_DIR` (or `X64_OBJ_DIR`) if present;
# emits any missing verified `.o` cleanly on demand via `scripts/Emit*.lean`.
define VBREP_EMIT_RULE
$(VBREP_OBJ_DIR)/$(1).o:
	@mkdir -p $$(@D)
	@[ -f "$(REPO_ROOT)/.lake/build/lib/lean/scripts/EmitAsmCommon.olean" ] || (cd "$(REPO_ROOT)" && lake build EmitAsmCommon)
	(cd "$(REPO_ROOT)" && lake env lean --run $(2) --out "$(VBREP_OBJ_DIR)/$(1).S")
	$(CC) -c "$(VBREP_OBJ_DIR)/$(1).S" -o "$$@"
endef

$(eval $(call VBREP_EMIT_RULE,verified_brep_profile_prod_x64,scripts/EmitProfileProdAsm.lean))
$(eval $(call VBREP_EMIT_RULE,verified_brep_xform_prod_x64,scripts/EmitXformProdAsm.lean))
$(eval $(call VBREP_EMIT_RULE,verified_brep_minkowski_prod_x64,scripts/EmitMinkowskiProdAsm.lean))
$(eval $(call VBREP_EMIT_RULE,verified_brep_poly_bool_total_x64,scripts/EmitPolyBoolTotalAsm.lean))
$(eval $(call VBREP_EMIT_RULE,verified_brep_vkernel_poly_x64,scripts/EmitVKernelPolyAsm.lean))
$(eval $(call VBREP_EMIT_RULE,verified_brep_vkernel_alg_x64,scripts/EmitVKernelAlgAsm.lean))
$(eval $(call VBREP_EMIT_RULE,verified_brep_vkernel_curved_ssi_x64,scripts/EmitVKernelCurvedSsiAsm.lean))
$(eval $(call VBREP_EMIT_RULE,verified_brep_quadric_csg_prod_x64,scripts/EmitQuadricCsgProdAsm.lean))
$(eval $(call VBREP_EMIT_RULE,verified_brep_analytic_total_x64,scripts/EmitAnalyticTotalAsm.lean))
$(eval $(call VBREP_EMIT_RULE,verified_brep_vkernel_analytic_bool_x64,scripts/EmitVKernelAnalyticBoolAsm.lean))
$(eval $(call VBREP_EMIT_RULE,verified_brep_vkernel_analytic_xform_x64,scripts/EmitVKernelAnalyticXformAsm.lean))
$(eval $(call VBREP_EMIT_RULE,verified_brep_vkernel_curved_bool_x64,scripts/EmitVKernelCurvedBoolAsm.lean))
$(eval $(call VBREP_EMIT_RULE,verified_brep_vkernel_curved_eval_x64,scripts/EmitVKernelCurvedEvalAsm.lean))
$(eval $(call VBREP_EMIT_RULE,verified_brep_vkernel_ssi_trace_x64,scripts/EmitVKernelSsiTraceAsm.lean))
$(eval $(call VBREP_EMIT_RULE,verified_brep_vkernel_cad3d_x64,scripts/EmitVKernelCad3DAsm.lean))
$(eval $(call VBREP_EMIT_RULE,verified_brep_vkernel_hlr_x64,scripts/EmitVKernelHlrAsm.lean))
$(eval $(call VBREP_EMIT_RULE,verified_brep_vkernel_fillet_x64,scripts/EmitVKernelFilletAsm.lean))
$(eval $(call VBREP_EMIT_RULE,verified_brep_step_export_x64,scripts/EmitStepVerifyAsm.lean --target step_export))
$(eval $(call VBREP_EMIT_RULE,verified_brep_step_export_v3_x64,scripts/EmitStepExportV3Asm.lean))
$(eval $(call VBREP_EMIT_RULE,verified_brep_step_verify_x64,scripts/EmitStepVerifyAsm.lean --target step_verify))
$(eval $(call VBREP_EMIT_RULE,verified_brep_step_import_x64,scripts/EmitStepImportAsm.lean))
$(eval $(call VBREP_EMIT_RULE,verified_brep_nurbs_ssi_x64,scripts/EmitNurbsSsiAsm.lean))
$(eval $(call VBREP_EMIT_RULE,verified_brep_freeform_prod_x64,scripts/EmitFreeformProdAsm.lean))
$(eval $(call VBREP_EMIT_RULE,verified_brep_helix_sweep_x64,scripts/EmitHelixSweepAsm.lean))
$(eval $(call VBREP_EMIT_RULE,verified_brep_shell_offset_x64,scripts/EmitShellOffsetAsm.lean))
$(eval $(call VBREP_EMIT_RULE,verified_brep_bsp3d_x64,scripts/EmitBRepCertsAsm.lean --target bsp3d))
$(eval $(call VBREP_EMIT_RULE,verified_brep_dcel2d_x64,scripts/EmitBRepCertsAsm.lean --target dcel2d_cert))
$(eval $(call VBREP_EMIT_RULE,verified_flint_qqbar_x64,scripts/EmitFlintQqbarAsm.lean))

$(BUILD_DIR)/libvbrep.a: $(VBREP_VERIFIED_OBJS)
	@mkdir -p $(BUILD_DIR)
	rm -f $@
	$(AR) rcs $@ $^

clean:
	rm -f $(BUILD_DIR)/brep_exact_core.o $(BUILD_DIR)/brep_profiles.o $(BUILD_DIR)/brep_minkowski.o \
	      $(BUILD_DIR)/brep_hlr.o $(BUILD_DIR)/brep_freeform.o \
	      $(BUILD_DIR)/freeform_certified/brep_freeform.o $(BUILD_DIR)/libbrep_freeform_certified.a \
	      $(BUILD_DIR)/libvbrep.a
