# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.

CC := gcc
AR := ar
BUILD_DIR ?= /tmp/leanqbe_brep_build
X64_OBJ_DIR ?= $(BUILD_DIR)
BEZIER_X64_OBJ ?= $(X64_OBJ_DIR)/verified_brep_bezier_cert_x64.o
STEP_VERIFY_X64_OBJ ?= $(X64_OBJ_DIR)/verified_brep_step_verify_x64.o
X64_LINK ?= 1
CFLAGS := -std=c11 -O3 -Wall -Wextra -Werror -I.
ifeq ($(X64_LINK),1)
CFLAGS += -DBREP_LINK_VERIFIED_X64
endif
FREEFORM_CERT_CFLAGS := -std=c11 -O3 -Wall -Wextra -Werror -I. \
  -DBREP_LINK_VERIFIED_X64 -DBREP_LINK_VERIFIED_X64_CERTS -DBREP_LINK_VERIFIED_X64_STEP_V2

.PHONY: all libbrep_freeform_certified.a clean

all: $(BUILD_DIR)/brep_exact_core.o $(BUILD_DIR)/brep_profiles.o $(BUILD_DIR)/brep_minkowski.o \
     $(BUILD_DIR)/brep_hlr.o $(BUILD_DIR)/brep_freeform.o

libbrep_freeform_certified.a: $(BUILD_DIR)/libbrep_freeform_certified.a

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

$(BUILD_DIR)/libbrep_freeform_certified.a: $(BUILD_DIR)/freeform_certified/brep_freeform.o \
  $(BEZIER_X64_OBJ) $(STEP_VERIFY_X64_OBJ)
	@mkdir -p $(BUILD_DIR)
	rm -f $@
	$(AR) rcs $@ $^

clean:
	rm -f $(BUILD_DIR)/brep_exact_core.o $(BUILD_DIR)/brep_profiles.o $(BUILD_DIR)/brep_minkowski.o \
	      $(BUILD_DIR)/brep_hlr.o $(BUILD_DIR)/brep_freeform.o \
	      $(BUILD_DIR)/freeform_certified/brep_freeform.o $(BUILD_DIR)/libbrep_freeform_certified.a
