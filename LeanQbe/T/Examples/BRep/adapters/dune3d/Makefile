# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Usage: make DUNE3D_DIR=/path/to/dune3d [X64_OBJ=/tmp/.../verified_brep_pure_gpr_full_x64.o]

CC := gcc
CXX := g++
BREP_ROOT := ../..
RUNTIME_DIR := $(BREP_ROOT)/runtime
TEST_DIR := $(BREP_ROOT)/test
BUILD_DIR ?= /tmp/leanqbe_brep_build
X64_OBJ ?= $(BUILD_DIR)/verified_brep_pure_gpr_full_x64.o
BEZIER_X64_OBJ ?= $(BUILD_DIR)/verified_brep_bezier_cert_x64.o
STEP_EXPORT_X64_OBJ ?= $(BUILD_DIR)/verified_brep_step_export_x64.o
STEP_VERIFY_X64_OBJ ?= $(BUILD_DIR)/verified_brep_step_verify_x64.o
X64_LINK ?= 1
DUNE3D_DIR ?=
EXTRA_CFLAGS ?=
EXTRA_CXXFLAGS ?=
EXTRA_LDFLAGS ?=

ifeq ($(strip $(DUNE3D_DIR)),)
$(error DUNE3D_DIR must point to a local Dune 3D checkout containing src/)
endif

CFLAGS := -std=c11 -O3 -Wall -Wextra -Werror -I$(RUNTIME_DIR) $(EXTRA_CFLAGS)
CXXFLAGS := -std=c++20 -O3 -Wall -Wextra -Werror -I$(RUNTIME_DIR) -I. -isystem $(DUNE3D_DIR)/src $(EXTRA_CXXFLAGS)
LDFLAGS := $(EXTRA_LDFLAGS)
ifeq ($(X64_LINK),1)
CFLAGS += -DBREP_LINK_VERIFIED_X64
CXXFLAGS += -DBREP_LINK_VERIFIED_X64
LINK_OBJS := $(X64_OBJ)
ifneq ($(wildcard $(BEZIER_X64_OBJ)),)
CFLAGS += -DBREP_LINK_VERIFIED_X64_CERTS
CXXFLAGS += -DBREP_LINK_VERIFIED_X64_CERTS
LINK_OBJS += $(BEZIER_X64_OBJ)
endif
ifneq ($(and $(wildcard $(STEP_EXPORT_X64_OBJ)),$(wildcard $(STEP_VERIFY_X64_OBJ))),)
CFLAGS += -DBREP_LINK_VERIFIED_X64_STEP_V2
CXXFLAGS += -DBREP_LINK_VERIFIED_X64_STEP_V2
LINK_OBJS += $(STEP_EXPORT_X64_OBJ) $(STEP_VERIFY_X64_OBJ)
endif
else
LINK_OBJS :=
endif

all: $(BUILD_DIR)/dune3d_verified_bench

$(BUILD_DIR)/brep_exact_core_d3d.o: $(RUNTIME_DIR)/brep_exact_core.c $(RUNTIME_DIR)/brep_exact_core.h $(RUNTIME_DIR)/brep_tier0_proto.h $(RUNTIME_DIR)/brep_bsp3d_proto.h $(RUNTIME_DIR)/brep_bsp3d_fastpath.inc $(RUNTIME_DIR)/brep_poly_bool_total_proto.h $(RUNTIME_DIR)/brep_poly_bool_total_live.inc $(RUNTIME_DIR)/brep_analytic_total_proto.h $(RUNTIME_DIR)/brep_analytic_total_live.inc $(RUNTIME_DIR)/brep_quadric_csg_prod_proto.h $(RUNTIME_DIR)/brep_quadric_csg_prod_live.inc $(RUNTIME_DIR)/brep_step_v2_proto.h $(RUNTIME_DIR)/brep_step_v2_live.inc
	@mkdir -p $(BUILD_DIR)
	$(CC) $(CFLAGS) -c -o $@ $<

$(BUILD_DIR)/brep_profiles_d3d.o: $(RUNTIME_DIR)/brep_profiles.c $(RUNTIME_DIR)/brep_profiles.h $(RUNTIME_DIR)/brep_profiles_extrude.inc $(RUNTIME_DIR)/brep_profiles_revolve.inc $(RUNTIME_DIR)/brep_profiles_xform.inc $(RUNTIME_DIR)/brep_profiles_polar.inc $(RUNTIME_DIR)/brep_xform_prod_proto.h $(RUNTIME_DIR)/brep_xform_prod_live.inc $(RUNTIME_DIR)/brep_profile_prod_proto.h $(RUNTIME_DIR)/brep_profile_prod_live.inc $(RUNTIME_DIR)/brep_exact_core.h
	@mkdir -p $(BUILD_DIR)
	$(CC) $(CFLAGS) -c -o $@ $<

$(BUILD_DIR)/brep_minkowski_d3d.o: $(RUNTIME_DIR)/brep_minkowski.c $(RUNTIME_DIR)/brep_minkowski.h $(RUNTIME_DIR)/brep_minkowski_poly.inc $(RUNTIME_DIR)/brep_minkowski_round.inc $(RUNTIME_DIR)/brep_minkowski_prod_proto.h $(RUNTIME_DIR)/brep_minkowski_prod_live.inc $(RUNTIME_DIR)/brep_minkowski_ops.inc $(RUNTIME_DIR)/brep_minkowski_step.inc $(RUNTIME_DIR)/brep_exact_core.h $(RUNTIME_DIR)/brep_bsp3d_proto.h
	@mkdir -p $(BUILD_DIR)
	$(CC) $(CFLAGS) -c -o $@ $<

$(BUILD_DIR)/brep_hlr_d3d.o: $(RUNTIME_DIR)/brep_hlr.c $(RUNTIME_DIR)/brep_hlr.h $(RUNTIME_DIR)/brep_hlr_geom.inc $(RUNTIME_DIR)/brep_hlr_silh.inc $(RUNTIME_DIR)/brep_hlr_vis.inc $(RUNTIME_DIR)/brep_exact_core.h
	@mkdir -p $(BUILD_DIR)
	$(CC) $(CFLAGS) -c -o $@ $<

$(BUILD_DIR)/brep_freeform_d3d.o: $(RUNTIME_DIR)/brep_freeform.c $(RUNTIME_DIR)/brep_freeform.h $(RUNTIME_DIR)/brep_freeform_core.inc $(RUNTIME_DIR)/brep_freeform_step.inc $(RUNTIME_DIR)/brep_freeform_local.inc $(RUNTIME_DIR)/brep_freeform_r01.inc $(RUNTIME_DIR)/brep_freeform_pipe.inc $(RUNTIME_DIR)/brep_freeform_loft_bez.inc $(RUNTIME_DIR)/brep_exact_core.h $(RUNTIME_DIR)/brep_minkowski.h $(RUNTIME_DIR)/brep_minkowski_prod_proto.h $(RUNTIME_DIR)/brep_profiles.h $(RUNTIME_DIR)/brep_superpowers_certs_proto.h
	@mkdir -p $(BUILD_DIR)
	$(CC) $(CFLAGS) -c -o $@ $<

$(BUILD_DIR)/solid_model_verified.o: solid_model_verified.cpp solid_model_verified.hpp verified_brep/brep_adapter_common.hpp $(RUNTIME_DIR)/brep_exact_core.h $(RUNTIME_DIR)/brep_profiles.h
	@mkdir -p $(BUILD_DIR)
	$(CXX) $(CXXFLAGS) -c -o $@ $<

$(BUILD_DIR)/dune3d_verified_bench: $(TEST_DIR)/dune3d_verified_bench.cpp $(BUILD_DIR)/solid_model_verified.o $(BUILD_DIR)/brep_exact_core_d3d.o $(BUILD_DIR)/brep_profiles_d3d.o $(BUILD_DIR)/brep_minkowski_d3d.o $(BUILD_DIR)/brep_hlr_d3d.o $(BUILD_DIR)/brep_freeform_d3d.o $(LINK_OBJS)
	@mkdir -p $(BUILD_DIR)
	$(CXX) $(CXXFLAGS) -o $@ $^ $(LDFLAGS) -lm

clean:
	rm -f $(BUILD_DIR)/brep_exact_core_d3d.o $(BUILD_DIR)/brep_profiles_d3d.o $(BUILD_DIR)/brep_minkowski_d3d.o $(BUILD_DIR)/brep_hlr_d3d.o $(BUILD_DIR)/brep_freeform_d3d.o $(BUILD_DIR)/solid_model_verified.o $(BUILD_DIR)/dune3d_verified_bench
