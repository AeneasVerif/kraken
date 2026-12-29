# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Usage:
#   make DUNE3D_DIR=/path/to/dune3d [X64_OBJ=/tmp/.../verified_brep_pure_gpr_full_x64.o]
#   make strict_test X64_OBJ_DIR=/tmp/.../x64_objs [BUILD_DIR=/tmp/...]
#   make strict_test_asan X64_OBJ_DIR=/tmp/.../x64_objs [BUILD_DIR=/tmp/...]

CC := gcc
CXX := g++
BREP_ROOT := ../..
RUNTIME_DIR := $(BREP_ROOT)/runtime
TEST_DIR := $(BREP_ROOT)/test
SCRIPTS_DIR := $(BREP_ROOT)/scripts
BUILD_DIR ?= /tmp/leanqbe_brep_build
X64_OBJ_DIR ?= $(BUILD_DIR)
VERIFIED_X64_OBJ_DIR ?=
STRICT_OBJ_DIR := $(if $(strip $(VERIFIED_X64_OBJ_DIR)),$(VERIFIED_X64_OBJ_DIR),$(X64_OBJ_DIR))
X64_OBJ ?= $(BUILD_DIR)/verified_brep_pure_gpr_full_x64.o
BEZIER_X64_OBJ ?= $(BUILD_DIR)/verified_brep_bezier_cert_x64.o
STEP_EXPORT_X64_OBJ ?= $(BUILD_DIR)/verified_brep_step_export_x64.o
STEP_VERIFY_X64_OBJ ?= $(BUILD_DIR)/verified_brep_step_verify_x64.o
X64_LINK ?= 1
DUNE3D_DIR ?=
EXTRA_CFLAGS ?=
EXTRA_CXXFLAGS ?=
EXTRA_LDFLAGS ?=

STRICT_VERIFIED_OBJS := \
	$(STRICT_OBJ_DIR)/verified_brep_profile_prod_x64.o \
	$(STRICT_OBJ_DIR)/verified_brep_xform_prod_x64.o \
	$(STRICT_OBJ_DIR)/verified_brep_minkowski_prod_x64.o \
	$(STRICT_OBJ_DIR)/verified_brep_bsp3d_x64.o \
	$(STRICT_OBJ_DIR)/verified_brep_poly_bool_total_x64.o \
	$(STRICT_OBJ_DIR)/verified_brep_dcel2d_x64.o \
	$(STRICT_OBJ_DIR)/verified_brep_vkernel_poly_x64.o \
	$(STRICT_OBJ_DIR)/verified_brep_vkernel_alg_x64.o \
	$(STRICT_OBJ_DIR)/verified_brep_vkernel_curved_ssi_x64.o \
	$(STRICT_OBJ_DIR)/verified_brep_quadric_csg_prod_x64.o \
	$(STRICT_OBJ_DIR)/verified_brep_analytic_total_x64.o \
	$(STRICT_OBJ_DIR)/verified_brep_vkernel_analytic_bool_x64.o \
	$(STRICT_OBJ_DIR)/verified_brep_vkernel_analytic_xform_x64.o \
	$(STRICT_OBJ_DIR)/verified_brep_vkernel_curved_bool_x64.o \
	$(STRICT_OBJ_DIR)/verified_brep_vkernel_curved_eval_x64.o \
	$(STRICT_OBJ_DIR)/verified_brep_vkernel_ssi_trace_x64.o \
	$(STRICT_OBJ_DIR)/verified_brep_vkernel_cad3d_x64.o \
	$(STRICT_OBJ_DIR)/verified_brep_vkernel_hlr_x64.o \
	$(STRICT_OBJ_DIR)/verified_brep_vkernel_fillet_x64.o \
	$(STRICT_OBJ_DIR)/verified_brep_step_export_x64.o \
	$(STRICT_OBJ_DIR)/verified_brep_step_export_v3_x64.o \
	$(STRICT_OBJ_DIR)/verified_brep_step_verify_x64.o \
	$(STRICT_OBJ_DIR)/verified_brep_step_import_x64.o \
	$(STRICT_OBJ_DIR)/verified_brep_nurbs_ssi_x64.o \
	$(STRICT_OBJ_DIR)/verified_brep_freeform_prod_x64.o \
	$(STRICT_OBJ_DIR)/verified_brep_helix_sweep_x64.o \
	$(STRICT_OBJ_DIR)/verified_brep_shell_offset_x64.o

STRICT_HEADERS := \
	verified_brep/vkernel_strict_host.hpp \
	verified_brep/vkernel_strict_pbt_nesting.hpp \
	verified_brep/vkernel_strict_v5c_host.hpp \
	verified_brep/vkernel_strict_v5d_geom_checks.hpp \
	verified_brep/vkernel_strict_v5d_analytic_host.hpp \
	verified_brep/vkernel_strict_v5d_gc_geom.hpp \
	verified_brep/vkernel_strict_v5d_gc_ssi.hpp \
	verified_brep/vkernel_strict_v5d_gc_arrange.hpp \
	verified_brep/vkernel_strict_v5d_curved_eval_bridge.hpp \
	verified_brep/vkernel_strict_v5d_xform_host.hpp \
	verified_brep/vkernel_strict_v5d_bool_host.hpp \
	verified_brep/vkernel_strict_v5d_curved_ops.hpp \
	verified_brep/vkernel_strict_v5d_general_curved.hpp \
	verified_brep/vkernel_strict_step_import_host.hpp \
	verified_brep/vkernel_strict_step_roundtrip_host.hpp \
	verified_brep/vkernel_strict_v5d_fillet_host.hpp \
	verified_brep/vkernel_strict_v5d_freeform_hlr_host.hpp \
	verified_brep/vkernel_strict_v5d_shell_helix_host.hpp \
	verified_brep/vkernel_strict_v5d_nurbs_bool_ssi.hpp \
	verified_brep/vkernel_strict_v5d_nurbs_bool_host.hpp \
	$(RUNTIME_DIR)/brep_vkernel_poly_proto.h \
	$(RUNTIME_DIR)/brep_vkernel_alg_proto.h \
	$(RUNTIME_DIR)/brep_vkernel_curved_ssi_proto.h \
	$(RUNTIME_DIR)/brep_quadric_csg_prod_proto.h \
	$(RUNTIME_DIR)/brep_analytic_total_proto.h \
	$(RUNTIME_DIR)/brep_vkernel_analytic_bool_proto.h \
	$(RUNTIME_DIR)/brep_vkernel_analytic_xform_proto.h \
	$(RUNTIME_DIR)/brep_vkernel_curved_bool_proto.h \
	$(RUNTIME_DIR)/brep_vkernel_curved_eval_proto.h \
	$(RUNTIME_DIR)/brep_vkernel_ssi_trace_proto.h \
	$(RUNTIME_DIR)/brep_vkernel_cad3d_proto.h \
	$(RUNTIME_DIR)/brep_step_export_v3_proto.h \
	$(RUNTIME_DIR)/brep_step_import_proto.h \
	$(RUNTIME_DIR)/brep_nurbs_ssi_proto.h \
	$(RUNTIME_DIR)/brep_freeform_prod_proto.h \
	$(RUNTIME_DIR)/brep_helix_sweep_proto.h \
	$(RUNTIME_DIR)/brep_shell_offset_proto.h \
	$(RUNTIME_DIR)/brep_vkernel_hlr_proto.h \
	$(RUNTIME_DIR)/brep_vkernel_fillet_proto.h

STRICT_CXXFLAGS := -std=c++20 -O3 -Wall -Wextra -Werror -DBREP_STRICT_VERIFIED_ONLY -I$(RUNTIME_DIR) -I. $(EXTRA_CXXFLAGS)

# Only require DUNE3D_DIR for legacy benchmark targets that include upstream Dune 3D headers.
ifeq ($(filter strict_test strict_test_asan clean,$(MAKECMDGOALS)),)
ifeq ($(strip $(DUNE3D_DIR)),)
$(error DUNE3D_DIR must point to a local Dune 3D checkout containing src/ (or run 'make strict_test'))
endif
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

.PHONY: all strict_test strict_test_asan clean

all: $(BUILD_DIR)/dune3d_verified_bench

$(BUILD_DIR)/libvbrep_strict.a: $(STRICT_VERIFIED_OBJS)
	@mkdir -p $(BUILD_DIR)
	rm -f $@
	ar rcs $@ $^

$(BUILD_DIR)/strict_vkernel_standalone_test: verified_brep/strict_vkernel_standalone_test.cpp verified_brep/strict_vkernel_tracks_ad_tests.inc $(STRICT_HEADERS) $(BUILD_DIR)/libvbrep_strict.a
	@mkdir -p $(BUILD_DIR)
	$(CXX) $(STRICT_CXXFLAGS) -o $@ verified_brep/strict_vkernel_standalone_test.cpp -Wl,--whole-archive $(BUILD_DIR)/libvbrep_strict.a -Wl,--no-whole-archive $(LDFLAGS)

strict_test: $(BUILD_DIR)/strict_vkernel_standalone_test
	bash $(SCRIPTS_DIR)/check_strict_verified_only.sh --expect-v5d --allow-no-slvs2 $(BUILD_DIR)/strict_vkernel_standalone_test
	$(BUILD_DIR)/strict_vkernel_standalone_test

$(BUILD_DIR)/strict_vkernel_standalone_test_asan: verified_brep/strict_vkernel_standalone_test.cpp verified_brep/strict_vkernel_tracks_ad_tests.inc $(STRICT_HEADERS) $(BUILD_DIR)/libvbrep_strict.a
	@mkdir -p $(BUILD_DIR)
	$(CXX) -std=c++20 -O1 -g -Wall -Wextra -Werror -fsanitize=address,undefined,leak -DBREP_STRICT_VERIFIED_ONLY -I$(RUNTIME_DIR) -I. -o $@ verified_brep/strict_vkernel_standalone_test.cpp -Wl,--whole-archive $(BUILD_DIR)/libvbrep_strict.a -Wl,--no-whole-archive $(LDFLAGS)

strict_test_asan: $(BUILD_DIR)/strict_vkernel_standalone_test_asan
	bash $(SCRIPTS_DIR)/check_strict_verified_only.sh --expect-v5d --allow-no-slvs2 $(BUILD_DIR)/strict_vkernel_standalone_test_asan
	ASAN_OPTIONS=detect_leaks=1 $(BUILD_DIR)/strict_vkernel_standalone_test_asan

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
	rm -f $(BUILD_DIR)/brep_exact_core_d3d.o $(BUILD_DIR)/brep_profiles_d3d.o $(BUILD_DIR)/brep_minkowski_d3d.o $(BUILD_DIR)/brep_hlr_d3d.o $(BUILD_DIR)/brep_freeform_d3d.o $(BUILD_DIR)/solid_model_verified.o $(BUILD_DIR)/dune3d_verified_bench $(BUILD_DIR)/libvbrep_strict.a $(BUILD_DIR)/strict_vkernel_standalone_test $(BUILD_DIR)/strict_vkernel_standalone_test_asan
