# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
#
# Usage: make SOLVESPACE_DIR=/path/to/solvespace [X64_OBJ=/tmp/.../verified_brep_pure_gpr_full_x64.o]

CC := gcc
CXX := g++
BREP_ROOT := ../..
RUNTIME_DIR := $(BREP_ROOT)/runtime
TEST_DIR := $(BREP_ROOT)/test
BUILD_DIR ?= /tmp/leanqbe_brep_build
X64_OBJ ?= $(BUILD_DIR)/verified_brep_pure_gpr_full_x64.o
BSP3D_OBJ ?=
STEP_EXPORT_OBJ ?= $(BUILD_DIR)/verified_brep_step_export_x64.o
STEP_VERIFY_OBJ ?= $(BUILD_DIR)/verified_brep_step_verify_x64.o
X64_LINK ?= 1
SOLVESPACE_DIR ?=

ifeq ($(filter r05_r08_test,$(MAKECMDGOALS)),)
ifeq ($(strip $(SOLVESPACE_DIR)),)
$(error SOLVESPACE_DIR must point to a local SolveSpace checkout containing src/)
endif
endif

SS := $(SOLVESPACE_DIR)/src
OBJDIR := $(BUILD_DIR)/ss_obj

CFLAGS := -std=c11 -O3 -Wall -Wextra -Werror -I$(RUNTIME_DIR)
CXXFLAGS := -std=c++17 -O3 -Iinclude -I. -I$(SS) -I$(RUNTIME_DIR)
STANDALONE_CXXFLAGS := -std=c++17 -O3 -Wall -Wextra -Werror -I. -I$(RUNTIME_DIR)
ifeq ($(X64_LINK),1)
CFLAGS += -DBREP_LINK_VERIFIED_X64
CXXFLAGS += -DBREP_LINK_VERIFIED_X64
STANDALONE_CXXFLAGS += -DBREP_LINK_VERIFIED_X64
LINK_OBJS := $(X64_OBJ) $(BSP3D_OBJ)
ifneq ($(and $(wildcard $(STEP_EXPORT_OBJ)),$(wildcard $(STEP_VERIFY_OBJ))),)
CFLAGS += -DBREP_LINK_VERIFIED_X64_STEP_V2
CXXFLAGS += -DBREP_LINK_VERIFIED_X64_STEP_V2
STANDALONE_CXXFLAGS += -DBREP_LINK_VERIFIED_X64_STEP_V2
LINK_OBJS += $(STEP_EXPORT_OBJ) $(STEP_VERIFY_OBJ)
endif
else
LINK_OBJS :=
endif

SS_SRCS := util.cpp polygon.cpp mesh.cpp bsp.cpp \
  srf/boolean.cpp srf/curve.cpp srf/merge.cpp srf/ratpoly.cpp \
  srf/raycast.cpp srf/shell.cpp srf/surface.cpp srf/surfinter.cpp srf/triangulate.cpp

SS_OBJS := $(patsubst %.cpp,$(OBJDIR)/%.o,$(SS_SRCS))

all: $(BUILD_DIR)/srf_ab_benchmark

r05_r08_test: $(BUILD_DIR)/solvespace_r05_r08_test

$(OBJDIR)/%.o: $(SS)/%.cpp
	@mkdir -p $(dir $@)
	$(CXX) $(CXXFLAGS) -c $< -o $@

$(OBJDIR)/brep_exact_core.o: $(RUNTIME_DIR)/brep_exact_core.c $(RUNTIME_DIR)/brep_exact_core.h $(RUNTIME_DIR)/brep_tier0_proto.h $(RUNTIME_DIR)/brep_bsp3d_proto.h $(RUNTIME_DIR)/brep_bsp3d_fastpath.inc $(RUNTIME_DIR)/brep_poly_bool_total_proto.h $(RUNTIME_DIR)/brep_poly_bool_total_live.inc $(RUNTIME_DIR)/brep_analytic_total_proto.h $(RUNTIME_DIR)/brep_analytic_total_live.inc $(RUNTIME_DIR)/brep_quadric_csg_prod_proto.h $(RUNTIME_DIR)/brep_quadric_csg_prod_live.inc $(RUNTIME_DIR)/brep_step_v2_proto.h $(RUNTIME_DIR)/brep_step_v2_live.inc $(RUNTIME_DIR)/brep_cert_live_bridge.inc $(RUNTIME_DIR)/brep_cert_live_alg.inc $(RUNTIME_DIR)/brep_cert_live_alg_cross.inc $(RUNTIME_DIR)/brep_cert_live_uv.inc $(RUNTIME_DIR)/brep_cert_live_bvh.inc $(RUNTIME_DIR)/brep_cert_live_rays.inc
	@mkdir -p $(dir $@)
	$(CC) $(CFLAGS) -c $< -o $@

$(OBJDIR)/cag_sketch_gear_twist.o: cag_sketch_gear_twist.cpp cag_sketch_gear_twist.h cag_rat_patch.h $(RUNTIME_DIR)/brep_exact_core.h
	@mkdir -p $(dir $@)
	$(CXX) $(STANDALONE_CXXFLAGS) -c $< -o $@

$(OBJDIR)/cag_sketch_r06_r08.o: cag_sketch_r06_r08.cpp cag_sketch_r06_r08.h cag_sketch_r06_lathe.inc cag_sketch_r07_arrange.inc cag_sketch_r08_coinc_hourglass.inc cag_rat_patch.h $(RUNTIME_DIR)/brep_exact_core.h
	@mkdir -p $(dir $@)
	$(CXX) $(STANDALONE_CXXFLAGS) -c $< -o $@

$(OBJDIR)/cag_bridge.o: cag_bridge.cpp cag_bridge.h cag_sketch_builders.h cag_sketch_gear_twist.h cag_rat_patch.h $(RUNTIME_DIR)/brep_exact_core.h
	@mkdir -p $(dir $@)
	$(CXX) $(CXXFLAGS) -c $< -o $@

$(OBJDIR)/cag_sketch_builders.o: cag_sketch_builders.cpp cag_sketch_builders.h cag_sketch_internal.h cag_sketch_extrude.inc cag_sketch_lathe.inc cag_sketch_transforms.inc cag_bridge.h $(RUNTIME_DIR)/brep_exact_core.h
	@mkdir -p $(dir $@)
	$(CXX) $(CXXFLAGS) -c $< -o $@

$(OBJDIR)/srf_ab_benchmark.o: $(TEST_DIR)/srf_ab_benchmark.cpp cag_bridge.h $(RUNTIME_DIR)/brep_exact_core.h
	@mkdir -p $(dir $@)
	$(CXX) $(CXXFLAGS) -c $< -o $@

$(OBJDIR)/solvespace_r05_r08_test.o: $(TEST_DIR)/solvespace_r05_r08_test.cpp cag_rat_patch.h cag_sketch_gear_twist.h cag_sketch_r06_r08.h $(RUNTIME_DIR)/brep_exact_core.h
	@mkdir -p $(dir $@)
	$(CXX) $(STANDALONE_CXXFLAGS) -c $< -o $@

$(BUILD_DIR)/srf_ab_benchmark: $(SS_OBJS) $(OBJDIR)/brep_exact_core.o $(OBJDIR)/cag_sketch_gear_twist.o $(OBJDIR)/cag_sketch_r06_r08.o $(OBJDIR)/cag_bridge.o $(OBJDIR)/cag_sketch_builders.o $(OBJDIR)/srf_ab_benchmark.o $(LINK_OBJS)
	@mkdir -p $(BUILD_DIR)
	$(CXX) $(CXXFLAGS) $^ -o $@ -lm

$(BUILD_DIR)/solvespace_r05_r08_test: $(OBJDIR)/brep_exact_core.o $(OBJDIR)/cag_sketch_gear_twist.o $(OBJDIR)/cag_sketch_r06_r08.o $(OBJDIR)/solvespace_r05_r08_test.o $(LINK_OBJS)
	@mkdir -p $(BUILD_DIR)
	$(CXX) $(STANDALONE_CXXFLAGS) $^ -o $@ -lm

clean:
	rm -rf $(OBJDIR) $(BUILD_DIR)/srf_ab_benchmark $(BUILD_DIR)/solvespace_r05_r08_test
