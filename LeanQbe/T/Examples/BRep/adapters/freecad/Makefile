# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.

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

CFLAGS := -std=c11 -O3 -Wall -Wextra -Werror -I$(RUNTIME_DIR)
CXXFLAGS := -std=c++17 -O3 -Wall -Wextra -I$(RUNTIME_DIR) -I.
ifeq ($(X64_LINK),1)
CFLAGS += -DBREP_LINK_VERIFIED_X64
CXXFLAGS += -DBREP_LINK_VERIFIED_X64
LINK_OBJS := $(X64_OBJ) $(BSP3D_OBJ)
ifneq ($(and $(wildcard $(STEP_EXPORT_OBJ)),$(wildcard $(STEP_VERIFY_OBJ))),)
CFLAGS += -DBREP_LINK_VERIFIED_X64_STEP_V2
CXXFLAGS += -DBREP_LINK_VERIFIED_X64_STEP_V2
LINK_OBJS += $(STEP_EXPORT_OBJ) $(STEP_VERIFY_OBJ)
endif
else
LINK_OBJS :=
endif

all: $(BUILD_DIR)/freecad_adapter_test

$(BUILD_DIR)/brep_exact_core_fc.o: $(RUNTIME_DIR)/brep_exact_core.c $(RUNTIME_DIR)/brep_exact_core.h $(RUNTIME_DIR)/brep_tier0_proto.h $(RUNTIME_DIR)/brep_bsp3d_proto.h $(RUNTIME_DIR)/brep_bsp3d_fastpath.inc $(RUNTIME_DIR)/brep_poly_bool_total_proto.h $(RUNTIME_DIR)/brep_poly_bool_total_live.inc $(RUNTIME_DIR)/brep_analytic_total_proto.h $(RUNTIME_DIR)/brep_analytic_total_live.inc $(RUNTIME_DIR)/brep_quadric_csg_prod_proto.h $(RUNTIME_DIR)/brep_quadric_csg_prod_live.inc $(RUNTIME_DIR)/brep_step_v2_proto.h $(RUNTIME_DIR)/brep_step_v2_live.inc $(RUNTIME_DIR)/brep_cert_live_bridge.inc $(RUNTIME_DIR)/brep_cert_live_alg.inc $(RUNTIME_DIR)/brep_cert_live_alg_cross.inc $(RUNTIME_DIR)/brep_cert_live_uv.inc $(RUNTIME_DIR)/brep_cert_live_bvh.inc $(RUNTIME_DIR)/brep_cert_live_rays.inc
	@mkdir -p $(BUILD_DIR)
	$(CC) $(CFLAGS) -c -o $@ $<

$(BUILD_DIR)/freecad_verified_brep.o: freecad_verified_brep.cpp freecad_verified_brep.hpp $(RUNTIME_DIR)/brep_exact_core.h
	@mkdir -p $(BUILD_DIR)
	$(CXX) $(CXXFLAGS) -c -o $@ $<

$(BUILD_DIR)/freecad_adapter_test: $(TEST_DIR)/freecad_adapter_test.cpp $(BUILD_DIR)/freecad_verified_brep.o $(BUILD_DIR)/brep_exact_core_fc.o $(LINK_OBJS)
	@mkdir -p $(BUILD_DIR)
	$(CXX) $(CXXFLAGS) -o $@ $^ -lm

clean:
	rm -f $(BUILD_DIR)/brep_exact_core_fc.o $(BUILD_DIR)/freecad_verified_brep.o $(BUILD_DIR)/freecad_adapter_test
