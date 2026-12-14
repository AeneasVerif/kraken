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
X64_LINK ?= 1
SOLVESPACE_DIR ?=

ifeq ($(strip $(SOLVESPACE_DIR)),)
$(error SOLVESPACE_DIR must point to a local SolveSpace checkout containing src/)
endif

SS := $(SOLVESPACE_DIR)/src
OBJDIR := $(BUILD_DIR)/ss_obj

CFLAGS := -std=c11 -O3 -Wall -Wextra -Werror -I$(RUNTIME_DIR)
CXXFLAGS := -std=c++17 -O3 -Iinclude -I. -I$(SS) -I$(RUNTIME_DIR)
ifeq ($(X64_LINK),1)
CFLAGS += -DBREP_LINK_VERIFIED_X64
CXXFLAGS += -DBREP_LINK_VERIFIED_X64
LINK_OBJS := $(X64_OBJ)
else
LINK_OBJS :=
endif

SS_SRCS := util.cpp polygon.cpp mesh.cpp bsp.cpp \
  srf/boolean.cpp srf/curve.cpp srf/merge.cpp srf/ratpoly.cpp \
  srf/raycast.cpp srf/shell.cpp srf/surface.cpp srf/surfinter.cpp srf/triangulate.cpp

SS_OBJS := $(patsubst %.cpp,$(OBJDIR)/%.o,$(SS_SRCS))

all: $(BUILD_DIR)/srf_ab_benchmark

$(OBJDIR)/%.o: $(SS)/%.cpp
	@mkdir -p $(dir $@)
	$(CXX) $(CXXFLAGS) -c $< -o $@

$(OBJDIR)/brep_exact_core.o: $(RUNTIME_DIR)/brep_exact_core.c $(RUNTIME_DIR)/brep_exact_core.h $(RUNTIME_DIR)/brep_tier0_proto.h
	@mkdir -p $(dir $@)
	$(CC) $(CFLAGS) -c $< -o $@

$(OBJDIR)/cag_bridge.o: cag_bridge.cpp cag_bridge.h cag_sketch_builders.h $(RUNTIME_DIR)/brep_exact_core.h
	@mkdir -p $(dir $@)
	$(CXX) $(CXXFLAGS) -c $< -o $@

$(OBJDIR)/cag_sketch_builders.o: cag_sketch_builders.cpp cag_sketch_builders.h cag_sketch_internal.h cag_sketch_extrude.inc cag_sketch_lathe.inc cag_sketch_transforms.inc cag_bridge.h $(RUNTIME_DIR)/brep_exact_core.h
	@mkdir -p $(dir $@)
	$(CXX) $(CXXFLAGS) -c $< -o $@

$(OBJDIR)/srf_ab_benchmark.o: $(TEST_DIR)/srf_ab_benchmark.cpp cag_bridge.h $(RUNTIME_DIR)/brep_exact_core.h
	@mkdir -p $(dir $@)
	$(CXX) $(CXXFLAGS) -c $< -o $@

$(BUILD_DIR)/srf_ab_benchmark: $(SS_OBJS) $(OBJDIR)/brep_exact_core.o $(OBJDIR)/cag_bridge.o $(OBJDIR)/cag_sketch_builders.o $(OBJDIR)/srf_ab_benchmark.o $(LINK_OBJS)
	@mkdir -p $(BUILD_DIR)
	$(CXX) $(CXXFLAGS) $^ -o $@ -lm

clean:
	rm -rf $(OBJDIR) $(BUILD_DIR)/srf_ab_benchmark
