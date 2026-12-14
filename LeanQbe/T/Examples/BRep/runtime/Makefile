# Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.

CC := gcc
BUILD_DIR ?= /tmp/leanqbe_brep_build
X64_LINK ?= 1
CFLAGS := -std=c11 -O3 -Wall -Wextra -Werror -I.
ifeq ($(X64_LINK),1)
CFLAGS += -DBREP_LINK_VERIFIED_X64
endif

all: $(BUILD_DIR)/brep_exact_core.o $(BUILD_DIR)/brep_profiles.o $(BUILD_DIR)/brep_minkowski.o

$(BUILD_DIR)/brep_exact_core.o: brep_exact_core.c brep_exact_core.h brep_tier0_proto.h
	@mkdir -p $(BUILD_DIR)
	$(CC) $(CFLAGS) -c -o $@ $<

$(BUILD_DIR)/brep_profiles.o: brep_profiles.c brep_profiles.h brep_profiles_extrude.inc \
  brep_profiles_revolve.inc brep_profiles_xform.inc brep_profiles_polar.inc \
  brep_exact_core.h brep_tier0_proto.h
	@mkdir -p $(BUILD_DIR)
	$(CC) $(CFLAGS) -c -o $@ $<

$(BUILD_DIR)/brep_minkowski.o: brep_minkowski.c brep_minkowski.h brep_minkowski_poly.inc \
  brep_minkowski_round.inc brep_minkowski_ops.inc brep_minkowski_step.inc \
  brep_exact_core.h brep_tier0_proto.h
	@mkdir -p $(BUILD_DIR)
	$(CC) $(CFLAGS) -c -o $@ $<

clean:
	rm -f $(BUILD_DIR)/brep_exact_core.o $(BUILD_DIR)/brep_profiles.o $(BUILD_DIR)/brep_minkowski.o
