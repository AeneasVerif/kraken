# Makefile for Tiny Tapeout (TTIHP27a / ihp-sg13cmos5l) RTL & Gate-Level Cocotb Tests
# Matches TinyTapeout/tt-gds-action/gl_test@ttihp27a & ttihp-cmos5l-sram-example conventions.

SIM ?= icarus
FST ?= -fst
TOPLEVEL_LANG ?= verilog
SRC_DIR = $(PWD)/../src
PROJECT_SOURCES = tt_um_tv0bio_harvard.v

# Behavioural model of the IHP 256x32 SRAM macro (used in both RTL and GL simulations).
# -DSIM skips blackbox declarations if present; -DFUNCTIONAL enables functional stdcell models.
SRAM_MODEL = $(PWD)/sram_model/RM_IHPSG13_1P_256x32_c2_bm_bist.v \
             $(PWD)/sram_model/RM_IHPSG13_1P_core_behavioral_bm_bist.v
VERILOG_SOURCES += $(SRAM_MODEL)
COMPILE_ARGS += -DFUNCTIONAL -DSIM

ifneq ($(GATES),yes)

# RTL simulation:
SIM_BUILD = sim_build/rtl
VERILOG_SOURCES += $(PWD)/sram_model/sg13cmos5l_lgcp_1_sim.v
VERILOG_SOURCES += $(addprefix $(SRC_DIR)/,$(PROJECT_SOURCES))

else

# Gate-level simulation (TinyTapeout/tt-gds-action/gl_test@ttihp27a):
SIM_BUILD = sim_build/gl
COMPILE_ARGS += -DGL_TEST
PDK ?= ihp-sg13cmos5l
PDK_CELL_PREFIX = $(patsubst ihp-%,%,$(PDK))
PDK_LIBS_REF = $(PDK_ROOT)/$(PDK)/libs.ref
VERILOG_SOURCES += $(wildcard $(PDK_LIBS_REF)/$(PDK_CELL_PREFIX)_io/verilog/$(PDK_CELL_PREFIX)_io.v)
VERILOG_SOURCES += $(wildcard $(PDK_LIBS_REF)/$(PDK_CELL_PREFIX)_stdcell/verilog/$(PDK_CELL_PREFIX)_udp.v)
VERILOG_SOURCES += $(PDK_LIBS_REF)/$(PDK_CELL_PREFIX)_stdcell/verilog/$(PDK_CELL_PREFIX)_stdcell.v

# Copied into test/ by TinyTapeout/tt-gds-action/gl_test@ttihp27a (or local harness)
VERILOG_SOURCES += $(PWD)/gate_level_netlist.v

endif

COMPILE_ARGS += -I$(SRC_DIR)

# Testbench top-level
VERILOG_SOURCES += $(PWD)/tb.v
TOPLEVEL = tb

# Cocotb test module(s)
COCOTB_TEST_MODULES = test

include $(shell cocotb-config --makefiles)/Makefile.sim
