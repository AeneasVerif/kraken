CXX        ?= g++
CXXFLAGS   ?= -std=c++20 -O3 -Wall -Wextra -Werror -pthread
BUILD      ?= /tmp/cec_tools_build
ARISCA_DIR ?= ../../LeanQbe/T/Examples/Arisca/WasmGuestFull/src
ARISCA_OBJ  = $(BUILD)/arisca_circuit.o $(BUILD)/arisca_poly.o $(BUILD)/arisca_art_emit.o $(BUILD)/arisca_reduce.o $(BUILD)/arisca_solve_driver.o

.PHONY: all clean

all: $(BUILD)/cec_sweep_gen $(BUILD)/cec_hyb_gen

$(BUILD)/cec_sweep_gen: cec_sweep_gen.cpp cec_sweep_core.hpp cec_wire.hpp cec_cdcl.hpp cec_sim_cut.hpp
	@mkdir -p $(BUILD)
	$(CXX) $(CXXFLAGS) cec_sweep_gen.cpp -o $@

$(BUILD)/arisca_%.o: $(ARISCA_DIR)/%.cpp
	@mkdir -p $(BUILD)
	$(CXX) $(CXXFLAGS) -Wno-sign-compare -Wno-array-bounds -Wno-unknown-pragmas -c $< -o $@

$(BUILD)/cec_hyb_gen: cec_hyb_gen.cpp cec_art_detect.hpp cec_art_pre.hpp cec_sweep_core.hpp cec_wire.hpp cec_cdcl.hpp cec_sim_cut.hpp $(ARISCA_OBJ)
	@mkdir -p $(BUILD)
	$(CXX) $(CXXFLAGS) -I$(ARISCA_DIR) cec_hyb_gen.cpp $(ARISCA_OBJ) -o $@

clean:
	rm -rf $(BUILD)
