CXX      ?= g++
CXXFLAGS ?= -std=c++20 -O3 -Wall -Wextra -Werror
BUILD    ?= /tmp/cec_tools_build

.PHONY: all clean

all: $(BUILD)/cec_sweep_gen

$(BUILD)/cec_sweep_gen: cec_sweep_gen.cpp cec_wire.hpp cec_cdcl.hpp cec_sim_cut.hpp
	@mkdir -p $(BUILD)
	$(CXX) $(CXXFLAGS) cec_sweep_gen.cpp -o $@

clean:
	rm -rf $(BUILD)
