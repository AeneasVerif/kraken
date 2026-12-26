# Makefile — Freestanding RV32IMAC ESP32-C5HF4 Bootloader, Partition Table, Per-Board Apps & ASan Tests

BIN_DIR     := ../../bin
BUILD_DIR   := build
CLANG       := $(BIN_DIR)/clang
LLD         := $(BIN_DIR)/ld.lld
HOST_CLANG  := clang
PYTHON      := python3

WARN_FLAGS  := -Wall -Wextra -Werror -Wconversion -Wsign-conversion -Wshadow -Wmissing-prototypes
RV32_FLAGS  := --target=riscv32 -march=rv32imac -mabi=ilp32 -Os $(WARN_FLAGS) \
               -ffreestanding -nostdlib -fno-builtin -ffunction-sections -fdata-sections -I.

BL_ELF      := $(BUILD_DIR)/c5_2nd_stage_bootloader.elf
APP_ELF     := $(BUILD_DIR)/c5_companion_firmware.elf
APP_B2_ELF  := $(BUILD_DIR)/c5_companion_b2_ttink.elf
APP_B1_ELF  := $(BUILD_DIR)/c5_companion_b1_baoink.elf
BL_BIN      := $(BUILD_DIR)/c5_2nd_stage_bootloader.bin
PART_BIN    := $(BUILD_DIR)/partition_table.bin
APP_BIN     := $(BUILD_DIR)/c5_companion_firmware.bin
TEST_BIN    := $(BUILD_DIR)/test_c5_tt_boot_mux

.PHONY: all firmware test verify clean

all: firmware test

$(BUILD_DIR):
	mkdir -p $(BUILD_DIR)

$(BUILD_DIR)/c5_bootloader_crt0.o: c5_bootloader_crt0.S | $(BUILD_DIR)
	$(CLANG) --target=riscv32 -march=rv32imac -mabi=ilp32 -Wall -Wextra -Werror -c $< -o $@

$(BUILD_DIR)/c5_bootloader_2nd_stage.o: c5_bootloader_2nd_stage.c c5_tt_boot_mux.h | $(BUILD_DIR)
	$(CLANG) $(RV32_FLAGS) -c $< -o $@

$(BL_ELF): $(BUILD_DIR)/c5_bootloader_crt0.o $(BUILD_DIR)/c5_bootloader_2nd_stage.o c5_bootloader_2nd_stage.ld
	$(LLD) -m elf32lriscv --gc-sections -T c5_bootloader_2nd_stage.ld \
		$(BUILD_DIR)/c5_bootloader_crt0.o $(BUILD_DIR)/c5_bootloader_2nd_stage.o -o $@

$(BUILD_DIR)/c5_crt0.o: c5_crt0.S | $(BUILD_DIR)
	$(CLANG) --target=riscv32 -march=rv32imac -mabi=ilp32 -Wall -Wextra -Werror -c $< -o $@

$(BUILD_DIR)/c5_tt_boot_mux.o: c5_tt_boot_mux.c c5_tt_boot_mux.h | $(BUILD_DIR)
	$(CLANG) $(RV32_FLAGS) -c $< -o $@

$(BUILD_DIR)/c5_hal_espidf_radio.o: c5_hal_espidf_radio.c c5_tt_boot_mux.h | $(BUILD_DIR)
	$(CLANG) $(RV32_FLAGS) -c $< -o $@

$(BUILD_DIR)/c5_app_main.o: c5_app_main.c c5_tt_boot_mux.h | $(BUILD_DIR)
	$(CLANG) $(RV32_FLAGS) -DC5_TARGET_BOARD=2 -c $< -o $@

$(BUILD_DIR)/c5_app_main_b1.o: c5_app_main.c c5_tt_boot_mux.h | $(BUILD_DIR)
	$(CLANG) $(RV32_FLAGS) -DC5_TARGET_BOARD=1 -c $< -o $@

$(APP_ELF): $(BUILD_DIR)/c5_crt0.o $(BUILD_DIR)/c5_tt_boot_mux.o $(BUILD_DIR)/c5_hal_espidf_radio.o $(BUILD_DIR)/c5_app_main.o c5_companion.ld
	$(LLD) -m elf32lriscv --gc-sections -T c5_companion.ld \
		$(BUILD_DIR)/c5_crt0.o $(BUILD_DIR)/c5_tt_boot_mux.o $(BUILD_DIR)/c5_hal_espidf_radio.o $(BUILD_DIR)/c5_app_main.o -o $@
	cp -f $@ $(APP_B2_ELF)

$(APP_B1_ELF): $(BUILD_DIR)/c5_crt0.o $(BUILD_DIR)/c5_tt_boot_mux.o $(BUILD_DIR)/c5_hal_espidf_radio.o $(BUILD_DIR)/c5_app_main_b1.o c5_companion.ld
	$(LLD) -m elf32lriscv --gc-sections -T c5_companion.ld \
		$(BUILD_DIR)/c5_crt0.o $(BUILD_DIR)/c5_tt_boot_mux.o $(BUILD_DIR)/c5_hal_espidf_radio.o $(BUILD_DIR)/c5_app_main_b1.o -o $@

firmware: $(BL_ELF) $(APP_ELF) $(APP_B1_ELF) pack_esp32c5_image.py
	$(PYTHON) pack_esp32c5_image.py --bootloader-elf $(BL_ELF) --app-elf $(APP_ELF) --app-b1-elf $(APP_B1_ELF) --out-dir $(BUILD_DIR)

$(TEST_BIN): c5_tt_boot_mux.c c5_hal_espidf_radio.c c5_app_main.c test_c5_tt_boot_mux.c c5_tt_boot_mux.h | $(BUILD_DIR)
	$(HOST_CLANG) -O2 -g $(WARN_FLAGS) -DC5_TARGET_BOARD=2 -fsanitize=address,undefined -I. \
		c5_tt_boot_mux.c c5_hal_espidf_radio.c c5_app_main.c test_c5_tt_boot_mux.c -o $@

test: $(TEST_BIN)
	./$(TEST_BIN)

verify:
	$(PYTHON) build_and_verify_c5.py

clean:
	rm -rf $(BUILD_DIR)
