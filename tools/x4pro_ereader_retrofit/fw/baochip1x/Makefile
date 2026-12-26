# Makefile — Baochip-1x Two-Hop Signed Stage-A (`0x6006_0000`), Stage-B (`0x6006_8000`) & Host ASan+UBSan Suite

.DELETE_ON_ERROR:

PROJ_ROOT := /usr/local/google/home/andreser/.gemini/jetski/scratch/baochip_ttihp27a_ereader_pcb
BIN       := $(PROJ_ROOT)/bin
CC_RV32   := $(BIN)/clang
LD_RV32   := $(BIN)/ld.lld
OBJCOPY   := $(BIN)/llvm-objcopy
SIZE      := $(BIN)/llvm-size
OBJDUMP   := $(BIN)/llvm-objdump
CC_HOST   := clang

# Two-Tier External Signing Key Guard (Closes R1-H13, R2K-H1b, R2K-L2 (3)-(4) & R1-L23r):
#   ZERO silent default simulation-key fallback! On ALL non-`clean` invocations (including
#   direct file goals like `make bao_boot0_rom.elf`), caller MUST explicitly pass:
#     BAO_STAGE_A_SIGN_KEY_FILE=/path/to/boot1_dev_or_oem_key.json
#     BAO_STAGE_B_SIGN_KEY_FILE=/path/to/project_hsm_x4p1_key.json
BAO_STAGE_A_SIGN_KEY_FILE ?=
BAO_STAGE_B_SIGN_KEY_FILE ?=

NON_CLEAN_GOALS := $(strip $(filter-out clean,$(MAKECMDGOALS)))
ifeq ($(strip $(MAKECMDGOALS)),)
  CHECK_SIGN_KEYS := 1
else ifneq ($(NON_CLEAN_GOALS),)
  CHECK_SIGN_KEYS := 1
else
  CHECK_SIGN_KEYS := 0
endif

ifeq ($(CHECK_SIGN_KEYS),1)
ifeq ($(strip $(BAO_STAGE_A_SIGN_KEY_FILE)),)
$(error BAO_STAGE_A_SIGN_KEY_FILE must be explicitly set to an external Stage-A (boot1 Slot 3 dev or OEM) key JSON; for CI simulation run `python3 build_and_verify.py --dev-sim-keys`)
endif
ifeq ($(strip $(BAO_STAGE_B_SIGN_KEY_FILE)),)
$(error BAO_STAGE_B_SIGN_KEY_FILE must be explicitly set to an external Stage-B ("x4p1" HSM) key JSON; for CI simulation run `python3 build_and_verify.py --dev-sim-keys`)
endif
endif

WARN_STRICT := -Wall -Wextra -Werror -Wconversion -Wsign-conversion -Wshadow -Wmissing-prototypes
RV32_FLAGS  := --target=riscv32 -march=rv32imac -mabi=ilp32 -Os $(WARN_STRICT) \
               -ffreestanding -nostdlib -fno-builtin -ffunction-sections -fdata-sections -I.
HOST_FLAGS  := -O2 -g $(WARN_STRICT) -fsanitize=address,undefined -DBAO_HOST_MOCK=1 -I.

DRIVER_SRCS := bao_ed25519.c \
               bao_boot_stage.c \
               bao_boot0_rom.c \
               bao_epd_driver.c \
               bao_i2c_sensors.c \
               bao_sd_spi_bio_dma.c \
               bao_usb_msc_udc.c \
               bao_fat32.c \
               bao_frontlight_wifi_companion.c \
               bao_ereader_policy.c \
               bao_x4p_main.c

# Stage-B excludes `bao_boot0_rom.o` & `BAO_BUILDING_BOOT0_ROM` RRAM-writer routines completely!
FW_OBJS := build/bao_x4p_crt0.o \
           build/bao_verified_kernels.o \
           build/bao_x4p_runtime.o \
           build/bao_ed25519.o \
           build/bao_boot_stage.o \
           build/bao_epd_driver.o \
           build/bao_i2c_sensors.o \
           build/bao_sd_spi_bio_dma.o \
           build/bao_usb_msc_udc.o \
           build/bao_fat32.o \
           build/bao_frontlight_wifi_companion.o \
           build/bao_ereader_policy.o \
           build/bao_x4p_main.o

BOOT0_OBJS := build/bao_boot0_crt0.o \
              build/bao_verified_kernels.o \
              build/bao_x4p_runtime.o \
              build/bao_ed25519.o \
              build/bao_boot_stage_boot0.o \
              build/bao_boot0_rom_entry.o \
              build/bao_epd_driver.o \
              build/bao_i2c_sensors.o \
              build/bao_sd_spi_bio_dma.o \
              build/bao_usb_msc_udc.o \
              build/bao_frontlight_wifi_companion.o

.PHONY: all boot0 firmware sign release test verify clean

all: boot0 firmware test

sign: firmware

release: all

build:
	mkdir -p build

build/bao_x4p_crt0.o: bao_x4p_crt0.S | build
	$(CC_RV32) --target=riscv32 -march=rv32imac -mabi=ilp32 -Wall -Wextra -Werror -c $< -o $@

build/bao_boot0_crt0.o: bao_boot0_crt0.S | build
	$(CC_RV32) --target=riscv32 -march=rv32imac -mabi=ilp32 -Wall -Wextra -Werror -c $< -o $@

build/bao_verified_kernels.o: bao_verified_kernels.S | build
	$(CC_RV32) --target=riscv32 -march=rv32imac -mabi=ilp32 -Wall -Wextra -Werror -c $< -o $@

build/bao_boot_stage_boot0.o: bao_boot_stage.c bao_boot_stage.h bao_x4p_regs.h bao_x4p_board.h | build
	$(CC_RV32) $(RV32_FLAGS) -DBAO_BUILDING_BOOT0_ROM=1 -c $< -o $@

build/bao_boot0_rom_entry.o: bao_boot0_rom.c bao_boot0_rom.h bao_boot_stage.h | build
	$(CC_RV32) $(RV32_FLAGS) -DBAO_BUILDING_BOOT0_ROM=1 -c $< -o $@

build/%.o: %.c bao_x4p_regs.h bao_x4p_board.h bao_verified_kernels.h ../common_cw2017_regs.h | build
	$(CC_RV32) $(RV32_FLAGS) -c $< -o $@

# Atomic Stage-A Link & Two-Hop Sign (`R2K-L2 (3)`):
#   Writes unsigned flat image ONLY to `build/bao_boot0_rom.unsigned.bin`, signs into
#   `build/bao_boot0_rom.bin.tmp`, patches `.boot_sig` in `$@`, atomically renames to
#   `bao_boot0_rom.bin`, and deletes `*.unsigned.bin`!
bao_boot0_rom.elf: $(BOOT0_OBJS) bao_boot0.ld sign_bao_image.py | build
	rm -f bao_boot0_rom.bin build/bao_boot0_rom.unsigned.bin build/bao_boot0_rom.bin.tmp
	$(LD_RV32) -m elf32lriscv --gc-sections -T bao_boot0.ld $(BOOT0_OBJS) -o $@
	$(OBJCOPY) -O binary $@ build/bao_boot0_rom.unsigned.bin
	python3 sign_bao_image.py \
		--function-code loader \
		--signing-key-file "$(BAO_STAGE_A_SIGN_KEY_FILE)" \
		--embed-pubkey-file "$(BAO_STAGE_B_SIGN_KEY_FILE)" \
		--embed-pubkey-tag x4p1 \
		--in-bin build/bao_boot0_rom.unsigned.bin \
		--out-bin build/bao_boot0_rom.bin.tmp \
		--sig-out build/bao_boot0_sig.bin \
		--elf $@ \
		--objcopy $(OBJCOPY)
	mv -f build/bao_boot0_rom.bin.tmp bao_boot0_rom.bin
	rm -f build/bao_boot0_rom.unsigned.bin
	$(SIZE) -A $@
	$(SIZE) $@

bao_boot0_rom.bin: bao_boot0_rom.elf
	@test -f $@ || (rm -f $< && $(MAKE) BAO_STAGE_A_SIGN_KEY_FILE="$(BAO_STAGE_A_SIGN_KEY_FILE)" BAO_STAGE_B_SIGN_KEY_FILE="$(BAO_STAGE_B_SIGN_KEY_FILE)" $<)

# Atomic Stage-B Link & HSM Sign (`R2K-L2 (3)`):
#   Writes unsigned flat image ONLY to `build/bao_x4p_firmware.unsigned.bin`, signs into
#   `build/bao_x4p_firmware.bin.tmp` & `build/bao_x4p_firmware_signed.bin.tmp`, patches
#   `.boot_sig` in `$@`, atomically renames to release `.bin`s, and deletes `*.unsigned.bin`!
bao_x4p_firmware.elf: $(FW_OBJS) bao_x4p.ld sign_bao_image.py | build
	rm -f bao_x4p_firmware.bin bao_x4p_firmware_signed.bin build/bao_x4p_firmware.unsigned.bin build/bao_x4p_firmware.bin.tmp build/bao_x4p_firmware_signed.bin.tmp
	$(LD_RV32) -m elf32lriscv --gc-sections -T bao_x4p.ld $(FW_OBJS) -o $@
	$(OBJCOPY) -O binary $@ build/bao_x4p_firmware.unsigned.bin
	python3 sign_bao_image.py \
		--function-code app \
		--signing-key-file "$(BAO_STAGE_B_SIGN_KEY_FILE)" \
		--embed-pubkey-file "$(BAO_STAGE_B_SIGN_KEY_FILE)" \
		--embed-pubkey-tag x4p1 \
		--in-bin build/bao_x4p_firmware.unsigned.bin \
		--out-bin build/bao_x4p_firmware.bin.tmp \
		--signed-bin build/bao_x4p_firmware_signed.bin.tmp \
		--sig-out build/bao_boot_sig.bin \
		--elf $@ \
		--objcopy $(OBJCOPY)
	mv -f build/bao_x4p_firmware.bin.tmp bao_x4p_firmware.bin
	mv -f build/bao_x4p_firmware_signed.bin.tmp bao_x4p_firmware_signed.bin
	rm -f build/bao_x4p_firmware.unsigned.bin
	$(SIZE) -A $@
	$(SIZE) $@

bao_x4p_firmware.bin: bao_x4p_firmware.elf
	@test -f $@ || (rm -f $< && $(MAKE) BAO_STAGE_A_SIGN_KEY_FILE="$(BAO_STAGE_A_SIGN_KEY_FILE)" BAO_STAGE_B_SIGN_KEY_FILE="$(BAO_STAGE_B_SIGN_KEY_FILE)" $<)

boot0: bao_boot0_rom.elf bao_boot0_rom.bin

firmware: bao_boot0_rom.elf bao_boot0_rom.bin bao_x4p_firmware.elf bao_x4p_firmware.bin

build/test_bao_x4p_drivers: $(DRIVER_SRCS) test_bao_x4p_drivers.c bao_x4p_regs.h bao_x4p_board.h bao_verified_kernels.h ../common_cw2017_regs.h | build
	$(CC_HOST) $(HOST_FLAGS) $(DRIVER_SRCS) test_bao_x4p_drivers.c -o $@

test: firmware build/test_bao_x4p_drivers
	./build/test_bao_x4p_drivers

verify:
	BAO_STAGE_A_SIGN_KEY_FILE="$(BAO_STAGE_A_SIGN_KEY_FILE)" BAO_STAGE_B_SIGN_KEY_FILE="$(BAO_STAGE_B_SIGN_KEY_FILE)" python3 build_and_verify.py

clean:
	rm -rf build bao_boot0_rom.elf bao_boot0_rom.bin bao_x4p_firmware.elf bao_x4p_firmware.bin bao_x4p_firmware_signed.bin
