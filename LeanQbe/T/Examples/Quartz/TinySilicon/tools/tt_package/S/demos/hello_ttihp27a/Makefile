# Standalone bare-metal firmware Makefile for TV0Bio-Harvard (TTIHP27a)
# Links against ../sdk/tv0bio.ld (Opt 9 C1 2 MB XIP + 512 B DTCM guards).
#
# Usage:
#   make                                  # builds into ./build/
#   make BUILD_DIR=/tmp/hello_ttihp27a    # out-of-tree build (keeps repo clean)
#   make TV0BIO_SLOW_SPI=1                # conservative /4 QSPI divider for bring-up
#   make CLANG=clang LLD=ld.lld           # override toolchain executables

NAME      ?= hello_ttihp27a
SDK_DIR   ?= ../sdk
BUILD_DIR ?= build
OPT       ?= -Os
HEX_PAD   ?= 4096

CLANG   ?= $(if $(TV0BIO_CLANG_DIR),$(TV0BIO_CLANG_DIR)/clang,clang)
LLD     ?= $(if $(TV0BIO_CLANG_DIR),$(TV0BIO_CLANG_DIR)/ld.lld,ld.lld)
OBJCOPY ?= $(if $(TV0BIO_CLANG_DIR),$(TV0BIO_CLANG_DIR)/llvm-objcopy,llvm-objcopy)
SIZE    ?= $(if $(TV0BIO_CLANG_DIR),$(TV0BIO_CLANG_DIR)/llvm-size,llvm-size)
OBJDUMP ?= $(if $(TV0BIO_CLANG_DIR),$(TV0BIO_CLANG_DIR)/llvm-objdump,llvm-objdump)

MARCH := rv32emc_zcb_zba_zbb_zbs_zbkb_zbkc_zicond_zifencei
CFLAGS := --target=riscv32 -march=$(MARCH) -mabi=ilp32e $(OPT) \
          -ffreestanding -nostdlib -fno-builtin -fno-exceptions \
          -fno-asynchronous-unwind-tables -ffunction-sections -fdata-sections \
          -mno-relax -Wall -Wextra -Wno-unused-function -I$(SDK_DIR) $(EXTRA_CFLAGS)

ifeq ($(TV0BIO_SLOW_SPI),1)
CFLAGS += -DTV0BIO_SLOW_SPI=1
endif

OBJS := $(BUILD_DIR)/crt0.o $(BUILD_DIR)/main.o $(BUILD_DIR)/compiler_rt.o
ELF  := $(BUILD_DIR)/$(NAME).elf
BIN  := $(BUILD_DIR)/$(NAME).bin
HEX  := $(BUILD_DIR)/$(NAME).hex
DIS  := $(BUILD_DIR)/$(NAME).dis

.PHONY: all clean size dis

all: $(ELF) $(BIN) $(HEX) $(DIS) size

$(BUILD_DIR):
	mkdir -p $(BUILD_DIR)

$(BUILD_DIR)/crt0.o: $(SDK_DIR)/crt0.S | $(BUILD_DIR)
	$(CLANG) $(CFLAGS) -c $< -o $@

$(BUILD_DIR)/compiler_rt.o: $(SDK_DIR)/compiler_rt.c | $(BUILD_DIR)
	$(CLANG) $(CFLAGS) -c $< -o $@

$(BUILD_DIR)/main.o: main.c $(SDK_DIR)/tv0bio.h | $(BUILD_DIR)
	$(CLANG) $(CFLAGS) -c $< -o $@

$(ELF): $(OBJS) $(SDK_DIR)/tv0bio.ld
	$(LLD) -m elf32lriscv --gc-sections -T $(SDK_DIR)/tv0bio.ld $(OBJS) -o $@

$(BIN): $(ELF)
	$(OBJCOPY) -O binary $< $@

$(HEX): $(BIN)
	python3 -c 'import pathlib, sys; raw = pathlib.Path(sys.argv[1]).read_bytes(); pad = max(int(sys.argv[3]), ((len(raw)+255)//256)*256); data = raw + b"\x00"*(pad - len(raw)); pathlib.Path(sys.argv[2]).write_text("\n".join(f"{b:02x}" for b in data) + "\n")' $< $@ $(HEX_PAD)

$(DIS): $(ELF)
	$(OBJDUMP) -d -M no-aliases --mattr=+m,+c,+zcb,+zba,+zbb,+zbs,+zbkb,+zbkc,+zicond,+zifencei $< > $@

size: $(ELF)
	$(SIZE) -A $(ELF)

dis: $(DIS)
	@echo "Disassembly written to $(DIS)"

clean:
	rm -rf $(BUILD_DIR)
