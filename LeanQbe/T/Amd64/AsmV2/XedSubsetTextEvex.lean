module

/-!
# XED Verbatim Subset: AVX-512F 512-Bit EVEX (`XedSubsetTextEvex`)

Verbatim `AVX512F_512` (`BCRC=0`) instruction blocks extracted directly from
`third_party/xed-v2026.08.23/dgen/all-dec-instructions.txt`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.AsmV2

@[expose] def xedBlocksVecEvexMoveRaw : List (String × List String) := [
  ("VMOVDQU32", [
    "{",
    "ICLASS:      VMOVDQU32",
    "CPL:         3",
    "CATEGORY:    DATAXFER",
    "EXTENSION:   AVX512EVEX",
    "ISA_SET:     AVX512F_512",
    "EXCEPTIONS:     AVX512-E4",
    "REAL_OPCODE: Y",
    "ATTRIBUTES:  MASKOP_EVEX",
    ("PATTERN:    EVV 0x6F VF3 V0F MOD[0b11] MOD=3 BCRC=0 UBIT=1 REG[rrr"
      ++ "] RM[nnn]  VL512  W0  NOEVSR"),
    "OPERANDS:    REG0=ZMM_R3():w:zu32 REG1=MASK1():r:mskw:TXT=ZEROSTR REG2=ZMM_B3():r:zu32",
    "IFORM:       VMOVDQU32_ZMMu32_MASKmskw_ZMMu32_AVX512",
    "}"
  ]),
  ("VMOVDQU32", [
    "{",
    "ICLASS:      VMOVDQU32",
    "CPL:         3",
    "CATEGORY:    DATAXFER",
    "EXTENSION:   AVX512EVEX",
    "ISA_SET:     AVX512F_512",
    "EXCEPTIONS:     AVX512-E4",
    "REAL_OPCODE: Y",
    "ATTRIBUTES:  MEMORY_FAULT_SUPPRESSION MASKOP_EVEX DISP8_FULLMEM",
    ("PATTERN:    EVV 0x6F VF3 V0F MOD[mm] MOD!=3 UBIT=1 REG[rrr] RM[nnn"
      ++ "] BCRC=0 MODRM()  VL512  W0  NOEVSR  ESIZE_32_BITS() NELEM_FULLMEM"
      ++ "()"),
    "OPERANDS:    REG0=ZMM_R3():w:zu32 REG1=MASK1():r:mskw:TXT=ZEROSTR MEM0:r:zd:u32",
    "IFORM:       VMOVDQU32_ZMMu32_MASKmskw_MEMu32_AVX512",
    "}"
  ]),
  ("VMOVDQU32", [
    "{",
    "ICLASS:      VMOVDQU32",
    "CPL:         3",
    "CATEGORY:    DATAXFER",
    "EXTENSION:   AVX512EVEX",
    "ISA_SET:     AVX512F_512",
    "EXCEPTIONS:     AVX512-E4",
    "REAL_OPCODE: Y",
    "ATTRIBUTES:  MEMORY_FAULT_SUPPRESSION MASKOP_EVEX DISP8_FULLMEM",
    ("PATTERN:    EVV 0x7F VF3 V0F MOD[mm] MOD!=3 UBIT=1 REG[rrr] RM[nnn"
      ++ "] BCRC=0 MODRM()  VL512  W0  NOEVSR  ZEROING=0  ESIZE_32_BITS() NE"
      ++ "LEM_FULLMEM()"),
    "OPERANDS:    MEM0:w:zd:u32 REG0=MASK1():r:mskw REG1=ZMM_R3():r:zu32",
    "IFORM:       VMOVDQU32_MEMu32_MASKmskw_ZMMu32_AVX512",
    "}"
  ]),
  ("VMOVUPD", [
    "{",
    "ICLASS:      VMOVUPD",
    "CPL:         3",
    "CATEGORY:    DATAXFER",
    "EXTENSION:   AVX512EVEX",
    "ISA_SET:     AVX512F_512",
    "EXCEPTIONS:     AVX512-E4",
    "REAL_OPCODE: Y",
    "ATTRIBUTES:  MASKOP_EVEX",
    ("PATTERN:    EVV 0x10 V66 V0F MOD[0b11] MOD=3 BCRC=0 UBIT=1 REG[rrr"
      ++ "] RM[nnn]  VL512  W1  NOEVSR"),
    "OPERANDS:    REG0=ZMM_R3():w:zf64 REG1=MASK1():r:mskw:TXT=ZEROSTR REG2=ZMM_B3():r:zf64",
    "IFORM:       VMOVUPD_ZMMf64_MASKmskw_ZMMf64_AVX512",
    "}"
  ]),
  ("VMOVUPD", [
    "{",
    "ICLASS:      VMOVUPD",
    "CPL:         3",
    "CATEGORY:    DATAXFER",
    "EXTENSION:   AVX512EVEX",
    "ISA_SET:     AVX512F_512",
    "EXCEPTIONS:     AVX512-E4",
    "REAL_OPCODE: Y",
    "ATTRIBUTES:  MEMORY_FAULT_SUPPRESSION MASKOP_EVEX DISP8_FULLMEM",
    ("PATTERN:    EVV 0x10 V66 V0F MOD[mm] MOD!=3 UBIT=1 REG[rrr] RM[nnn"
      ++ "] BCRC=0 MODRM()  VL512  W1  NOEVSR  ESIZE_64_BITS() NELEM_FULLMEM"
      ++ "()"),
    "OPERANDS:    REG0=ZMM_R3():w:zf64 REG1=MASK1():r:mskw:TXT=ZEROSTR MEM0:r:zd:f64",
    "IFORM:       VMOVUPD_ZMMf64_MASKmskw_MEMf64_AVX512",
    "}"
  ]),
  ("VMOVUPD", [
    "{",
    "ICLASS:      VMOVUPD",
    "CPL:         3",
    "CATEGORY:    DATAXFER",
    "EXTENSION:   AVX512EVEX",
    "ISA_SET:     AVX512F_512",
    "EXCEPTIONS:     AVX512-E4",
    "REAL_OPCODE: Y",
    "ATTRIBUTES:  MEMORY_FAULT_SUPPRESSION MASKOP_EVEX DISP8_FULLMEM",
    ("PATTERN:    EVV 0x11 V66 V0F MOD[mm] MOD!=3 UBIT=1 REG[rrr] RM[nnn"
      ++ "] BCRC=0 MODRM()  VL512  W1  NOEVSR  ZEROING=0  ESIZE_64_BITS() NE"
      ++ "LEM_FULLMEM()"),
    "OPERANDS:    MEM0:w:zd:f64 REG0=MASK1():r:mskw REG1=ZMM_R3():r:zf64",
    "IFORM:       VMOVUPD_MEMf64_MASKmskw_ZMMf64_AVX512",
    "}"
  ]),
  ("VADDPD", [
    "{",
    "ICLASS:      VADDPD",
    "CPL:         3",
    "CATEGORY:    AVX512",
    "EXTENSION:   AVX512EVEX",
    "ISA_SET:     AVX512F_512",
    "EXCEPTIONS:     AVX512-E2",
    "REAL_OPCODE: Y",
    "ATTRIBUTES:  MASKOP_EVEX MXCSR",
    "PATTERN:    EVV 0x58 V66 V0F MOD[0b11] MOD=3 BCRC=0 UBIT=1 REG[rrr] RM[nnn]  VL512  W1",
    ("OPERANDS:    REG0=ZMM_R3():w:zf64 REG1=MASK1():r:mskw:TXT=ZEROSTR "
      ++ "REG2=ZMM_N3():r:zf64 REG3=ZMM_B3():r:zf64"),
    "IFORM:       VADDPD_ZMMf64_MASKmskw_ZMMf64_ZMMf64_AVX512",
    "}"
  ]),
  ("VADDPD", [
    "{",
    "ICLASS:      VADDPD",
    "CPL:         3",
    "CATEGORY:    AVX512",
    "EXTENSION:   AVX512EVEX",
    "ISA_SET:     AVX512F_512",
    "EXCEPTIONS:     AVX512-E2",
    "REAL_OPCODE: Y",
    "ATTRIBUTES:  MEMORY_FAULT_SUPPRESSION MASKOP_EVEX DISP8_FULL MXCSR BROADCAST_ENABLED",
    ("PATTERN:    EVV 0x58 V66 V0F MOD[mm] MOD!=3 UBIT=1 REG[rrr] RM[nnn"
      ++ "]  MODRM()  VL512  W1    ESIZE_64_BITS() NELEM_FULL()"),
    ("OPERANDS:    REG0=ZMM_R3():w:zf64 REG1=MASK1():r:mskw:TXT=ZEROSTR "
      ++ "REG2=ZMM_N3():r:zf64 MEM0:r:vv:f64:TXT=BCASTSTR"),
    "IFORM:       VADDPD_ZMMf64_MASKmskw_ZMMf64_MEMf64_AVX512",
    "}"
  ]),
  ("VSUBPD", [
    "{",
    "ICLASS:      VSUBPD",
    "CPL:         3",
    "CATEGORY:    AVX512",
    "EXTENSION:   AVX512EVEX",
    "ISA_SET:     AVX512F_512",
    "EXCEPTIONS:     AVX512-E2",
    "REAL_OPCODE: Y",
    "ATTRIBUTES:  MASKOP_EVEX MXCSR",
    "PATTERN:    EVV 0x5C V66 V0F MOD[0b11] MOD=3 BCRC=0 UBIT=1 REG[rrr] RM[nnn]  VL512  W1",
    ("OPERANDS:    REG0=ZMM_R3():w:zf64 REG1=MASK1():r:mskw:TXT=ZEROSTR "
      ++ "REG2=ZMM_N3():r:zf64 REG3=ZMM_B3():r:zf64"),
    "IFORM:       VSUBPD_ZMMf64_MASKmskw_ZMMf64_ZMMf64_AVX512",
    "}"
  ]),
  ("VSUBPD", [
    "{",
    "ICLASS:      VSUBPD",
    "CPL:         3",
    "CATEGORY:    AVX512",
    "EXTENSION:   AVX512EVEX",
    "ISA_SET:     AVX512F_512",
    "EXCEPTIONS:     AVX512-E2",
    "REAL_OPCODE: Y",
    "ATTRIBUTES:  MEMORY_FAULT_SUPPRESSION MASKOP_EVEX DISP8_FULL MXCSR BROADCAST_ENABLED",
    ("PATTERN:    EVV 0x5C V66 V0F MOD[mm] MOD!=3 UBIT=1 REG[rrr] RM[nnn"
      ++ "]  MODRM()  VL512  W1    ESIZE_64_BITS() NELEM_FULL()"),
    ("OPERANDS:    REG0=ZMM_R3():w:zf64 REG1=MASK1():r:mskw:TXT=ZEROSTR "
      ++ "REG2=ZMM_N3():r:zf64 MEM0:r:vv:f64:TXT=BCASTSTR"),
    "IFORM:       VSUBPD_ZMMf64_MASKmskw_ZMMf64_MEMf64_AVX512",
    "}"
  ]),
  ("VMULPD", [
    "{",
    "ICLASS:      VMULPD",
    "CPL:         3",
    "CATEGORY:    AVX512",
    "EXTENSION:   AVX512EVEX",
    "ISA_SET:     AVX512F_512",
    "EXCEPTIONS:     AVX512-E2",
    "REAL_OPCODE: Y",
    "ATTRIBUTES:  MASKOP_EVEX MXCSR",
    "PATTERN:    EVV 0x59 V66 V0F MOD[0b11] MOD=3 BCRC=0 UBIT=1 REG[rrr] RM[nnn]  VL512  W1",
    ("OPERANDS:    REG0=ZMM_R3():w:zf64 REG1=MASK1():r:mskw:TXT=ZEROSTR "
      ++ "REG2=ZMM_N3():r:zf64 REG3=ZMM_B3():r:zf64"),
    "IFORM:       VMULPD_ZMMf64_MASKmskw_ZMMf64_ZMMf64_AVX512",
    "}"
  ]),
  ("VMULPD", [
    "{",
    "ICLASS:      VMULPD",
    "CPL:         3",
    "CATEGORY:    AVX512",
    "EXTENSION:   AVX512EVEX",
    "ISA_SET:     AVX512F_512",
    "EXCEPTIONS:     AVX512-E2",
    "REAL_OPCODE: Y",
    "ATTRIBUTES:  MEMORY_FAULT_SUPPRESSION MASKOP_EVEX DISP8_FULL MXCSR BROADCAST_ENABLED",
    ("PATTERN:    EVV 0x59 V66 V0F MOD[mm] MOD!=3 UBIT=1 REG[rrr] RM[nnn"
      ++ "]  MODRM()  VL512  W1    ESIZE_64_BITS() NELEM_FULL()"),
    ("OPERANDS:    REG0=ZMM_R3():w:zf64 REG1=MASK1():r:mskw:TXT=ZEROSTR "
      ++ "REG2=ZMM_N3():r:zf64 MEM0:r:vv:f64:TXT=BCASTSTR"),
    "IFORM:       VMULPD_ZMMf64_MASKmskw_ZMMf64_MEMf64_AVX512",
    "}"
  ]),
  ("VFMADD231PD", [
    "{",
    "ICLASS:      VFMADD231PD",
    "CPL:         3",
    "CATEGORY:    VFMA",
    "EXTENSION:   AVX512EVEX",
    "ISA_SET:     AVX512F_512",
    "EXCEPTIONS:     AVX512-E2",
    "REAL_OPCODE: Y",
    "ATTRIBUTES:  MASKOP_EVEX MXCSR",
    "PATTERN:    EVV 0xB8 V66 V0F38 MOD[0b11] MOD=3 BCRC=0 UBIT=1 REG[rrr] RM[nnn]  VL512  W1",
    ("OPERANDS:    REG0=ZMM_R3():rw:zf64 REG1=MASK1():r:mskw:TXT=ZEROSTR"
      ++ " REG2=ZMM_N3():r:zf64 REG3=ZMM_B3():r:zf64"),
    "IFORM:       VFMADD231PD_ZMMf64_MASKmskw_ZMMf64_ZMMf64_AVX512",
    "}"
  ]),
  ("VFMADD231PD", [
    "{",
    "ICLASS:      VFMADD231PD",
    "CPL:         3",
    "CATEGORY:    VFMA",
    "EXTENSION:   AVX512EVEX",
    "ISA_SET:     AVX512F_512",
    "EXCEPTIONS:     AVX512-E2",
    "REAL_OPCODE: Y",
    "ATTRIBUTES:  MEMORY_FAULT_SUPPRESSION MASKOP_EVEX DISP8_FULL MXCSR BROADCAST_ENABLED",
    ("PATTERN:    EVV 0xB8 V66 V0F38 MOD[mm] MOD!=3 UBIT=1 REG[rrr] RM[n"
      ++ "nn]  MODRM()  VL512  W1    ESIZE_64_BITS() NELEM_FULL()"),
    ("OPERANDS:    REG0=ZMM_R3():rw:zf64 REG1=MASK1():r:mskw:TXT=ZEROSTR"
      ++ " REG2=ZMM_N3():r:zf64 MEM0:r:vv:f64:TXT=BCASTSTR"),
    "IFORM:       VFMADD231PD_ZMMf64_MASKmskw_ZMMf64_MEMf64_AVX512",
    "}"
  ])
]

@[expose] def xedBlocksVecEvexArithRaw : List (String × List String) := [
  ("VBROADCASTSD", [
    "{",
    "ICLASS:      VBROADCASTSD",
    "CPL:         3",
    "CATEGORY:    BROADCAST",
    "EXTENSION:   AVX512EVEX",
    "ISA_SET:     AVX512F_512",
    "EXCEPTIONS:     AVX512-E6",
    "REAL_OPCODE: Y",
    "ATTRIBUTES:  MEMORY_FAULT_SUPPRESSION MASKOP_EVEX DISP8_TUPLE1",
    ("PATTERN:    EVV 0x19 V66 V0F38 MOD[mm] MOD!=3 UBIT=1 REG[rrr] RM[n"
      ++ "nn] BCRC=0 MODRM()  VL512  W1  NOEVSR  ESIZE_64_BITS() NELEM_ONE()"),
    ("OPERANDS:    REG0=ZMM_R3():w:zf64 REG1=MASK1():r:mskw:TXT=ZEROSTR "
      ++ "MEM0:r:q:f64 EMX_BROADCAST_1TO8_64"),
    "IFORM:       VBROADCASTSD_ZMMf64_MASKmskw_MEMf64_AVX512",
    "}"
  ]),
  ("VBROADCASTSD", [
    "{",
    "ICLASS:      VBROADCASTSD",
    "CPL:         3",
    "CATEGORY:    BROADCAST",
    "EXTENSION:   AVX512EVEX",
    "ISA_SET:     AVX512F_512",
    "EXCEPTIONS:     AVX512-E6",
    "REAL_OPCODE: Y",
    "ATTRIBUTES:  MASKOP_EVEX",
    ("PATTERN:    EVV 0x19 V66 V0F38 MOD[0b11] MOD=3 BCRC=0 UBIT=1 REG[r"
      ++ "rr] RM[nnn]  VL512  W1  NOEVSR"),
    ("OPERANDS:    REG0=ZMM_R3():w:zf64 REG1=MASK1():r:mskw:TXT=ZEROSTR "
      ++ "REG2=XMM_B3():r:dq:f64 EMX_BROADCAST_1TO8_64"),
    "IFORM:       VBROADCASTSD_ZMMf64_MASKmskw_XMMf64_AVX512",
    "}"
  ]),
  ("VPANDQ", [
    "{",
    "ICLASS:      VPANDQ",
    "CPL:         3",
    "CATEGORY:    LOGICAL",
    "EXTENSION:   AVX512EVEX",
    "ISA_SET:     AVX512F_512",
    "EXCEPTIONS:     AVX512-E4",
    "REAL_OPCODE: Y",
    "ATTRIBUTES:  MASKOP_EVEX",
    "PATTERN:    EVV 0xDB V66 V0F MOD[0b11] MOD=3 BCRC=0 UBIT=1 REG[rrr] RM[nnn]  VL512  W1",
    ("OPERANDS:    REG0=ZMM_R3():w:zu64 REG1=MASK1():r:mskw:TXT=ZEROSTR "
      ++ "REG2=ZMM_N3():r:zu64 REG3=ZMM_B3():r:zu64"),
    "IFORM:       VPANDQ_ZMMu64_MASKmskw_ZMMu64_ZMMu64_AVX512",
    "}"
  ]),
  ("VPANDQ", [
    "{",
    "ICLASS:      VPANDQ",
    "CPL:         3",
    "CATEGORY:    LOGICAL",
    "EXTENSION:   AVX512EVEX",
    "ISA_SET:     AVX512F_512",
    "EXCEPTIONS:     AVX512-E4",
    "REAL_OPCODE: Y",
    "ATTRIBUTES:  MEMORY_FAULT_SUPPRESSION MASKOP_EVEX DISP8_FULL BROADCAST_ENABLED",
    ("PATTERN:    EVV 0xDB V66 V0F MOD[mm] MOD!=3 UBIT=1 REG[rrr] RM[nnn"
      ++ "]  MODRM()  VL512  W1    ESIZE_64_BITS() NELEM_FULL()"),
    ("OPERANDS:    REG0=ZMM_R3():w:zu64 REG1=MASK1():r:mskw:TXT=ZEROSTR "
      ++ "REG2=ZMM_N3():r:zu64 MEM0:r:vv:u64:TXT=BCASTSTR"),
    "IFORM:       VPANDQ_ZMMu64_MASKmskw_ZMMu64_MEMu64_AVX512",
    "}"
  ]),
  ("VPXORQ", [
    "{",
    "ICLASS:      VPXORQ",
    "CPL:         3",
    "CATEGORY:    LOGICAL",
    "EXTENSION:   AVX512EVEX",
    "ISA_SET:     AVX512F_512",
    "EXCEPTIONS:     AVX512-E4",
    "REAL_OPCODE: Y",
    "ATTRIBUTES:  MASKOP_EVEX",
    "PATTERN:    EVV 0xEF V66 V0F MOD[0b11] MOD=3 BCRC=0 UBIT=1 REG[rrr] RM[nnn]  VL512  W1",
    ("OPERANDS:    REG0=ZMM_R3():w:zu64 REG1=MASK1():r:mskw:TXT=ZEROSTR "
      ++ "REG2=ZMM_N3():r:zu64 REG3=ZMM_B3():r:zu64"),
    "IFORM:       VPXORQ_ZMMu64_MASKmskw_ZMMu64_ZMMu64_AVX512",
    "}"
  ]),
  ("VPXORQ", [
    "{",
    "ICLASS:      VPXORQ",
    "CPL:         3",
    "CATEGORY:    LOGICAL",
    "EXTENSION:   AVX512EVEX",
    "ISA_SET:     AVX512F_512",
    "EXCEPTIONS:     AVX512-E4",
    "REAL_OPCODE: Y",
    "ATTRIBUTES:  MEMORY_FAULT_SUPPRESSION MASKOP_EVEX DISP8_FULL BROADCAST_ENABLED",
    ("PATTERN:    EVV 0xEF V66 V0F MOD[mm] MOD!=3 UBIT=1 REG[rrr] RM[nnn"
      ++ "]  MODRM()  VL512  W1    ESIZE_64_BITS() NELEM_FULL()"),
    ("OPERANDS:    REG0=ZMM_R3():w:zu64 REG1=MASK1():r:mskw:TXT=ZEROSTR "
      ++ "REG2=ZMM_N3():r:zu64 MEM0:r:vv:u64:TXT=BCASTSTR"),
    "IFORM:       VPXORQ_ZMMu64_MASKmskw_ZMMu64_MEMu64_AVX512",
    "}"
  ]),
  ("VPTERNLOGD", [
    "{",
    "ICLASS:      VPTERNLOGD",
    "CPL:         3",
    "CATEGORY:    LOGICAL",
    "EXTENSION:   AVX512EVEX",
    "ISA_SET:     AVX512F_512",
    "EXCEPTIONS:     AVX512-E4",
    "REAL_OPCODE: Y",
    "ATTRIBUTES:  MASKOP_EVEX",
    ("PATTERN:    EVV 0x25 V66 V0F3A MOD[0b11] MOD=3 BCRC=0 UBIT=1 REG[r"
      ++ "rr] RM[nnn]  VL512  W0   UIMM8()"),
    ("OPERANDS:    REG0=ZMM_R3():rw:zu32 REG1=MASK1():r:mskw:TXT=ZEROSTR"
      ++ " REG2=ZMM_N3():r:zu32 REG3=ZMM_B3():r:zu32 IMM0:r:b"),
    "IFORM:       VPTERNLOGD_ZMMu32_MASKmskw_ZMMu32_ZMMu32_IMM8_AVX512",
    "}"
  ]),
  ("VPTERNLOGD", [
    "{",
    "ICLASS:      VPTERNLOGD",
    "CPL:         3",
    "CATEGORY:    LOGICAL",
    "EXTENSION:   AVX512EVEX",
    "ISA_SET:     AVX512F_512",
    "EXCEPTIONS:     AVX512-E4",
    "REAL_OPCODE: Y",
    "ATTRIBUTES:  MEMORY_FAULT_SUPPRESSION MASKOP_EVEX DISP8_FULL BROADCAST_ENABLED",
    ("PATTERN:    EVV 0x25 V66 V0F3A MOD[mm] MOD!=3 UBIT=1 REG[rrr] RM[n"
      ++ "nn]  MODRM()  VL512  W0   UIMM8()  ESIZE_32_BITS() NELEM_FULL()"),
    ("OPERANDS:    REG0=ZMM_R3():rw:zu32 REG1=MASK1():r:mskw:TXT=ZEROSTR"
      ++ " REG2=ZMM_N3():r:zu32 MEM0:r:vv:u32:TXT=BCASTSTR IMM0:r:b"),
    "IFORM:       VPTERNLOGD_ZMMu32_MASKmskw_ZMMu32_MEMu32_IMM8_AVX512",
    "}"
  ]),
  ("VPSRLQ", [
    "{",
    "ICLASS:      VPSRLQ",
    "CPL:         3",
    "CATEGORY:    AVX512",
    "EXTENSION:   AVX512EVEX",
    "ISA_SET:     AVX512F_512",
    "EXCEPTIONS:     AVX512-E4",
    "REAL_OPCODE: Y",
    "ATTRIBUTES:  MASKOP_EVEX",
    ("PATTERN:    EVV 0x73 V66 V0F MOD[0b11] MOD=3 BCRC=0 UBIT=1 REG[0b0"
      ++ "10] RM[nnn]  VL512  W1   UIMM8()"),
    ("OPERANDS:    REG0=ZMM_N3():w:zu64 REG1=MASK1():r:mskw:TXT=ZEROSTR "
      ++ "REG2=ZMM_B3():r:zu64 IMM0:r:b"),
    "IFORM:       VPSRLQ_ZMMu64_MASKmskw_ZMMu64_IMM8_AVX512",
    "}"
  ]),
  ("VPSLLQ", [
    "{",
    "ICLASS:      VPSLLQ",
    "CPL:         3",
    "CATEGORY:    AVX512",
    "EXTENSION:   AVX512EVEX",
    "ISA_SET:     AVX512F_512",
    "EXCEPTIONS:     AVX512-E4",
    "REAL_OPCODE: Y",
    "ATTRIBUTES:  MASKOP_EVEX",
    ("PATTERN:    EVV 0x73 V66 V0F MOD[0b11] MOD=3 BCRC=0 UBIT=1 REG[0b1"
      ++ "10] RM[nnn]  VL512  W1   UIMM8()"),
    ("OPERANDS:    REG0=ZMM_N3():w:zu64 REG1=MASK1():r:mskw:TXT=ZEROSTR "
      ++ "REG2=ZMM_B3():r:zu64 IMM0:r:b"),
    "IFORM:       VPSLLQ_ZMMu64_MASKmskw_ZMMu64_IMM8_AVX512",
    "}"
  ]),
  ("VINSERTF64X4", [
    "{",
    "ICLASS:      VINSERTF64X4",
    "CPL:         3",
    "CATEGORY:    AVX512",
    "EXTENSION:   AVX512EVEX",
    "ISA_SET:     AVX512F_512",
    "EXCEPTIONS:     AVX512-E6NF",
    "REAL_OPCODE: Y",
    "ATTRIBUTES:  MASKOP_EVEX",
    ("PATTERN:    EVV 0x1A V66 V0F3A MOD[0b11] MOD=3 BCRC=0 UBIT=1 REG[r"
      ++ "rr] RM[nnn]  VL512  W1   UIMM8()"),
    ("OPERANDS:    REG0=ZMM_R3():w:zf64 REG1=MASK1():r:mskw:TXT=ZEROSTR "
      ++ "REG2=ZMM_N3():r:zf64 REG3=YMM_B3():r:qq:f64 IMM0:r:b"),
    "IFORM:       VINSERTF64X4_ZMMf64_MASKmskw_ZMMf64_YMMf64_IMM8_AVX512",
    "}"
  ]),
  ("VINSERTF64X4", [
    "{",
    "ICLASS:      VINSERTF64X4",
    "CPL:         3",
    "CATEGORY:    AVX512",
    "EXTENSION:   AVX512EVEX",
    "ISA_SET:     AVX512F_512",
    "EXCEPTIONS:     AVX512-E6NF",
    "REAL_OPCODE: Y",
    "ATTRIBUTES:  MASKOP_EVEX DISP8_TUPLE4",
    ("PATTERN:    EVV 0x1A V66 V0F3A MOD[mm] MOD!=3 UBIT=1 REG[rrr] RM[n"
      ++ "nn] BCRC=0 MODRM()  VL512  W1   UIMM8()  ESIZE_64_BITS() NELEM_TUP"
      ++ "LE4()"),
    ("OPERANDS:    REG0=ZMM_R3():w:zf64 REG1=MASK1():r:mskw:TXT=ZEROSTR "
      ++ "REG2=ZMM_N3():r:zf64 MEM0:r:qq:f64 IMM0:r:b"),
    "IFORM:       VINSERTF64X4_ZMMf64_MASKmskw_ZMMf64_MEMf64_IMM8_AVX512",
    "}"
  ]),
  ("VEXTRACTF64X4", [
    "{",
    "ICLASS:      VEXTRACTF64X4",
    "CPL:         3",
    "CATEGORY:    AVX512",
    "EXTENSION:   AVX512EVEX",
    "ISA_SET:     AVX512F_512",
    "EXCEPTIONS:     AVX512-E6NF",
    "REAL_OPCODE: Y",
    "ATTRIBUTES:  MASKOP_EVEX",
    ("PATTERN:    EVV 0x1B V66 V0F3A MOD[0b11] MOD=3 BCRC=0 UBIT=1 REG[r"
      ++ "rr] RM[nnn]  VL512  W1  NOEVSR UIMM8()"),
    ("OPERANDS:    REG0=YMM_B3():w:qq:f64 REG1=MASK1():r:mskw:TXT=ZEROST"
      ++ "R REG2=ZMM_R3():r:zf64 IMM0:r:b"),
    "IFORM:       VEXTRACTF64X4_YMMf64_MASKmskw_ZMMf64_IMM8_AVX512",
    "}"
  ]),
  ("VEXTRACTF64X4", [
    "{",
    "ICLASS:      VEXTRACTF64X4",
    "CPL:         3",
    "CATEGORY:    AVX512",
    "EXTENSION:   AVX512EVEX",
    "ISA_SET:     AVX512F_512",
    "EXCEPTIONS:     AVX512-E6NF",
    "REAL_OPCODE: Y",
    "ATTRIBUTES:  MASKOP_EVEX DISP8_TUPLE4",
    ("PATTERN:    EVV 0x1B V66 V0F3A MOD[mm] MOD!=3 UBIT=1 REG[rrr] RM[n"
      ++ "nn] BCRC=0 MODRM()  VL512  W1  NOEVSR  ZEROING=0 UIMM8()  ESIZE_64"
      ++ "_BITS() NELEM_TUPLE4()"),
    "OPERANDS:    MEM0:w:qq:f64 REG0=MASK1():r:mskw REG1=ZMM_R3():r:zf64 IMM0:r:b",
    "IFORM:       VEXTRACTF64X4_MEMf64_MASKmskw_ZMMf64_IMM8_AVX512",
    "}"
  ])
]

@[expose] def xedBlocksVecEvexRaw : List (String × List String) :=
  xedBlocksVecEvexMoveRaw ++ xedBlocksVecEvexArithRaw

end LeanQbe.T.Amd64.AsmV2
