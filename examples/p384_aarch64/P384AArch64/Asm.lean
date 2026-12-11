import P384AArch64.AsmFull

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Kraken.AArch64

namespace P384.Asm

/-- `.rodata` section (`p384_constants`, `.Lone_mont`, `.LordC`, `.LordK`). -/
def rodataProg : Program := p384_slice 0 14

/-- Exported field functions (wrappers & leaf). -/
def ecp_nistz384_mul_mont : Program := p384_slice 14 18
def ecp_nistz384_sqr_mont : Program := p384_slice 32 15
def ecp_nistz384_div_by_2 : Program := p384_slice 47 15
def ecp_nistz384_mul_by_2 : Program := p384_slice 62 21
def ecp_nistz384_mul_by_3 : Program := p384_slice 83 34
def ecp_nistz384_sub      : Program := p384_slice 117 15
def ecp_nistz384_neg      : Program := p384_slice 132 31

/-- Internal field helpers (custom register calling convention). -/
def __ecp_nistz384_mul_mont : Program := p384_slice 163 260
def __ecp_nistz384_sqr_mont : Program := p384_slice 423 196
def __ecp_nistz384_add_to   : Program := p384_slice 619 27
def __ecp_nistz384_sub_from : Program := p384_slice 646 24
def __ecp_nistz384_sub_morf : Program := p384_slice 670 24
def __ecp_nistz384_div_by_2 : Program := p384_slice 694 28

/-- Exported elliptic curve point operations. -/
def ecp_nistz384_point_double     : Program := p384_slice 722 148
def ecp_nistz384_point_add        : Program := p384_slice 870 272
def ecp_nistz384_point_add_affine : Program := p384_slice 1142 225

/-- Exported scalar (group order `n`) Montgomery arithmetic. -/
def ecp_nistz384_ord_mul_mont : Program := p384_slice 1367 312
def ecp_nistz384_ord_sqr_mont : Program := p384_slice 1679 258

/-- Exported NEON constant-time table selection. -/
def ecp_nistz384_select_w5 : Program := p384_slice 1937 34
def ecp_nistz384_select_w6 : Program := p384_slice 1971 26

end P384.Asm
