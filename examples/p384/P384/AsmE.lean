import P384.Asm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 4096

open Kraken.X64.Parser
open P384.Asm

namespace P384.AsmE

def point_double_nohw     : Program := p384_slice 3182 163
def point_double_adx      : Program := p384_slice 4125 163
def point_add_affine_nohw : Program := p384_slice 3702 282
def point_add_affine_adx  : Program := p384_slice 4645 282
def point_add_nohw        : Program := p384_slice 3346 355
def point_add_adx         : Program := p384_slice 4289 355

end P384.AsmE
