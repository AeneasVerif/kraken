import P384.Asm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 4096

open Kraken.X64.Parser
open P384.Asm

namespace P384.AsmC

def ord_mul_mont_adx  : Program := p384_slice 922 286
def ord_mul_mont_nohw : Program := p384_slice 91 448
def ord_sqr_mont_adx  : Program := p384_slice 1209 311
def ord_sqr_mont_nohw : Program := p384_slice 540 381

end P384.AsmC
