import P384.Asm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 4096

open Kraken.X64.Parser
open P384.Asm

namespace P384.AsmD

def select_w5_nohw : Program := p384_slice 2840 60
def select_w6_nohw : Program := p384_slice 2901 46
def select_w5_avx2 : Program := p384_slice 2948 49
def select_w6_avx2 : Program := p384_slice 2998 43

end P384.AsmD
