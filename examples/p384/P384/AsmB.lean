import P384.Asm

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxRecDepth 4096

open Kraken.X64.Parser
open P384.Asm

namespace P384.AsmB

def mul_mont_adx : Program := p384_slice 2275 22
def mul_montx : Program := p384_slice 2298 251

def sqr_mont_adx : Program := p384_slice 2550 26
def sqr_montx : Program := p384_slice 2577 262

def mul_mont_nohw : Program := p384_slice 1521 22
def mul_montq : Program := p384_slice 1544 394

def sqr_mont_nohw : Program := p384_slice 1939 26
def sqr_montq : Program := p384_slice 1966 308

abbrev reducePolyProg : Program := Asm.mul_by_2q.tail.drop 8
abbrev mulMontEpilogue : Program := mul_montx.tail.drop 213
abbrev sqrMontEpilogue : Program := sqr_montx.tail.drop 221

theorem mul_montx_head : mul_montx = .label "__ecp_nistz384_mul_montx" :: mul_montx.tail := rfl
theorem mul_montq_head : mul_montq = .label "__ecp_nistz384_mul_montq" :: mul_montq.tail := rfl
theorem sqr_montx_head : sqr_montx = .label "__ecp_nistz384_sqr_montx" :: sqr_montx.tail := rfl
theorem sqr_montq_head : sqr_montq = .label "__ecp_nistz384_sqr_montq" :: sqr_montq.tail := rfl

end P384.AsmB
