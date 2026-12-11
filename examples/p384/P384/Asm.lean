import P384.AsmFull

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Kraken.X64.Parser

namespace P384.Asm

def ecp_nistz384_neg : Program := p384_slice 49 41

def add_toq : Program := p384_slice 3042 35
def add_tox : Program := p384_slice 3985 35

def sub_fromq : Program := p384_slice 3078 27
def sub_fromx : Program := p384_slice 4021 27

def subq : Program := p384_slice 3106 39
def subx : Program := p384_slice 4049 39

def mul_by_2q : Program := p384_slice 3146 35
def mul_by_2x : Program := p384_slice 4089 35

theorem add_tox_eq : add_tox = .label "__ecp_nistz384_add_tox" :: add_toq.tail := rfl
theorem add_toq_eq : add_toq = .label "__ecp_nistz384_add_toq" :: add_toq.tail := rfl

theorem sub_fromx_eq : sub_fromx = .label "__ecp_nistz384_sub_fromx" :: sub_fromq.tail := rfl
theorem sub_fromq_eq : sub_fromq = .label "__ecp_nistz384_sub_fromq" :: sub_fromq.tail := rfl

theorem subx_eq : subx = .label "__ecp_nistz384_subx" :: subq.tail := rfl
theorem subq_eq : subq = .label "__ecp_nistz384_subq" :: subq.tail := rfl

theorem mul_by_2x_eq : mul_by_2x = .label "__ecp_nistz384_mul_by_2x" :: mul_by_2q.tail := rfl
theorem mul_by_2q_eq : mul_by_2q = .label "__ecp_nistz384_mul_by_2q" :: mul_by_2q.tail := rfl

end P384.Asm
