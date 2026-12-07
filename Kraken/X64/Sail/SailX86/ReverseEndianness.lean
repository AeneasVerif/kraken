import Sail
import Kraken.X64.Sail.SailX86.Defs
import Kraken.X64.Sail.SailX86.SpecializationArchSem
import Kraken.X64.Sail.SailX86.FakeReal

set_option autoImplicit true
set_option relaxedAutoImplicit true

set_option maxHeartbeats 1_000_000_000
set_option maxRecDepth 1_000_000
set_option linter.unusedVariables false
set_option match.ignoreUnusedAlts true

open Sail
open Sail.ArchSem

namespace SailX86

open ArchSem

namespace Functions

open rmi_operand
open rm_operand
open reg
open option
open imm
open ast
open addressingMethod
open Register
open Barrier
open AccessType

/-- Type quantifiers: k_n : Nat, List.elem k_n [8, 16, 32, 64, 128] -/
def reverse_endianness (xs : (BitVec k_n)) : (BitVec k_n) :=
  let len := (Sail.BitVec.length xs)
  if ((len == 8) : Bool)
  then xs
  else
    (if ((len == 16) : Bool)
    then ((Sail.BitVec.extractLsb xs 7 0) +++ (Sail.BitVec.extractLsb xs 15 8))
    else
      (if ((len == 32) : Bool)
      then
        ((Sail.BitVec.extractLsb xs 7 0) +++ ((Sail.BitVec.extractLsb xs 15 8) +++ ((Sail.BitVec.extractLsb
                xs 23 16) +++ (Sail.BitVec.extractLsb xs 31 24))))
      else
        (if ((len == 64) : Bool)
        then
          ((Sail.BitVec.extractLsb xs 7 0) +++ ((Sail.BitVec.extractLsb xs 15 8) +++ ((Sail.BitVec.extractLsb
                  xs 23 16) +++ ((Sail.BitVec.extractLsb xs 31 24) +++ ((Sail.BitVec.extractLsb xs
                      39 32) +++ ((Sail.BitVec.extractLsb xs 47 40) +++ ((Sail.BitVec.extractLsb xs
                          55 48) +++ (Sail.BitVec.extractLsb xs 63 56))))))))
        else
          ((Sail.BitVec.extractLsb xs 7 0) +++ ((Sail.BitVec.extractLsb xs 15 8) +++ ((Sail.BitVec.extractLsb
                  xs 23 16) +++ ((Sail.BitVec.extractLsb xs 31 24) +++ ((Sail.BitVec.extractLsb xs
                      39 32) +++ ((Sail.BitVec.extractLsb xs 47 40) +++ ((Sail.BitVec.extractLsb xs
                          55 48) +++ ((Sail.BitVec.extractLsb xs 63 56) +++ ((Sail.BitVec.extractLsb
                              xs 71 64) +++ ((Sail.BitVec.extractLsb xs 79 72) +++ ((Sail.BitVec.extractLsb
                                  xs 87 80) +++ ((Sail.BitVec.extractLsb xs 95 88) +++ ((Sail.BitVec.extractLsb
                                      xs 103 96) +++ ((Sail.BitVec.extractLsb xs 111 104) +++ ((Sail.BitVec.extractLsb
                                          xs 119 112) +++ (Sail.BitVec.extractLsb xs 127 120)))))))))))))))))))

