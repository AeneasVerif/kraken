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

/-- Type quantifiers: y : Int, x : Int -/
def mod (x : Int) (y : Int) : Int :=
  (Int.tmod x y)

/-- Type quantifiers: k_a : Type -/
def fail (message : String) : SailM k_a := do
  (assert false message)
  throw Error.Exit

def flip_bit (bit_to_flip : (BitVec 1)) : (BitVec 1) :=
  if ((bit_to_flip == 0#1) : Bool)
  then 1#1
  else 0#1

