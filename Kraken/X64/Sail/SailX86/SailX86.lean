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

/-- Type quantifiers: x : Int -/
def __id (x : Int) : Int :=
  x

