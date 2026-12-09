/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.FastInterp.RB64.Statements
public import LeanQbe.T.FastInterp.RB64.EmitLemmasMemRet
import LeanQbe.T.FastInterp.RB64.EmitLemmasArith
import LeanQbe.T.FastInterp.RB64.EmitLemmasShift
import LeanQbe.T.FastInterp.RB64.EmitLemmasCmpCast
import LeanQbe.T.FastInterp.RB64.EmitLemmasWideDiv

/-!
# Verified `QbeToRB64.Emit` Soundness Bundle (`LeanQbe.T.FastInterp.RB64.EmitLemmas`)

Discharges all frozen `RB64-PR2` proof contracts in `RB64/Statements.lean` strictly `<= std3`:
* `emitOp_sound : EmitOpSound` (all supported scalar `LeanQbe.T.OpCode` constructors)
* `emitLoad_sound : EmitLoadSound` (re-exported from `EmitLemmasMemRet`)
* `emitStore_sound : EmitStoreSound` (re-exported from `EmitLemmasMemRet`)
* `emitRet_sound : EmitRetSound` (re-exported from `EmitLemmasMemRet`)
* `emitSoundBundle : EmitSoundBundle`.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.QbeToRB64

/-- Operation-level soundness of `QbeToRB64.emitOp` matching frozen `RB64.EmitOpSound`. -/
theorem emitOp_sound : EmitOpSound := by
  intro R info _hwf hpriv h65 s vs rs op r hsup hcode _hlo _hhi hrel hreq hlen heval
  rcases op with ⟨c, args⟩
  cases c with
  | copy _ | add _ | sub _ | mul _ | neg _ | and _ | or _ | xor _ | not _ =>
    exact emitOp_arith_sound hpriv h65 s vs _ args r hsup hcode hrel hreq hlen heval trivial
  | shl _ | lshr _ | ashr _ | rotl _ | rotr _ =>
    exact emitOp_shift_sound hpriv h65 s vs _ args r hsup hcode hrel hreq hlen heval trivial
  | bswap _ | clz _ | ctz _ | popcnt _ =>
    exact emitOp_bit_sound hpriv h65 s vs _ args r hsup hcode hrel hreq hlen heval trivial
  | cmp _ _ _ _ | select _ | zext _ _ | sext _ _ | trunc _ _
  | ofBool _ | bitcast _ _ _ | prefetch _ =>
    exact emitOp_cast_sound hpriv h65 s vs _ args r hsup hcode hrel hreq hlen heval trivial
  | addc _ | subb _ | umulw _ | smulw _ =>
    exact emitOp_wide_sound hpriv h65 s vs _ args r hsup hcode hrel hreq hlen heval trivial
  | udiv _ | urem _ | sdiv _ | srem _ | udiv0 _ | sdiv0 _ =>
    exact emitOp_div_sound hpriv h65 s vs _ args r hsup hcode hrel hreq hlen heval trivial
  | _ =>
    simp [opRB64Supported, opCodeFiSupported] at hsup

/-- Combined `RB64-PR2` soundness bundle matching frozen `RB64.EmitSoundBundle`. -/
theorem emitSoundBundle : EmitSoundBundle :=
  ⟨emitOp_sound, emitLoad_sound, emitStore_sound, emitRet_sound⟩

end LeanQbe.T.FastInterp.RB64
