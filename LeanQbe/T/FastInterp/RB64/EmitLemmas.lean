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
set_option genSizeOf false
set_option genSizeOfSpec false
set_option genInjectivity false

public section

namespace LeanQbe.T.FastInterp.RB64

open LeanQbe.T
open LeanQbe.T.FastInterp
open LeanQbe.T.FastInterp.QbeToRB64

/-- Operation-level soundness of `QbeToRB64.emitOp` matching frozen `RB64.EmitOpSound`. -/
theorem emitOp_sound : EmitOpSound := by
  intro R info _hwf h65 s vs rs op r hsup hcode _hlo _hhi hrel hreq hlen heval
  rcases op with ⟨c, args⟩
  cases c with
  | copy _ =>
    rcases args with ⟨a, ⟨⟩⟩; exact emitOp_copy_sound h65 s vs a r hsup hcode hrel hreq hlen heval
  | declassify _ =>
    rcases args with ⟨a, ⟨⟩⟩
    exact emitOp_declassify_sound h65 s vs a r hsup hcode hrel hreq hlen heval
  | add _ =>
    rcases args with ⟨a, b, ⟨⟩⟩
    exact emitOp_add_sound h65 s vs a b r hsup hcode hrel hreq hlen heval
  | sub _ =>
    rcases args with ⟨a, b, ⟨⟩⟩
    exact emitOp_sub_sound h65 s vs a b r hsup hcode hrel hreq hlen heval
  | mul _ =>
    rcases args with ⟨a, b, ⟨⟩⟩
    exact emitOp_mul_sound h65 s vs a b r hsup hcode hrel hreq hlen heval
  | neg _ =>
    rcases args with ⟨a, ⟨⟩⟩; exact emitOp_neg_sound h65 s vs a r hsup hcode hrel hreq hlen heval
  | and _ =>
    rcases args with ⟨a, b, ⟨⟩⟩
    exact emitOp_and_sound h65 s vs a b r hsup hcode hrel hreq hlen heval
  | or _ =>
    rcases args with ⟨a, b, ⟨⟩⟩
    exact emitOp_or_sound h65 s vs a b r hsup hcode hrel hreq hlen heval
  | xor _ =>
    rcases args with ⟨a, b, ⟨⟩⟩
    exact emitOp_xor_sound h65 s vs a b r hsup hcode hrel hreq hlen heval
  | not _ =>
    rcases args with ⟨a, ⟨⟩⟩; exact emitOp_not_sound h65 s vs a r hsup hcode hrel hreq hlen heval
  | shl _ =>
    rcases args with ⟨a, b, ⟨⟩⟩
    exact emitOp_shl_sound h65 s vs a b r hsup hcode hrel hreq hlen heval
  | lshr _ =>
    rcases args with ⟨a, b, ⟨⟩⟩
    exact emitOp_lshr_sound h65 s vs a b r hsup hcode hrel hreq hlen heval
  | ashr _ =>
    rcases args with ⟨a, b, ⟨⟩⟩
    exact emitOp_ashr_sound h65 s vs a b r hsup hcode hrel hreq hlen heval
  | rotl _ =>
    rcases args with ⟨a, b, ⟨⟩⟩
    exact emitOp_rotl_sound h65 s vs a b r hsup hcode hrel hreq hlen heval
  | rotr _ =>
    rcases args with ⟨a, b, ⟨⟩⟩
    exact emitOp_rotr_sound h65 s vs a b r hsup hcode hrel hreq hlen heval
  | bswap _ =>
    rcases args with ⟨a, ⟨⟩⟩; exact emitOp_bswap_sound h65 s vs a r hsup hcode hrel hreq hlen heval
  | clz n =>
    rcases args with ⟨a, ⟨⟩⟩; exact emitOp_clz_sound h65 s vs n a r hsup hcode hrel hreq hlen heval
  | ctz n =>
    rcases args with ⟨a, ⟨⟩⟩; exact emitOp_ctz_sound h65 s vs n a r hsup hcode hrel hreq hlen heval
  | popcnt n =>
    rcases args with ⟨a, ⟨⟩⟩
    exact emitOp_popcnt_sound h65 s vs n a r hsup hcode hrel hreq hlen heval
  | cmp o _ _ hdst =>
    rcases args with ⟨a, b, ⟨⟩⟩
    exact emitOp_cmp_sound h65 s vs o hdst a b r hsup hcode hrel hreq hlen heval
  | select _ =>
    rcases args with ⟨c0, a, b, ⟨⟩⟩
    exact emitOp_select_sound h65 s vs c0 a b r hsup hcode hrel hreq hlen heval
  | zext m n =>
    rcases args with ⟨a, ⟨⟩⟩
    exact emitOp_zext_sound h65 s vs m n a r hsup hcode hrel hreq hlen heval
  | sext m n =>
    rcases args with ⟨a, ⟨⟩⟩
    exact emitOp_sext_sound h65 s vs m n a r hsup hcode hrel hreq hlen heval
  | trunc m n =>
    rcases args with ⟨a, ⟨⟩⟩
    exact emitOp_trunc_sound h65 s vs m n a r hsup hcode hrel hreq hlen heval
  | ofBool n =>
    rcases args with ⟨c0, ⟨⟩⟩
    exact emitOp_ofBool_sound h65 s vs n c0 r hsup hcode hrel hreq hlen heval
  | bitcast _ _ hsz =>
    rcases args with ⟨a, ⟨⟩⟩
    exact emitOp_bitcast_sound h65 s vs hsz a r hsup hcode hrel hreq hlen heval
  | prefetch hint =>
    rcases args with ⟨a, ⟨⟩⟩; exact emitOp_prefetch_sound s vs hint a r hrel hreq hlen
  | addc n =>
    rcases args with ⟨a, b, c0, ⟨⟩⟩
    exact emitOp_addc_sound h65 s vs n a b c0 r hsup hcode hrel hreq hlen heval
  | subb n =>
    rcases args with ⟨a, b, c0, ⟨⟩⟩
    exact emitOp_subb_sound h65 s vs n a b c0 r hsup hcode hrel hreq hlen heval
  | umulw n =>
    rcases args with ⟨a, b, ⟨⟩⟩
    exact emitOp_umulw_sound h65 s vs n a b r hsup hcode hrel hreq hlen heval
  | smulw n =>
    rcases args with ⟨a, b, ⟨⟩⟩
    exact emitOp_smulw_sound h65 s vs n a b r hsup hcode hrel hreq hlen heval
  | udiv n =>
    rcases args with ⟨a, b, ⟨⟩⟩
    exact emitOp_udiv_sound h65 s vs n a b r hsup hcode hrel hreq hlen heval
  | urem n =>
    rcases args with ⟨a, b, ⟨⟩⟩
    exact emitOp_urem_sound h65 s vs n a b r hsup hcode hrel hreq hlen heval
  | sdiv n =>
    rcases args with ⟨a, b, ⟨⟩⟩
    exact emitOp_sdiv_sound h65 s vs n a b r hsup hcode hrel hreq hlen heval
  | srem n =>
    rcases args with ⟨a, b, ⟨⟩⟩
    exact emitOp_srem_sound h65 s vs n a b r hsup hcode hrel hreq hlen heval
  | udiv0 n =>
    rcases args with ⟨a, b, ⟨⟩⟩
    exact emitOp_udiv0_sound h65 s vs n a b r hsup hcode hrel hreq hlen heval
  | sdiv0 n =>
    rcases args with ⟨a, b, ⟨⟩⟩
    exact emitOp_sdiv0_sound h65 s vs n a b r hsup hcode hrel hreq hlen heval
  | _ =>
    dsimp only [opRB64Supported, opCodeFiSupported] at hsup
    cases hsup

/-- Combined `RB64-PR2` soundness bundle matching frozen `RB64.EmitSoundBundle`. -/
theorem emitSoundBundle : EmitSoundBundle :=
  ⟨emitOp_sound, emitLoad_sound, emitStore_sound, emitRet_sound⟩

end LeanQbe.T.FastInterp.RB64
