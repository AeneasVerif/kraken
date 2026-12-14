/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Arisca.Build.GuestWm
public import LeanQbe.T.Examples.Native.AriscaWasmCallees.Base
import LeanQbe.T.FlatLemmas

/-!
# Coalesced Callee Table for `GuestWm.guestWm` (`LeanQbe.T.Examples.Native.AriscaWasmCallees`)

Packs all `9` per-shard kernel-verified callee tables (`310` functions total) into `9`-bit
packed `Nat` words, assembles `guestWmCallees`, and proves
`checkFuncsCallees guestWm.funcs guestWmCallees = true`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Native.AriscaWasmCallees

open LeanQbe.T LeanQbe.T.Examples.Arisca.Build
open LeanQbe.T.Examples.Arisca.Build.GuestWm

/-- Decode `7` LSB-first `9`-bit callee tokens from one `Nat` word (`1` = list boundary,
`k + 2` = callee index `k`). -/
@[expose] public def decCalleesWord : Nat → Nat → List Nat → List (List Nat) →
    List Nat × List (List Nat)
  | 0, _, cur, acc => (cur, acc)
  | _ + 1, 0, cur, acc => (cur, acc)
  | f + 1, w, cur, acc =>
    let t := w % 512
    if t == 1 then decCalleesWord f (w / 512) [] (cur :: acc)
    else decCalleesWord f (w / 512) ((t - 2) :: cur) acc

/-- Decode a `9`-bit packed callee-table word list into `List (List Nat)`. -/
@[expose] public def decCalleesWords (ws : List Nat) : List (List Nat) :=
  (ws.foldr (fun w st => decCalleesWord 7 w st.1 st.2) ([], [])).2

@[expose] public def calleesS00 : List (List Nat) := decCalleesWords
  [ 0x201, 0x4c40331028066201, 0x48e632600cc40803, 0x22472600cc40331, 0x12472600c8c0331,
    0x498180d918041e0e, 0x400331008600201, 0x640326918281731, 0x64c14098540323, 0x42c17098064c01,
    0x49a460608868361c, 0x64d230e8780331, 0x40326100843e01, 0x4984c22118904a27, 0x64d23988780326,
    0x445123988064d31, 0x48c063f201040326, 0xa0522a918045731, 0x45801930ca4601, 0x48c033191c980331 ]

@[expose] public def calleesS01 : List (List Nat) := decCalleesWords
  [ 0x40326198d24601, 0x4c64c2d1748c0326, 0x48c0326918040230, 0xc4022f008040201,
    0x4c40236930bc6a37, 0xe07201930b4783d, 0x47c0198c8e4c01, 0x474011d8066201, 0x4c40326918066201,
    0x4c6472600c8e4c30, 0x4c4024291c9a6201, 0x4c40204219100201, 0x126201020064601 ]

@[expose] public def calleesS02 : List (List Nat) := decCalleesWords
  [ 0x1988066201, 0x48e63260092c9926, 0x4a326009349726, 0x40246240064c50, 0x11c9851009440326,
    0x48c024c284980201, 0x154ad26988064d23, 0x4ae5893004ce68, 0x49a62012a998d326,
    0x4c403262b0064726, 0x16cb80191c980323, 0x498032393004025d, 0x1800326918064c5e,
    0x4ba63009800201, 0x6472600804c326, 0x4be6a934c40331, 0x64d2300924db26 ]

@[expose] public def calleesS03 : List (List Nat) := decCalleesWords
  [ 0x9b80326, 0x48c0201931acd86e, 0x1bc0247930064c73, 0x11ce92300c9a4601, 0x15a4c0193174cc01,
    0x124ad260099cd078, 0x1e64d3100c9a4601, 0x1e0032631184ea76, 0x1dc024c281464726,
    0x403319348cfc01, 0x4c4032300c8c027f, 0x201052600cc50723, 0x66201988066284, 0x2190e01440051523,
    0x22402014b25c0298, 0x2664c01988050a8b ]

@[expose] public def calleesS04 : List (List Nat) := decCalleesWords
  [ 0x5088643cc40326, 0x48d188d00c992131, 0x64d2300cc64726, 0x64c8f48a8a4601, 0x49a62013f4c40326,
    0x4c5028e4924d2923, 0x4027c009f12c97, 0x5349b4e0051131, 0x5109d988053c9d, 0x4c40331932814201,
    0x540a100cc4029e, 0x4c4033100a900326, 0x1f54aa653aa152aa, 0x4ae62019312956ac, 0x40caa56ab95f23,
    0x552b05880664b2, 0x64caa00c9802b3, 0x4ac0245959416726 ]

@[expose] public def calleesS05 : List (List Nat) := decCalleesWords
  [ 0xc996931, 0x48c02b5918064c01, 0x49a46a9552f17abe, 0x64ca957afd8001, 0x371530683c221201,
    0x1424c0198c8e4c01, 0x4996eb85b00572ba, 0x2ec0326281149451, 0x64c012300402ba, 0x6472600c98a6c1,
    0x30986c4628058cc7, 0x3200326008064c3b, 0x48d92ca00c8c02cb, 0x64c01930059a01,
    0x4c64d23270060704, 0x64726988066323, 0x498032666cc570cc, 0x338032367b41a201,
    0x4c490019316578d2 ]

@[expose] public def calleesS06 : List (List Nat) := decCalleesWords
  [ 0x48d3100cc40331, 0xd9a723930058926, 0x35db0d900b500331, 0x499aa0198b580201,
    0x311b6dc6fb800326, 0x374a6b8623340326, 0x1ed70cd6eb7a6201, 0x37dc00100c998801,
    0x49803269180662e1, 0x38803266e38dc8e5, 0x39802dc73ba1d201, 0x499880193321fe01,
    0x3720326734020401, 0x385c401932fdba01, 0x3a8032629b11d723, 0x5b8ec00c8c02ed,
    0x3b8020177bc24726, 0x4c402f179004c8f3, 0x49a62017a4c4cb26 ]

@[expose] public def calleesS07 : List (List Nat) := decCalleesWords
  [ 0x26479bd402f1, 0x499ecf700cc40201, 0x4989cf832004c8fc, 0x5bac479bf40326, 0x4c49c7a7cbe9f601,
    0x13ca4bc00c980271, 0x1ca6201931c09cf9, 0x3f8033100cc4b47a, 0x3ee4726008d99b23,
    0x498032698c8c0253, 0x16988e1710060b23, 0x49a6201234c49123, 0x4980323934c40331,
    0x49802a9582c61401, 0x498a8bc85c8c0326, 0x14d890c918064c95, 0x371cc0154ac16201,
    0x43a010286805db10, 0x444032687cc64601, 0x48c0331008062513 ]

@[expose] public def calleesS08 : List (List Nat) := decCalleesWords
  [ 0x2c46e94cc8d7, 0x3cdeaf87ec980312, 0x499ef1400991f915, 0x64d316235dbafb, 0x45a2f2300c989c5a,
    0x1e9f2fa00bf66201, 0x466351b934ac0323, 0x4032b00c78fb18, 0x47402019347e6401,
    0x4981207090554721, 0x4880321910064601, 0x48c0324928064b30, 0x66001938040324,
    0x4940327008040328, 0x65129008064b27, 0x4b80201944a6592d, 0x4bc0330008080337,
    0x4c26b36014725401, 0x49e620193cc40327 ]

private theorem shardCalleesS00 :
    checkFuncsCallees GuestWmWasmS00.funcsS00 calleesS00 = true := by
  t_kernel_rfl

private theorem shardCalleesS01 :
    checkFuncsCallees GuestWmWasmS01.funcsS01 calleesS01 = true := by
  t_kernel_rfl

private theorem shardCalleesS02 :
    checkFuncsCallees GuestWmWasmS02.funcsS02 calleesS02 = true := by
  t_kernel_rfl

private theorem shardCalleesS03 :
    checkFuncsCallees GuestWmWasmS03.funcsS03 calleesS03 = true := by
  t_kernel_rfl

private theorem shardCalleesS04 :
    checkFuncsCallees GuestWmWasmS04.funcsS04 calleesS04 = true := by
  t_kernel_rfl

private theorem shardCalleesS05 :
    checkFuncsCallees GuestWmWasmS05.funcsS05 calleesS05 = true := by
  t_kernel_rfl

private theorem shardCalleesS06 :
    checkFuncsCallees GuestWmWasmS06.funcsS06 calleesS06 = true := by
  t_kernel_rfl

private theorem shardCalleesS07 :
    checkFuncsCallees GuestWmWasmS07.funcsS07 calleesS07 = true := by
  t_kernel_rfl

private theorem shardCalleesS08 :
    checkFuncsCallees GuestWmWasmS08.funcsS08 calleesS08 = true := by
  t_kernel_rfl

/-- Precomputed deduplicated callee lists for all `310` functions of `guestWm`. -/
@[expose] public def guestWmCallees : List (List Nat) :=
  calleesS00 ++ calleesS01 ++ calleesS02 ++ calleesS03 ++ calleesS04 ++
    calleesS05 ++ calleesS06 ++ calleesS07 ++ calleesS08

/-- Sharded kernel-checked callee table validity for `guestWm`. -/
public theorem guestWm_callees :
    checkFuncsCallees guestWm.funcs guestWmCallees = true := by
  change checkFuncsCallees
    (GuestWmWasmS00.funcsS00 ++ GuestWmWasmS01.funcsS01 ++ GuestWmWasmS02.funcsS02 ++
      GuestWmWasmS03.funcsS03 ++ GuestWmWasmS04.funcsS04 ++ GuestWmWasmS05.funcsS05 ++
      GuestWmWasmS06.funcsS06 ++ GuestWmWasmS07.funcsS07 ++ GuestWmWasmS08.funcsS08)
    (calleesS00 ++ calleesS01 ++ calleesS02 ++ calleesS03 ++ calleesS04 ++
      calleesS05 ++ calleesS06 ++ calleesS07 ++ calleesS08) = true
  exact checkFuncsCallees_append
    (checkFuncsCallees_append
      (checkFuncsCallees_append
        (checkFuncsCallees_append
          (checkFuncsCallees_append
            (checkFuncsCallees_append
              (checkFuncsCallees_append
                (checkFuncsCallees_append shardCalleesS00 shardCalleesS01)
                shardCalleesS02)
              shardCalleesS03)
            shardCalleesS04)
          shardCalleesS05)
        shardCalleesS06)
      shardCalleesS07)
    shardCalleesS08

end LeanQbe.T.Examples.Native.AriscaWasmCallees
