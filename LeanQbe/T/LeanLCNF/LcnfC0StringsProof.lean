module

public import LeanQbe.T.LeanLCNF.LcnfC0StringsProof2b
public import LeanQbe.T.LeanLCNF.LcnfC0StringsProof3b
public import LeanQbe.T.LeanLCNF.LcnfC0StringsProof4
public import LeanQbe.T.LeanLCNF.LcnfC0ContainersProof
public import LeanQbe.T.LeanLCNF.LcnfC0RtProof
import LeanQbe.T.Logic.FrameCalc.Std.Cell
import LeanQbe.T.Logic.FrameCalc.Std.Region

/-!
# Soundness & Concrete Non-Vacuity Proofs for `LcnfC0Strings` (R2b + `lcnf_clo_under`)

* `rtR2bMod_tableImpl`, `rtR2bMod_allFns_wf`, `rtR2bMod_moduleOk`, `rtR2bMod_fn_sound`
* Public soundness wrappers (`lcnf_*_sound`) for all 13 R2b runtime functions
* Concrete `Mem 64` non-vacuity theorems (`nv_*`, `X := fun _ _ _ _ => False`) covering
  strings, UTF-8 chars/positions, lists/arrays/`lcnf_ba_data`, `lcnf_nat_to_str` (boxed
  zero, boxed nonzero, and mpz), and `lcnf_clo_under` via `rtC0Env_clo_under_wp`
-/

set_option autoImplicit false
set_option framecalc.check false

public section

namespace LeanQbe.T.LeanLCNF

open LeanQbe.T
open scoped LeanQbe.T.FC

/-! ## Module Well-Formedness & `TableImpl` / `ModuleOk` -/

private theorem allFns_of_mem {P : Fn → Prop} {fs : List Fn}
    (h : ∀ f ∈ fs, P f) : AllFns P fs := by
  induction fs with
  | nil => trivial
  | cons f fs ih => exact ⟨h f (by simp), ih (fun g hg => h g (by simp [hg]))⟩

theorem rtR2bMod_allFns_wf : AllFns Fn.Wf rtR2bMod.fns :=
  allFns_of_mem rtR2b_fns_wf

theorem rtR2bMod_tableImpl : TableImpl rtR2bEnv rtR2bMod.fns rtR2bSpecEntries :=
  ⟨⟨⟨rfl, ⟨rfl, rfl⟩⟩, r2b_alloc_mpz_wp⟩,
   ⟨⟨rfl, ⟨rfl, rfl⟩⟩, r2b_str_alloc_cap_wp⟩,
   ⟨⟨rfl, ⟨rfl, rfl⟩⟩, r2b_utf8_len_wp⟩,
   ⟨⟨rfl, ⟨rfl, rfl⟩⟩, r2b_utf8_write_wp⟩,
   ⟨⟨rfl, ⟨rfl, rfl⟩⟩, r2b_utf8_decode_step_wp⟩,
   ⟨⟨rfl, ⟨rfl, rfl⟩⟩, r2b_utf8_decode_cp_wp⟩,
   ⟨⟨rfl, ⟨rfl, rfl⟩⟩, lcnf_str_alloc_wp⟩,
   ⟨⟨rfl, ⟨rfl, rfl⟩⟩, lcnf_char_op_wp⟩,
   ⟨⟨rfl, ⟨rfl, rfl⟩⟩, lcnf_string_push_wp⟩,
   ⟨⟨rfl, ⟨rfl, rfl⟩⟩, lcnf_string_append_wp⟩,
   ⟨⟨rfl, ⟨rfl, rfl⟩⟩, lcnf_string_cmp_op_wp⟩,
   ⟨⟨rfl, ⟨rfl, rfl⟩⟩, lcnf_string_pos_op_wp⟩,
   ⟨⟨rfl, ⟨rfl, rfl⟩⟩, lcnf_string_to_list_wp⟩,
   ⟨⟨rfl, ⟨rfl, rfl⟩⟩, lcnf_string_mk_wp⟩,
   ⟨⟨rfl, ⟨rfl, rfl⟩⟩, lcnf_ba_data_wp⟩,
   ⟨⟨rfl, ⟨rfl, rfl⟩⟩, lcnf_array_mk_wp⟩,
   ⟨⟨rfl, ⟨rfl, rfl⟩⟩, lcnf_array_to_list_wp⟩,
   ⟨⟨rfl, ⟨rfl, rfl⟩⟩, lcnf_array_replicate_wp⟩,
   ⟨⟨rfl, ⟨rfl, rfl⟩⟩, lcnf_nat_to_str_wp⟩,
   trivial⟩

theorem rtR2bMod_moduleOk : ModuleOk rtR2bEnv rtR2bMod :=
  Env.ofTable_moduleOk rtR2b_checkAcyclic rtR2bMod_allFns_wf rtR2bMod_tableImpl

theorem rtR2bMod_fn_sound :
    ∀ {fn : Fn}, fn ∈ rtR2bMod.fns →
      ∀ {xs : Tup Val fn.as} {m : Mem 64} {Q : Post fn.rs} {X : XPost},
        rtR2bEnv fn.name fn.as fn.rs xs m Q X → Func.wp rtR2bEnv fn.body xs m Q X :=
  fun {fn} hfn {xs} {m} {Q} {X} hpre =>
    Env.ofTable_sound (List.nodup_append.mp rtR2bMod_moduleOk.nodup).1
      rtR2bMod_tableImpl fn hfn xs m Q X hpre

/-! ## Exported R2b Runtime Soundness Theorems -/

theorem lcnf_str_alloc_sound :
    ∀ xs m Q X, lcnfStrAllocSpec xs m Q X →
      Func.wp rtR2bEnv lcnf_str_alloc_body xs m Q X :=
  lcnf_str_alloc_wp

theorem lcnf_char_op_sound :
    ∀ xs m Q X, lcnfCharOpSpec xs m Q X →
      Func.wp rtR2bEnv lcnf_char_op_body xs m Q X :=
  lcnf_char_op_wp

theorem lcnf_string_push_sound :
    ∀ xs m Q X, lcnfStringPushSpec xs m Q X →
      Func.wp rtR2bEnv lcnf_string_push_body xs m Q X :=
  lcnf_string_push_wp

theorem lcnf_string_append_sound :
    ∀ xs m Q X, lcnfStringAppendSpec xs m Q X →
      Func.wp rtR2bEnv lcnf_string_append_body xs m Q X :=
  lcnf_string_append_wp

theorem lcnf_string_cmp_op_sound :
    ∀ xs m Q X, lcnfStringCmpOpSpec xs m Q X →
      Func.wp rtR2bEnv lcnf_string_cmp_op_body xs m Q X :=
  lcnf_string_cmp_op_wp

theorem lcnf_string_pos_op_sound :
    ∀ xs m Q X, lcnfStringPosOpSpec xs m Q X →
      Func.wp rtR2bEnv lcnf_string_pos_op_body xs m Q X :=
  lcnf_string_pos_op_wp

theorem lcnf_string_to_list_sound :
    ∀ xs m Q X, lcnfStringToListSpec xs m Q X →
      Func.wp rtR2bEnv lcnf_string_to_list_body xs m Q X :=
  lcnf_string_to_list_wp

theorem lcnf_string_mk_sound :
    ∀ xs m Q X, lcnfStringMkSpec xs m Q X →
      Func.wp rtR2bEnv lcnf_string_mk_body xs m Q X :=
  lcnf_string_mk_wp

theorem lcnf_ba_data_sound :
    ∀ xs m Q X, lcnfBaDataSpec xs m Q X →
      Func.wp rtR2bEnv lcnf_ba_data_body xs m Q X :=
  lcnf_ba_data_wp

theorem lcnf_array_mk_sound :
    ∀ xs m Q X, lcnfArrayMkSpec xs m Q X →
      Func.wp rtR2bEnv lcnf_array_mk_body xs m Q X :=
  lcnf_array_mk_wp

theorem lcnf_array_to_list_sound :
    ∀ xs m Q X, lcnfArrayToListSpec xs m Q X →
      Func.wp rtR2bEnv lcnf_array_to_list_body xs m Q X :=
  lcnf_array_to_list_wp

theorem lcnf_array_replicate_sound :
    ∀ xs m Q X, lcnfArrayReplicateSpec xs m Q X →
      Func.wp rtR2bEnv lcnf_array_replicate_body xs m Q X :=
  lcnf_array_replicate_wp

theorem lcnf_nat_to_str_sound :
    ∀ xs m Q X, lcnfNatToStrSpec xs m Q X →
      Func.wp rtR2bEnv lcnf_nat_to_str_body xs m Q X :=
  lcnf_nat_to_str_wp

/-! ## Concrete `Mem 64` Non-Vacuity Helpers -/

private theorem u64ListBytes_cons (v : BitVec 64) (vs : List (BitVec 64)) :
    u64ListBytes (v :: vs) = Int.toBytes 8 v.toInt ++ u64ListBytes vs :=
  u64ListBytes.eq_2 v vs

private theorem u64_bytes_len (v : BitVec 64) : (Int.toBytes 8 v.toInt).length = 8 := by
  simp [Int.toBytes]

private theorem u64ListBytes_len (xs : List (BitVec 64)) :
    (u64ListBytes xs).length = 8 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [u64ListBytes_cons, List.length_append, u64_bytes_len, ih, List.length_cons]
    omega

private theorem nvR2RtBytes_len : nvR2RtBytes.length = 34216 := by
  simp only [nvR2RtBytes, List.length_append, List.length_replicate, u64ListBytes_len,
    nvR2HdrWords, List.length_cons, List.length_nil]
  have hcap : nvArenaCap = 512 := rfl
  rw [hcap]

attribute [local grind hom] u64ListBytes_len u64_bytes_len

private def bytesSeq (a : BitVec 64) : List (List UInt8) → Mem 64 → Prop
  | [] => Std.ExtHashMap.emp
  | bs :: bss => bytes a bs ⋆ bytesSeq (a + BitVec.ofNat 64 bs.length) bss

private theorem bytesSeq_of_bytes (a : BitVec 64) (bss : List (List UInt8))
    (hfit : bss.flatten.length ≤ 2 ^ 64) {m : Mem 64}
    (h : bytes a bss.flatten m) : bytesSeq a bss m := by
  induction bss generalizing a m with
  | nil => rw [List.flatten_nil] at h; exact FC.bytes_len0 a [] rfl m h
  | cons bs bss ih =>
    rw [List.flatten_cons, bytes_append a bs _ (by simpa using hfit)] at h
    have hfit' : bss.flatten.length ≤ 2 ^ 64 := by
      simp only [List.flatten_cons, List.length_append] at hfit; omega
    exact sep_mono_r (fun _ => ih _ hfit') h

private theorem bytes_u64_eq_cell64 (a w : BitVec 64) :
    bytes a (u64ListBytes [w]) = cell64 a w := by
  rw [u64ListBytes_cons, show u64ListBytes [] = [] from rfl, List.append_nil]; rfl

@[local framecalc →]
private theorem bytes_u64_to_cell64 (a w : BitVec 64) (m : Mem 64)
    (h : bytes a (u64ListBytes [w]) m) : cell64 a w m := by
  rw [bytes_u64_eq_cell64] at h; exact h

private theorem hdr4_bytes_to_cells_mem (a w0 w1 w2 w3 : BitVec 64) (m : Mem 64)
    (h : bytes a (u64ListBytes [w0, w1, w2, w3]) m) :
    (cell64 a w0 ⋆ (cell64 (a + 8#64) w1 ⋆
      (cell64 (a + 16#64) w2 ⋆ cell64 (a + 24#64) w3))) m := by
  have hm0 : bytes a [u64ListBytes [w0], u64ListBytes [w1],
      u64ListBytes [w2], u64ListBytes [w3]].flatten m := by
    simpa only [u64ListBytes_cons, show u64ListBytes [] = [] from rfl,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using h
  have hm1 := bytesSeq_of_bytes a _ (by
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append,
      u64ListBytes_len, List.length_cons, List.length_nil]; decide) hm0
  dsimp only [bytesSeq] at hm1
  simp only [u64ListBytes_len, List.length_cons, List.length_nil,
    BitVec.add_assoc, ← BitVec.ofNat_add, bytes_u64_eq_cell64] at hm1
  framecalc using hm1

private theorem hdr4_bytes_to_cells (a w0 w1 w2 w3 : BitVec 64) (R : Mem 64 → Prop) :
    ∀ (m : Mem 64), (bytes a (u64ListBytes [w0, w1, w2, w3]) ⋆ R) m →
      (cell64 a w0 ⋆ (cell64 (a + 8#64) w1 ⋆
        (cell64 (a + 16#64) w2 ⋆ (cell64 (a + 24#64) w3 ⋆ R)))) m := by
  intro m h
  have h1 := sep_mono (fun _ => hdr4_bytes_to_cells_mem a w0 w1 w2 w3 _) h
  exact sep_cast h1 (by simp only [Std.ExtHashMap.sep_assoc])

private theorem hdr3_bytes_to_cells_mem (a w0 w1 w2 : BitVec 64) (m : Mem 64)
    (h : bytes a (u64ListBytes [w0, w1, w2]) m) :
    (cell64 a w0 ⋆ (cell64 (a + 8#64) w1 ⋆ cell64 (a + 16#64) w2)) m := by
  have hm0 : bytes a [u64ListBytes [w0], u64ListBytes [w1], u64ListBytes [w2]].flatten m := by
    simpa only [u64ListBytes_cons, show u64ListBytes [] = [] from rfl,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using h
  have hm1 := bytesSeq_of_bytes a _ (by
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append,
      u64ListBytes_len, List.length_cons, List.length_nil]; decide) hm0
  dsimp only [bytesSeq] at hm1
  simp only [u64ListBytes_len, List.length_cons, List.length_nil,
    BitVec.add_assoc, ← BitVec.ofNat_add, bytes_u64_eq_cell64] at hm1
  framecalc using hm1

private theorem hdr3_bytes_to_cells (a w0 w1 w2 : BitVec 64) (R : Mem 64 → Prop) :
    ∀ (m : Mem 64), (bytes a (u64ListBytes [w0, w1, w2]) ⋆ R) m →
      (cell64 a w0 ⋆ (cell64 (a + 8#64) w1 ⋆ (cell64 (a + 16#64) w2 ⋆ R))) m := by
  intro m h
  have h1 := sep_mono (fun _ => hdr3_bytes_to_cells_mem a w0 w1 w2 _) h
  exact sep_cast h1 (by simp only [Std.ExtHashMap.sep_assoc])

def mkStrBytes (cap : Nat) (payload : List UInt8) (len : Nat) : List UInt8 :=
  u64ListBytes [strHeaderWord, BitVec.ofNat 64 (payload.length + 1),
    BitVec.ofNat 64 cap, BitVec.ofNat 64 len] ++
  payload ++ [0] ++ List.replicate (strAllocBytes cap - (32 + payload.length + 1)) 0

private theorem strObjMem_of_bytes_mem {p : BitVec 64} {cap len : Nat} {payload : List UInt8}
    (hcap : FC.Later (cap ≤ strMaxCap)) (hlen : FC.Later (payload.length + 1 ≤ cap))
    {m : Mem 64} (h : bytes p (mkStrBytes cap payload len) m) :
    lcnfObjMem (mkStrObj p 1#32 cap payload len) m := by
  have hbound : strAllocBytes cap ≤ 2 ^ 64 := by
    have hcm : cap ≤ strMaxCap := hcap
    unfold strMaxCap at hcm; unfold strAllocBytes align8; omega
  have hfit : 32 + payload.length + 1 ≤ strAllocBytes cap := by
    have hpl : payload.length + 1 ≤ cap := hlen
    unfold strAllocBytes align8; omega
  have hm0 : bytes p
      [u64ListBytes [strHeaderWord], u64ListBytes [BitVec.ofNat 64 (payload.length + 1)],
       u64ListBytes [BitVec.ofNat 64 cap], u64ListBytes [BitVec.ofNat 64 len],
       payload, [0],
       List.replicate (strAllocBytes cap - (32 + payload.length + 1)) 0].flatten m := by
    unfold mkStrBytes at h
    simpa only [u64ListBytes_cons, show u64ListBytes [] = [] from rfl,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using h
  have hm1 := bytesSeq_of_bytes p _ (by
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append,
      u64ListBytes_len, List.length_cons, List.length_nil, List.length_replicate]; omega) hm0
  dsimp only [bytesSeq] at hm1
  simp only [u64ListBytes_len, List.length_cons, List.length_nil,
    BitVec.add_assoc, ← BitVec.ofNat_add, bytes_u64_eq_cell64] at hm1
  rw [← Std.ExtHashMap.sep_emp (lcnfObjMem _)]
  refine mkStrObj_mem_of_parts hcap hlen ?_
  framecalc using hm1

private theorem strObjMem_of_bytes (p : BitVec 64) (cap len : Nat) (payload : List UInt8)
    (R : Mem 64 → Prop) (hcap : cap ≤ strMaxCap) (hlen : payload.length + 1 ≤ cap) :
    ∀ (m : Mem 64), (bytes p (mkStrBytes cap payload len) ⋆ R) m →
      (lcnfObjMem (mkStrObj p 1#32 cap payload len) ⋆ R) m :=
  fun _ hm => sep_mono (fun _ => strObjMem_of_bytes_mem hcap hlen) hm

private theorem baObjMem_of_bytes_mem {p : BitVec 64} {cap : Nat} {data : List UInt8}
    (hcap : FC.Later (cap ≤ baMaxCap)) (hlen : FC.Later (data.length ≤ cap)) {m : Mem 64}
    (h : bytes p (u64ListBytes [baHeaderWord, BitVec.ofNat 64 data.length, BitVec.ofNat 64 cap] ++
      data ++ List.replicate (baAllocBytes cap - (24 + data.length)) 0) m) :
    lcnfObjMem (mkBaObj p 1#32 cap data) m := by
  have hbound : baAllocBytes cap ≤ 2 ^ 64 := by
    have hcm : cap ≤ baMaxCap := hcap
    unfold baMaxCap at hcm; unfold baAllocBytes align8; omega
  have hfit : 24 + data.length ≤ baAllocBytes cap := by
    have hdl : data.length ≤ cap := hlen
    unfold baAllocBytes align8; omega
  have hm0 : bytes p
      [u64ListBytes [baHeaderWord], u64ListBytes [BitVec.ofNat 64 data.length],
       u64ListBytes [BitVec.ofNat 64 cap], data,
       List.replicate (baAllocBytes cap - (24 + data.length)) 0].flatten m := by
    simpa only [u64ListBytes_cons, show u64ListBytes [] = [] from rfl,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using h
  have hm1 := bytesSeq_of_bytes p _ (by
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append,
      u64ListBytes_len, List.length_cons, List.length_nil, List.length_replicate]; omega) hm0
  dsimp only [bytesSeq] at hm1
  simp only [u64ListBytes_len, List.length_cons, List.length_nil,
    BitVec.add_assoc, ← BitVec.ofNat_add, bytes_u64_eq_cell64] at hm1
  rw [← Std.ExtHashMap.sep_emp (lcnfObjMem _)]
  refine mkBaObj_mem_of_parts ?_
  framecalc using hm1

private theorem baObjMem_of_bytes (p : BitVec 64) (cap : Nat) (data : List UInt8)
    (R : Mem 64 → Prop) (hcap : cap ≤ baMaxCap) (hlen : data.length ≤ cap) :
    ∀ (m : Mem 64),
      (bytes p (u64ListBytes [baHeaderWord, BitVec.ofNat 64 data.length, BitVec.ofNat 64 cap] ++
        data ++ List.replicate (baAllocBytes cap - (24 + data.length)) 0) ⋆ R) m →
      (lcnfObjMem (mkBaObj p 1#32 cap data) ⋆ R) m :=
  fun _ hm => sep_mono (fun _ => baObjMem_of_bytes_mem hcap hlen) hm

private theorem arrObjMem2_of_bytes_mem {p v0 v1 : BitVec 64} {m : Mem 64}
    (h : bytes p (u64ListBytes ([arrHeaderWord, 2#64, 4#64] ++ [v0, v1]) ++
      List.replicate 16 0) m) :
    lcnfObjMem (mkArrObj p 1#32 4 [v0, v1]) m := by
  have hm0 : bytes p [u64ListBytes [arrHeaderWord], u64ListBytes [2#64],
      u64ListBytes [4#64], u64ListBytes [v0], u64ListBytes [v1],
      List.replicate 16 0].flatten m := by
    simpa only [List.cons_append, List.nil_append, u64ListBytes_cons,
      show u64ListBytes [] = [] from rfl,
      List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc] using h
  have hm1 := bytesSeq_of_bytes p _ (by
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append,
      u64ListBytes_len, List.length_cons, List.length_nil, List.length_replicate]; decide) hm0
  dsimp only [bytesSeq] at hm1
  simp only [u64ListBytes_len, List.length_cons, List.length_nil,
    BitVec.add_assoc, ← BitVec.ofNat_add, bytes_u64_eq_cell64] at hm1
  have htag : (mkArrObj p 1#32 4 [v0, v1]).tag = arrayTag := rfl
  unfold lcnfObjMem
  rw [htag, ite_eq_right (by decide), ite_eq_left rfl, mkArrObj_header]
  dsimp only [mkArrObj, List.length_cons, List.length_nil]
  rw [array64_cons, array64_cons, array64_nil, Std.ExtHashMap.sep_emp]
  framecalc using hm1

private theorem arrObjMem2_of_bytes (p v0 v1 : BitVec 64) (R : Mem 64 → Prop) :
    ∀ (m : Mem 64),
      (bytes p (u64ListBytes ([arrHeaderWord, 2#64, 4#64] ++ [v0, v1]) ++
        List.replicate 16 0) ⋆ R) m →
      (lcnfObjMem (mkArrObj p 1#32 4 [v0, v1]) ⋆ R) m :=
  fun _ hm => sep_mono (fun _ => arrObjMem2_of_bytes_mem) hm

/-! ## Concrete `Mem 64` Non-Vacuity Witnesses -/

def nvStr1Addr : BitVec 64 := 0x185a8#64
def nvStr2Addr : BitVec 64 := nvStr1Addr + 40#64
def nvStr1 : LcnfObj := mkStrObj nvStr1Addr 1#32 8 [65, 66] 2
def nvStr2 : LcnfObj := mkStrObj nvStr2Addr 1#32 8 [65, 67] 2
def nvStr1Bytes : List UInt8 := mkStrBytes 8 [65, 66] 2
def nvStr2Bytes : List UInt8 := mkStrBytes 8 [65, 67] 2
def nvStrSlabMem : Mem 64 := (nvR2RtBytes ++ nvStr1Bytes ++ nvStr2Bytes).At nvRtAddr

def nvNode2Addr : BitVec 64 := nvStr1Addr
def nvNode1Addr : BitVec 64 := nvNode2Addr + 24#64
def nvNode2 : LcnfObj := mkListConsObj nvNode2Addr 1#32 (boxNat 66) 1#64
def nvNode1 : LcnfObj := mkListConsObj nvNode1Addr 1#32 (boxNat 65) nvNode2Addr
def nvConsListBytes : List UInt8 :=
  u64ListBytes [listConsHeaderWord, boxNat 66, 1#64] ++
  u64ListBytes [listConsHeaderWord, boxNat 65, nvNode2Addr]
def nvConsListSlabMem : Mem 64 := (nvR2RtBytes ++ nvConsListBytes).At nvRtAddr

def nvMpz1 : LcnfObj :=
  { addr := nvStr1Addr, rc := 1#32, csSz := 0, other := 0, tag := mpzTag,
    cap := 1, arrSize := 1, limbs := [7#64] }
def nvMpz1Bytes : List UInt8 :=
  u64ListBytes [mpzHeaderWord, 1#64 ||| (1#64 <<< 32), 7#64]
def nvMpzSlabMem : Mem 64 := (nvR2RtBytes ++ nvMpz1Bytes).At nvRtAddr

def nvClo0 : LcnfObj :=
  { addr := nvStr1Addr, rc := 1#32, csSz := 32, other := 0, tag := closureTag,
    funId := 1024#64, arity := 2, fields := [1#64] }
def nvClo0Bytes : List UInt8 :=
  u64ListBytes [nvClo0.header, nvClo0.funId, nvClo0.cloMeta, 1#64]
def nvCloSlabMem : Mem 64 := (nvR2RtBytes ++ nvClo0Bytes).At nvRtAddr

private theorem nvRtMem_inv : (rtC0Inv nvRtAddr nvRtSt) (nvR2RtBytes.At nvRtAddr) := by
  have h := nvRtSt_inv (R := Std.ExtHashMap.emp) (by
    rw [Std.ExtHashMap.sep_emp]; rfl)
  rw [Std.ExtHashMap.sep_emp] at h
  exact h

@[local framecalc →]
private theorem fc_nvRt_to_inv (m : Mem 64) (h : bytes nvRtAddr nvR2RtBytes m) :
    rtC0Inv nvRtAddr nvRtSt m :=
  h ▸ nvRtMem_inv

@[local framecalc ←]
private theorem fc_mkListConsObj (p hd tl : BitVec 64)
    (hp0 : FC.Later (p ≠ 0#64)) (hp8 : FC.Later (p.toNat % 8 = 0)) (m : Mem 64)
    (hm : (cell64 p listConsHeaderWord ⋆ cell64 (p + 8#64) hd ⋆ cell64 (p + 16#64) tl) m) :
    lcnfObjMem (mkListConsObj p 1#32 hd tl) m := by
  rw [← Std.ExtHashMap.sep_emp (lcnfObjMem _)]
  exact mkListConsObj_mem hp0 hp8 (by rwa [Std.ExtHashMap.sep_emp])

private theorem nvStr1Addr_eq : nvRtAddr + BitVec.ofNat 64 nvR2RtBytes.length = nvStr1Addr := by
  rw [nvR2RtBytes_len]; decide

private theorem bytesSeq_slab3 (b1 b2 : List UInt8) (h1 : b1.length ≤ 1000) (h2 : b2.length ≤ 1000)
    {m : Mem 64} (hm : bytes nvRtAddr (nvR2RtBytes ++ b1 ++ b2) m) :
    (bytes nvRtAddr nvR2RtBytes ⋆ bytes (nvRtAddr + 34216#64) b1 ⋆
      bytes (nvRtAddr + 34216#64 + BitVec.ofNat 64 b1.length) b2) m := by
  have h0 := nvR2RtBytes_len
  have hm' : bytes nvRtAddr [nvR2RtBytes, b1, b2].flatten m := by
    simp only [List.flatten_cons, List.flatten_nil, List.append_nil]
    simpa only [List.append_assoc] using hm
  have hs := bytesSeq_of_bytes nvRtAddr [nvR2RtBytes, b1, b2]
    (by simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.length_append,
      h0]; omega) hm'
  dsimp only [bytesSeq] at hs
  rw [h0, Std.ExtHashMap.sep_emp] at hs
  exact sep_cast hs (by rw [Std.ExtHashMap.sep_assoc])

private theorem bytesSeq_slab2 (b : List UInt8) (hb : b.length ≤ 1000) {m : Mem 64}
    (hm : bytes nvRtAddr (nvR2RtBytes ++ b) m) :
    (bytes nvRtAddr nvR2RtBytes ⋆ bytes nvStr1Addr b) m := by
  have h0 := nvR2RtBytes_len
  rw [bytes_append nvRtAddr nvR2RtBytes b (by omega), nvStr1Addr_eq] at hm
  exact hm

private theorem nvStrSlabMem_split :
    (rtC0Inv nvRtAddr nvRtSt ⋆ lcnfObjMem nvStr1 ⋆ lcnfObjMem nvStr2) nvStrSlabMem := by
  have hm := bytesSeq_slab3 nvStr1Bytes nvStr2Bytes
    (by decide) (by decide) (m := nvStrSlabMem) rfl
  rw [show nvStr1Bytes.length = 40 by decide] at hm
  have : nvRtAddr + 34216#64 = nvStr1Addr := by decide
  have : nvStr1Addr + BitVec.ofNat 64 40 = nvStr2Addr := rfl
  dsimp only [nvStr1, nvStr2]
  dsimp only [nvStr1Bytes, nvStr2Bytes] at hm
  framecalc [← strObjMem_of_bytes_mem] <;> decide

private theorem nvConsListSlabMem_split :
    (rtC0Inv nvRtAddr nvRtSt ⋆ lcnfHeap [nvNode1, nvNode2]) nvConsListSlabMem := by
  have hm := bytesSeq_slab3 (u64ListBytes [listConsHeaderWord, boxNat 66, 1#64])
    (u64ListBytes [listConsHeaderWord, boxNat 65, nvNode2Addr]) (by decide) (by decide)
    (m := nvConsListSlabMem)
    (by unfold nvConsListSlabMem nvConsListBytes; rw [← List.append_assoc]; rfl)
  rw [show (u64ListBytes [listConsHeaderWord, boxNat 66, 1#64]).length = 24 by decide] at hm
  have : nvRtAddr + 34216#64 = nvNode2Addr := by decide
  have : nvNode2Addr + 24#64 = nvNode1Addr := rfl
  dsimp only [lcnfHeap, nvNode1, nvNode2]
  framecalc [→ hdr3_bytes_to_cells_mem] <;> decide

private theorem nvMpzSlabMem_split :
    (rtC0Inv nvRtAddr nvRtSt ⋆ lcnfHeap [nvMpz1]) nvMpzSlabMem := by
  have hm := bytesSeq_slab2 nvMpz1Bytes (by decide) (m := nvMpzSlabMem) rfl
  dsimp only [lcnfHeap]
  rw [r2b_lcnfObjMem_mpz_eq rfl]
  have hmeta : nvMpz1.mpzMeta = (1#64 ||| (1#64 <<< 32)) := by decide
  have hhdr : nvMpz1.header = mpzHeaderWord := by decide
  rw [hhdr, hmeta, show nvMpz1.addr = nvStr1Addr from rfl, show nvMpz1.limbs = [7#64] from rfl,
    array64_cons, array64_nil, Std.ExtHashMap.sep_emp]
  dsimp only [nvMpz1Bytes] at hm
  framecalc [→ hdr3_bytes_to_cells_mem]

private theorem nvCloSlabMem_split :
    (rtC0Inv nvRtAddr nvRtSt ⋆ lcnfObjMem nvClo0) nvCloSlabMem := by
  have hm := bytesSeq_slab2 nvClo0Bytes (by decide) (m := nvCloSlabMem) rfl
  have hobj : lcnfObjMem nvClo0 =
      cell64 nvStr1Addr nvClo0.header ⋆ cell64 (nvStr1Addr + 8#64) nvClo0.funId ⋆
        cell64 (nvStr1Addr + 16#64) nvClo0.cloMeta ⋆ array64 (nvStr1Addr + 24#64) [1#64] ⋆
        region (nvStr1Addr + 32#64) 0 := rfl
  rw [hobj, array64_cons, array64_nil, Std.ExtHashMap.sep_emp]
  dsimp only [nvClo0Bytes] at hm
  framecalc [→ hdr4_bytes_to_cells_mem]

private theorem nvBaSlabMem_split :
    (rtC0Inv nvRtAddr nvRtSt ⋆ lcnfHeap [nvBa1] ⋆ bytes nvBa2Addr nvBa2Bytes)
      nvBaSlabMem := by
  have hm := bytesSeq_slab3 nvBa1Bytes nvBa2Bytes
    (by decide) (by decide) (m := nvBaSlabMem) rfl
  rw [show nvBa1Bytes.length = 32 by decide] at hm
  have : nvRtAddr + 34216#64 = nvBa1Addr := rfl
  have : nvBa1Addr + BitVec.ofNat 64 32 = nvBa2Addr := rfl
  have hba1 : nvBa1Bytes =
      u64ListBytes [baHeaderWord, BitVec.ofNat 64 2, BitVec.ofNat 64 8] ++
        [65, 66] ++ List.replicate (baAllocBytes 8 - (24 + 2)) 0 := by decide
  rw [hba1] at hm
  dsimp only [lcnfHeap, nvBa1]
  framecalc [← baObjMem_of_bytes_mem] <;> decide

private theorem nvArrSlabMem_split :
    (rtC0Inv nvRtAddr nvRtSt ⋆ lcnfHeap [nvArr1] ⋆ bytes nvArr2Addr nvArr2Bytes)
      nvArrSlabMem := by
  have hm := bytesSeq_slab3 nvArr1Bytes nvArr2Bytes
    (by decide) (by decide) (m := nvArrSlabMem) rfl
  rw [show nvArr1Bytes.length = 56 by decide] at hm
  have : nvRtAddr + 34216#64 = nvArr1Addr := rfl
  have : nvArr1Addr + BitVec.ofNat 64 56 = nvArr2Addr := rfl
  have harr1 : nvArr1Bytes =
      u64ListBytes ([arrHeaderWord, 2#64, 4#64] ++ [3#64, 5#64]) ++ List.replicate 16 0 := by
    decide
  rw [harr1] at hm
  dsimp only [lcnfHeap, nvArr1]
  framecalc [← arrObjMem2_of_bytes_mem]

private theorem nvStr1_canon : StrCanon nvStr1 := by
  refine ⟨by decide, by decide, by decide, rfl, rfl, rfl, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

private theorem nvStr2_canon : StrCanon nvStr2 := by
  refine ⟨by decide, by decide, by decide, rfl, rfl, rfl, by decide, by decide, by decide,
    by decide, by decide, by decide⟩

private theorem nvStr1_wf : nvStr1.Wf := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_⟩
  simp [nvStr1, mkStrObj, closureTag, arrayTag, sarrayTag, stringTag]

private theorem nvStr2_wf : nvStr2.Wf := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_⟩
  simp [nvStr2, mkStrObj, closureTag, arrayTag, sarrayTag, stringTag]

private theorem nvNode2_canon : ListConsCanon nvNode2 := by
  refine ⟨by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl⟩

private theorem nvNode1_canon : ListConsCanon nvNode1 := by
  refine ⟨by decide, by decide, by decide, rfl, rfl, rfl, rfl, rfl⟩

private theorem nvNode2_wf : nvNode2.Wf := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_⟩
  simp [nvNode2, mkListConsObj, closureTag, arrayTag, sarrayTag, stringTag, mpzTag, listConsTag]

private theorem nvNode1_wf : nvNode1.Wf := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_⟩
  simp [nvNode1, mkListConsObj, closureTag, arrayTag, sarrayTag, stringTag, mpzTag, listConsTag]

private theorem nvBa1_canon : BaCanon nvBa1 := by
  refine ⟨by decide, by decide, by decide, rfl, rfl, rfl, rfl, by decide, by decide⟩

private theorem nvBa1_wf : nvBa1.Wf := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_⟩
  simp [nvBa1, mkBaObj, closureTag, arrayTag, sarrayTag]

private theorem nvArr1_canon : ArrCanon nvArr1 := by
  refine ⟨by decide, by decide, by decide, rfl, rfl, rfl, by decide, by decide⟩

private theorem nvArr1_wf : nvArr1.Wf := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_⟩
  simp [nvArr1, mkArrObj, closureTag, arrayTag]

private theorem nvMpz1_canon : MpzCanon nvMpz1 := by
  refine ⟨by decide, by decide, by decide, rfl, rfl, rfl, by decide, by decide, by decide⟩

private theorem natToDecimalBytes_0 : natToDecimalBytes 0 = [48] := by
  simp [natToDecimalBytes]

private theorem natToDecimalBytes_7 : natToDecimalBytes 7 = [55] := by
  rw [natToDecimalBytes, ite_eq_right (by decide),
    natDigitsRev.eq_def, dite_eq_right (by decide),
    natDigitsRev.eq_def, dite_eq_left (by decide)]
  decide

private theorem natToDecimalBytes_42 : natToDecimalBytes 42 = [52, 50] := by
  rw [natToDecimalBytes, ite_eq_right (by decide),
    natDigitsRev.eq_def, dite_eq_right (by decide),
    natDigitsRev.eq_def, dite_eq_right (by decide),
    natDigitsRev.eq_def, dite_eq_left (by decide)]
  decide

private theorem utf8DecodeFrom_65_66 : utf8DecodeFrom [65, 66] 0 = [boxNat 65, boxNat 66] := by
  rw [utf8DecodeFrom.eq_1, dite_eq_left (by decide),
    show 0 + utf8DecodeStepAt [65, 66] 0 = 1 from by decide,
    utf8DecodeFrom.eq_1, dite_eq_left (by decide),
    show 1 + utf8DecodeStepAt [65, 66] 1 = 2 from by decide,
    utf8DecodeFrom.eq_1, dite_eq_right (by decide)]
  decide

theorem nv_lcnf_char_op :
    Func.wp rtR2bEnv lcnf_char_op_body (nvRtAddr, 0#64, boxNat 0x03b1, ())
      (nvR2RtBytes.At nvRtAddr)
      (fun (r, _) m' => r = 0x03b1#64 ∧ m' = nvR2RtBytes.At nvRtAddr)
      (fun _ _ _ _ => False) ∧
    Func.wp rtR2bEnv lcnf_char_op_body (nvRtAddr, 1#64, 0x1f600#64, ())
      (nvR2RtBytes.At nvRtAddr)
      (fun (r, _) m' => r = boxNat 4 ∧ m' = nvR2RtBytes.At nvRtAddr)
      (fun _ _ _ _ => False) := by
  constructor
  · apply lcnf_char_op_sound
    rw [lcnfCharOpSpec, ite_eq_left (Or.inl rfl)]
    exact ⟨by decide, rfl⟩
  · apply lcnf_char_op_sound
    rw [lcnfCharOpSpec, ite_eq_left (Or.inr rfl)]
    exact ⟨by decide, rfl⟩

theorem nv_lcnf_str_alloc :
    Func.wp rtR2bEnv lcnf_str_alloc_body (nvRtAddr, 4#64, 3#64, ())
      (nvR2RtBytes.At nvRtAddr)
      (fun (p, _) m' => p ≠ 0#64 ∧ p.toNat % 8 = 0 ∧
        ∃ st', st'.PreservesMeta nvRtSt ∧ st'.rem ≤ nvRtSt.rem ∧
          (rtC0Inv nvRtAddr st' ⋆ cell64 p strHeaderWord ⋆ cell64 (p + 8#64) 5#64 ⋆
            cell64 (p + 16#64) 5#64 ⋆ cell64 (p + 24#64) 3#64 ⋆
            region (p + 32#64) 4 ⋆ bytes (p + 36#64) [0] ⋆
            region (p + 37#64) (strAllocBytes 5 - 37)) m')
      (fun _ _ _ _ => False) := by
  apply lcnf_str_alloc_sound
  rw [lcnfStrAllocSpec, ite_eq_right (by decide)]
  have hm0 : (rtC0Inv nvRtAddr nvRtSt ⋆ Std.ExtHashMap.emp) (nvR2RtBytes.At nvRtAddr) := by
    rw [Std.ExtHashMap.sep_emp]; exact nvRtMem_inv
  refine ⟨nvRtSt, Std.ExtHashMap.emp, Or.inr (by decide), hm0,
    fun p st' m' hp0 hp8 hpr hrem _ hm' => ?_⟩
  rw [Std.ExtHashMap.sep_emp] at hm'
  exact ⟨hp0, hp8, st', hpr, hrem, by simpa [BitVec.add_assoc] using hm'⟩

theorem nv_lcnf_string_push :
    Func.wp rtR2bEnv lcnf_string_push_body (nvRtAddr, nvStr1Addr, 67#64, ())
      nvStrSlabMem
      (fun (r, _) m' => r = nvStr1Addr ∧
        (rtC0Inv nvRtAddr nvRtSt ⋆
          lcnfObjMem (mkStrObj nvStr1Addr 1#32 8 [65, 66, 67] 3) ⋆
          lcnfObjMem nvStr2) m')
      (fun _ _ _ _ => False) := by
  apply lcnf_string_push_sound
  refine ⟨nvRtSt, nvStr1, lcnfObjMem nvStr2, rfl, nvStr1_canon,
    sep_cast nvStrSlabMem_split (by simp only [Std.ExtHashMap.sep_assoc]), ?_⟩
  have hcp : BitVec.toNat (67#64 &&& 4294967295#64) = 67 := by decide
  have hbs : strPayload nvStr1 ++ utf8EncodeBytes (BitVec.toNat (67#64 &&& 4294967295#64)) =
      [65, 66, 67] := by decide
  have hnMax :
      ¬ strMaxCap ≤
        (strPayload nvStr1 ++ utf8EncodeBytes (67#64 &&& 4294967295#64).toNat).length := by
    decide
  rw [ite_eq_right hnMax]
  have hin : nvStr1.rc = 1#32 ∧
      (strPayload nvStr1 ++ utf8EncodeBytes (67#64 &&& 4294967295#64).toNat).length + 1 ≤
        nvStr1.cap := by
    decide
  refine ⟨fun h => absurd hin h, fun r st' m' _ _ _ _ hin' hcan hm' => ?_⟩
  rcases hin' hin with ⟨rfl, rfl⟩
  rw [hbs] at hm'
  have hlen : (nvStr1.strLen + 1) % 2 ^ 64 = 3 := by decide
  have hkeep :
      (if nvStr1.rc = 1#32 then Std.ExtHashMap.emp
       else lcnfObjMem (nvStr1.withRc (decNonExclRc nvStr1.rc))) = Std.ExtHashMap.emp :=
    ite_eq_left (by decide)
  rw [ite_eq_left (show nvStr1.rc = 1#32 ∧
      ([65, 66, 67] : List UInt8).length + 1 ≤ nvStr1.cap from by decide),
    show nvStr1.cap = 8 from rfl, hlen, hkeep, Std.ExtHashMap.sep_emp] at hm'
  exact ⟨rfl, sep_cast hm' (by simp only [Std.ExtHashMap.sep_assoc])⟩

theorem nv_lcnf_string_append :
    Func.wp rtR2bEnv lcnf_string_append_body (nvRtAddr, nvStr1Addr, nvStr2Addr, ())
      nvStrSlabMem
      (fun (r, _) m' => r = nvStr1Addr ∧
        (rtC0Inv nvRtAddr nvRtSt ⋆
          lcnfHeap [mkStrObj nvStr1Addr 1#32 8 [65, 66, 65, 67] 4, nvStr2]) m')
      (fun _ _ _ _ => False) := by
  apply lcnf_string_append_sound
  refine ⟨nvRtSt, nvStr1, nvStr2, [nvStr1, nvStr2], Std.ExtHashMap.emp,
    by simp, rfl, nvStr1_canon, by simp, rfl, nvStr2_canon,
    fun o ho => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
      rcases ho with rfl | rfl <;> first | exact nvStr1_wf | exact nvStr2_wf,
    by
      rw [Std.ExtHashMap.sep_emp]
      simpa [lcnfHeap, Std.ExtHashMap.sep_emp, Std.ExtHashMap.sep_assoc] using nvStrSlabMem_split,
    ?_⟩
  rw [ite_eq_right (by decide), ite_eq_right (by decide)]
  have hin :
      nvStr1.rc = 1#32 ∧ (strPayload nvStr1 ++ strPayload nvStr2).length + 1 ≤ nvStr1.cap := by
    decide
  refine ⟨fun h => absurd hin h, fun r st' objs' m' _ _ _ _ hin' _ hm' => ?_⟩
  rcases hin' hin with ⟨rfl, rfl, rfl⟩
  rw [Std.ExtHashMap.sep_emp] at hm'
  have hmmap : List.map (fun o => if o.addr = nvStr1Addr then
      mkStrObj nvStr1Addr 1#32 nvStr1.cap (strPayload nvStr1 ++ strPayload nvStr2)
        ((nvStr1.strLen + nvStr2.strLen) % 2 ^ 64) else o) [nvStr1, nvStr2] =
      [mkStrObj nvStr1Addr 1#32 8 [65, 66, 65, 67] 4, nvStr2] := by
    rw [List.map_cons, List.map_cons, List.map_nil, ite_eq_left (by decide),
      ite_eq_right (by decide)]
    have hp : strPayload nvStr1 ++ strPayload nvStr2 = [65, 66, 65, 67] := by decide
    have hl : (nvStr1.strLen + nvStr2.strLen) % 2 ^ 64 = 4 := by decide
    have hc : nvStr1.cap = 8 := rfl
    rw [hp, hl, hc]
  rw [hmmap] at hm'
  exact ⟨rfl, hm'⟩

theorem nv_lcnf_string_cmp_op :
    Func.wp rtR2bEnv lcnf_string_cmp_op_body (nvRtAddr, 1#64, nvStr1Addr, nvStr2Addr, ())
      nvStrSlabMem
      (fun (r, _) m' => r = 1#64 ∧ m' = nvStrSlabMem)
      (fun _ _ _ _ => False) := by
  apply lcnf_string_cmp_op_sound
  rw [lcnfStringCmpOpSpec, ite_eq_left (Or.inr (Or.inl rfl)), ite_eq_right (by decide)]
  refine ⟨nvStr1, nvStr2, rtC0Inv nvRtAddr nvRtSt, rfl, nvStr1_canon, rfl, nvStr2_canon,
    sep_cast nvStrSlabMem_split (by
      rw [Std.ExtHashMap.sep_assoc, Std.ExtHashMap.sep_comm (rtC0Inv nvRtAddr nvRtSt)]),
    ⟨by decide, rfl⟩⟩

theorem nv_lcnf_string_pos_op :
    Func.wp rtR2bEnv lcnf_string_pos_op_body
      (nvRtAddr, 0#64, nvStr1Addr, boxNat 1, 0#64, ()) nvStrSlabMem
      (fun (r, _) m' => r = 66#64 ∧
        (rtC0Inv nvRtAddr nvRtSt ⋆ lcnfObjMem nvStr1 ⋆ lcnfObjMem nvStr2) m')
      (fun _ _ _ _ => False) := by
  apply lcnf_string_pos_op_sound
  refine ⟨nvRtSt, nvStr1, [], lcnfObjMem nvStr2, rfl, nvStr1_canon,
    fun h => by exact absurd h.1 (by decide), fun o ho => by contradiction,
    by
      simpa [lcnfHeap, Std.ExtHashMap.sep_emp, Std.ExtHashMap.sep_assoc] using nvStrSlabMem_split,
    ?_⟩
  rw [ite_eq_left (Or.inl rfl)]
  intro objs' m' hm'
  dsimp only [objs'] at hm'
  rw [ite_eq_right (by decide)] at hm'
  simp only [lcnfHeap, Std.ExtHashMap.sep_emp] at hm'
  exact ⟨by decide, sep_cast hm' (by simp only [Std.ExtHashMap.sep_assoc])⟩

theorem nv_lcnf_string_to_list :
    Func.wp rtR2bEnv lcnf_string_to_list_body (nvRtAddr, nvStr1Addr, ())
      nvStrSlabMem
      (fun (res, _) m' => ∃ st' resObjs objs',
        st'.PreservesMeta nvRtSt ∧ st'.rem ≤ nvRtSt.rem ∧
        ExclListMem res [boxNat 65, boxNat 66] resObjs ∧ DecObjRel nvStr1Addr [nvStr1] objs' ∧
        (rtC0Inv nvRtAddr st' ⋆ lcnfHeap resObjs ⋆ lcnfHeap objs' ⋆ lcnfObjMem nvStr2) m')
      (fun _ _ _ _ => False) := by
  apply lcnf_string_to_list_sound
  have hcps : utf8DecodeFrom (strPayload nvStr1) 0 = [boxNat 65, boxNat 66] := by
    have hp : strPayload nvStr1 = [65, 66] := by decide
    rw [hp, utf8DecodeFrom_65_66]
  refine ⟨nvRtSt, nvStr1, [nvStr1], lcnfObjMem nvStr2, by simp, rfl, nvStr1_canon,
    fun o ho => by simp at ho; subst ho; exact nvStr1_wf,
    fun _ => ⟨by decide,
      fun o ho f hf => by
        simp at ho; subst ho; simp [LcnfObj.childFields, nvStr1, mkStrObj, stringTag] at hf,
      ⟨fun p hp hp0 => by simp at hp; subst hp; exact absurd hp0 (by decide),
       fun y hy _ => by
        simp at hy; subst hy
        simp [nonPersistRefs, LcnfObj.childFields, nvStr1, mkStrObj, stringTag, nvStr1Addr]⟩⟩,
    by rw [hcps]; decide,
    by simpa [lcnfHeap, Std.ExtHashMap.sep_emp, Std.ExtHashMap.sep_assoc] using nvStrSlabMem_split,
    fun res st' resObjs objs' m' hpr hrem hex hdec hm' => ?_⟩
  rw [hcps] at hex
  exact ⟨st', resObjs, objs', hpr, hrem, hex, hdec, hm'⟩

theorem nv_lcnf_string_mk :
    Func.wp rtR2bEnv lcnf_string_mk_body (nvRtAddr, nvNode1Addr, ())
      nvConsListSlabMem
      (fun (r, _) m' => r ≠ 0#64 ∧ r.toNat % 8 = 0 ∧
        ∃ st' objs', st'.PreservesMeta nvRtSt ∧ st'.rem ≤ nvRtSt.rem ∧
          DecObjRel nvNode1Addr [nvNode1, nvNode2] objs' ∧
          (rtC0Inv nvRtAddr st' ⋆ lcnfObjMem (mkStrObj r 1#32 3 [65, 66] 2) ⋆
            lcnfHeap objs') m')
      (fun _ _ _ _ => False) := by
  apply lcnf_string_mk_sound
  have his : IsListInHeap [nvNode1, nvNode2] nvNode1Addr [boxNat 65, boxNat 66] :=
    IsListInHeap.cons (by simp) rfl nvNode1_canon rfl (by decide)
      (IsListInHeap.cons (by simp) rfl nvNode2_canon rfl (by decide) IsListInHeap.nil)
  have hwf : ∀ o ∈ [nvNode1, nvNode2], o.Wf := fun o ho => by
    simp at ho; rcases ho with rfl | rfl <;> first | exact nvNode1_wf | exact nvNode2_wf
  have hne : nvNode1Addr ≠ 1#64 → ∃ o ∈ [nvNode1, nvNode2], o.addr = nvNode1Addr ∧
      (o.rc = 1#32 → [nvNode1, nvNode2].length ≤ nvRtSt.workCap ∧
        lcnfHeapClosed [nvNode1, nvNode2] ∧ RcSound nvNode1Addr [nvNode1, nvNode2]) := by
    intro _
    refine ⟨nvNode1, by simp, rfl, fun _ => ⟨by decide, ?_, ?_⟩⟩
    · intro o ho f hf hf0
      simp at ho; rcases ho with rfl | rfl
      · simp [LcnfObj.childFields, nvNode1, mkListConsObj, listConsTag] at hf
        rcases hf with rfl | rfl
        · exact absurd hf0 (by decide)
        · exact ⟨nvNode2, by simp, rfl⟩
      · simp [LcnfObj.childFields, nvNode2, mkListConsObj, listConsTag] at hf
        rcases hf with rfl | rfl <;> exact absurd hf0 (by decide)
    · refine ⟨fun p hp hp0 => by
        simp at hp; rcases hp with rfl | rfl <;> exact absurd hp0 (by decide),
        fun y hy _ => by
          simp at hy; rcases hy with rfl | rfl
          · rw [show nonPersistRefs [nvNode1, nvNode2] nvNode1.addr = 0 from by decide]; decide
          · rw [show nonPersistRefs [nvNode1, nvNode2] nvNode2.addr = 1 from by decide]; decide⟩
  refine ⟨nvRtSt, [boxNat 65, boxNat 66], [nvNode1, nvNode2], Std.ExtHashMap.emp,
    his, hwf, hne, by rw [Std.ExtHashMap.sep_emp]; exact nvConsListSlabMem_split, ?_⟩
  rw [ite_eq_right (by decide)]
  refine ⟨Or.inr (by decide), fun r st' objs' m' hr0 hr8 hpr hrem hcan hdec hm' => ?_⟩
  rw [Std.ExtHashMap.sep_emp] at hm'
  have hbs : utf8EncodeList [boxNat 65, boxNat 66] = [65, 66] := by decide
  rw [hbs] at hm'
  exact ⟨hr0, hr8, st', objs', hpr, hrem, hdec, hm'⟩

theorem nv_lcnf_ba_data :
    Func.wp rtR2bEnv lcnf_ba_data_body (nvRtAddr, nvBa1Addr, ())
      nvBaSlabMem
      (fun (arr, _) m' => arr ≠ 0#64 ∧ arr.toNat % 8 = 0 ∧
        ∃ st' objs', st'.PreservesMeta nvRtSt ∧ st'.rem ≤ nvRtSt.rem ∧
          DecObjRel nvBa1Addr [nvBa1] objs' ∧
          (rtC0Inv nvRtAddr st' ⋆ lcnfObjMem (mkArrObj arr 1#32 2 [boxNat 65, boxNat 66]) ⋆
            lcnfHeap objs' ⋆ bytes nvBa2Addr nvBa2Bytes) m')
      (fun _ _ _ _ => False) := by
  apply lcnf_ba_data_sound
  refine ⟨nvRtSt, nvBa1, [nvBa1], bytes nvBa2Addr nvBa2Bytes, by simp, rfl, nvBa1_canon,
    fun o ho => by simp at ho; subst ho; exact nvBa1_wf,
    fun _ => ⟨by decide,
      fun o ho f hf => by
        simp at ho; subst ho; simp [LcnfObj.childFields, nvBa1, mkBaObj, sarrayTag] at hf,
      ⟨fun p hp hp0 => by simp at hp; subst hp; exact absurd hp0 (by decide),
       fun y hy _ => by
         simp at hy; subst hy
         simp [nonPersistRefs, LcnfObj.childFields, nvBa1, mkBaObj, sarrayTag]⟩⟩,
    nvBaSlabMem_split, ?_⟩
  rw [ite_eq_right (by decide)]
  refine ⟨Or.inr (by decide), fun arr st' objs' m' ha0 ha8 hpr hrem hcan hdec hm' => ?_⟩
  exact ⟨ha0, ha8, st', objs', hpr, hrem, hdec, by
    simpa [nvBa1, mkBaObj] using hm'⟩

theorem nv_lcnf_array_mk :
    Func.wp rtR2bEnv lcnf_array_mk_body (nvRtAddr, nvNode1Addr, ())
      nvConsListSlabMem
      (fun (arr, _) m' => arr ≠ 0#64 ∧ arr.toNat % 8 = 0 ∧
        ∃ st' objs', st'.PreservesMeta nvRtSt ∧ st'.rem ≤ nvRtSt.rem ∧
          DecObjRel nvNode1Addr [nvNode1, nvNode2] objs' ∧
          (rtC0Inv nvRtAddr st' ⋆ lcnfObjMem (mkArrObj arr 1#32 2 [boxNat 65, boxNat 66]) ⋆
            lcnfHeap objs') m')
      (fun _ _ _ _ => False) := by
  apply lcnf_array_mk_sound
  have his : IsListInHeap [nvNode1, nvNode2] nvNode1Addr [boxNat 65, boxNat 66] :=
    IsListInHeap.cons (by simp) rfl nvNode1_canon rfl (by decide)
      (IsListInHeap.cons (by simp) rfl nvNode2_canon rfl (by decide) IsListInHeap.nil)
  have hwf : ∀ o ∈ [nvNode1, nvNode2], o.Wf := fun o ho => by
    simp at ho; rcases ho with rfl | rfl <;> first | exact nvNode1_wf | exact nvNode2_wf
  have hsc : ∀ v ∈ [boxNat 65, boxNat 66],
      v = 0#64 ∨ v &&& 1#64 ≠ 0#64 ∨ ∃ o ∈ [nvNode1, nvNode2], o.addr = v := by
    intro v hv; simp at hv; rcases hv with rfl | rfl <;> exact Or.inr (Or.inl (by decide))
  refine ⟨nvRtSt, [boxNat 65, boxNat 66], [nvNode1, nvNode2], Std.ExtHashMap.emp,
    his, hwf, hsc, by rw [Std.ExtHashMap.sep_emp]; exact nvConsListSlabMem_split, ?_⟩
  rw [ite_eq_right (by decide)]
  have hinc : incElemsList [boxNat 65, boxNat 66] [nvNode1, nvNode2] = [nvNode1, nvNode2] := by
    simp [incElemsList.eq_2, incElemsList.eq_1, incObjList, boxNat]
  rw [hinc]
  refine ⟨fun _ => ⟨nvNode1, by simp, rfl, fun _ => ⟨by decide,
    fun o ho f hf hf0 => by
      simp at ho; rcases ho with rfl | rfl
      · simp [LcnfObj.childFields, nvNode1, mkListConsObj, listConsTag] at hf
        rcases hf with rfl | rfl
        · exact absurd hf0 (by decide)
        · exact ⟨nvNode2, by simp, rfl⟩
      · simp [LcnfObj.childFields, nvNode2, mkListConsObj, listConsTag] at hf
        rcases hf with rfl | rfl <;> exact absurd hf0 (by decide),
    ⟨fun p hp hp0 => by
       simp at hp; rcases hp with rfl | rfl <;> exact absurd hp0 (by decide),
     fun y hy _ => by
       simp at hy; rcases hy with rfl | rfl
       · rw [show nonPersistRefs [nvNode1, nvNode2] nvNode1.addr = 0 from by decide]; decide
       · rw [show nonPersistRefs [nvNode1, nvNode2] nvNode2.addr = 1 from by decide]; decide⟩⟩⟩,
    Or.inr (by decide), fun arr st' objs' m' ha0 ha8 hpr hrem hcan hdec hm' => ?_⟩
  rw [Std.ExtHashMap.sep_emp] at hm'
  exact ⟨ha0, ha8, st', objs', hpr, hrem, hdec, hm'⟩

theorem nv_lcnf_array_to_list :
    Func.wp rtR2bEnv lcnf_array_to_list_body (nvRtAddr, nvArr1Addr, ())
      nvArrSlabMem
      (fun (res, _) m' => ∃ st' resObjs objs',
        st'.PreservesMeta nvRtSt ∧ st'.rem ≤ nvRtSt.rem ∧
        ExclListMem res [3#64, 5#64] resObjs ∧ DecObjRel nvArr1Addr [nvArr1] objs' ∧
        (rtC0Inv nvRtAddr st' ⋆ lcnfHeap resObjs ⋆ lcnfHeap objs' ⋆
          bytes nvArr2Addr nvArr2Bytes) m')
      (fun _ _ _ _ => False) := by
  apply lcnf_array_to_list_sound
  have hinc : incElemsList nvArr1.fields.reverse [nvArr1] = [nvArr1] := by
    simp [incElemsList.eq_2, incElemsList.eq_1, incObjList, nvArr1, mkArrObj]
  refine ⟨nvRtSt, nvArr1, [nvArr1], bytes nvArr2Addr nvArr2Bytes, by simp, rfl, nvArr1_canon,
    fun o ho => by simp at ho; subst ho; exact nvArr1_wf,
    fun v hv => by
      simp [nvArr1, mkArrObj] at hv; rcases hv with rfl | rfl <;> exact Or.inr (Or.inl (by decide)),
    ?_, by decide, nvArrSlabMem_split, fun res st' resObjs objs' m' hpr hrem hex hdec hm' => ?_⟩
  · rw [hinc]
    refine ⟨nvArr1, by simp, rfl, fun _ => ⟨by decide,
      fun o ho f hf hf0 => by
        simp at ho; subst ho; simp [LcnfObj.childFields, nvArr1, mkArrObj] at hf
        rcases hf with rfl | rfl <;> exact absurd hf0 (by decide),
      ⟨fun p hp hp0 => by simp at hp; subst hp; exact absurd hp0 (by decide),
       fun y hy _ => by
         simp at hy; subst hy
         rw [show nonPersistRefs [nvArr1] nvArr1.addr = 0 from by decide]; decide⟩⟩⟩
  · rw [hinc] at hdec
    exact ⟨st', resObjs, objs', hpr, hrem, hex, hdec, hm'⟩

theorem nv_lcnf_array_replicate :
    Func.wp rtR2bEnv lcnf_array_replicate_body (nvRtAddr, boxNat 2, 7#64, ())
      (nvR2RtBytes.At nvRtAddr)
      (fun (arr, _) m' => arr ≠ 0#64 ∧ arr.toNat % 8 = 0 ∧
        ∃ st', st'.PreservesMeta nvRtSt ∧ st'.rem ≤ nvRtSt.rem ∧
          (rtC0Inv nvRtAddr st' ⋆ lcnfObjMem (mkArrObj arr 1#32 2 [7#64, 7#64])) m')
      (fun _ _ _ _ => False) := by
  apply lcnf_array_replicate_sound
  rw [lcnfArrayReplicateSpec, ite_eq_right (by decide)]
  have hm0 : (rtC0Inv nvRtAddr nvRtSt ⋆ lcnfHeap [] ⋆ Std.ExtHashMap.emp)
      (nvR2RtBytes.At nvRtAddr) := by
    simp only [lcnfHeap, Std.ExtHashMap.sep_emp]; exact nvRtMem_inv
  refine ⟨nvRtSt, [], Std.ExtHashMap.emp, Or.inr (by decide),
    fun o ho => by contradiction, fun h => by simp at h, fun h => by simp at h, hm0,
    fun arr st' objs' m' ha0 ha8 hpr hrem hcan _ _ hgt hm' => ?_⟩
  have h1gt : 1 < (boxNat 2 >>> 1).toNat := by decide
  have hobj := hgt h1gt
  rw [ite_eq_left (by decide)] at hobj
  subst hobj
  simp only [lcnfHeap, Std.ExtHashMap.sep_emp, show (boxNat 2 >>> 1).toNat = 2 from by decide,
    List.replicate] at hm'
  exact ⟨ha0, ha8, st', hpr, hrem, hm'⟩

theorem nv_lcnf_nat_to_str_zero :
    Func.wp rtR2bEnv lcnf_nat_to_str_body (nvRtAddr, 1#64, ())
      (nvR2RtBytes.At nvRtAddr)
      (fun (s, _) m' => s ≠ 0#64 ∧ s.toNat % 8 = 0 ∧
        ∃ st', st'.PreservesMeta nvRtSt ∧ st'.rem ≤ nvRtSt.rem ∧
          (rtC0Inv nvRtAddr st' ⋆ lcnfObjMem (mkStrObj s 1#32 2 [48] 1)) m')
      (fun _ _ _ _ => False) := by
  apply lcnf_nat_to_str_sound
  have hm0 : (rtC0Inv nvRtAddr nvRtSt ⋆ lcnfHeap [] ⋆ Std.ExtHashMap.emp)
      (nvR2RtBytes.At nvRtAddr) := by
    simp only [lcnfHeap, Std.ExtHashMap.sep_emp]; exact nvRtMem_inv
  refine ⟨nvRtSt, 0, [], Std.ExtHashMap.emp, by simp [NatInHeap],
    fun _ h => by contradiction, hm0, ?_⟩
  rw [ite_eq_left (by decide), natToDecimalBytes_0]
  refine ⟨Or.inr (by decide), fun s st' m' hs0 hs8 hpr hrem hcan hm' => ?_⟩
  simp only [lcnfHeap, Std.ExtHashMap.sep_emp, List.length_singleton] at hm'
  exact ⟨hs0, hs8, st', hpr, hrem, hm'⟩

theorem nv_lcnf_nat_to_str_boxed :
    Func.wp rtR2bEnv lcnf_nat_to_str_body (nvRtAddr, boxNat 42, ())
      (nvR2RtBytes.At nvRtAddr)
      (fun (s, _) m' => s ≠ 0#64 ∧ s.toNat % 8 = 0 ∧
        ∃ st', st'.PreservesMeta nvRtSt ∧ st'.rem ≤ nvRtSt.rem ∧
          (rtC0Inv nvRtAddr st' ⋆ lcnfObjMem (mkStrObj s 1#32 3 [52, 50] 2)) m')
      (fun _ _ _ _ => False) := by
  apply lcnf_nat_to_str_sound
  have hm0 : (rtC0Inv nvRtAddr nvRtSt ⋆ lcnfHeap [] ⋆ Std.ExtHashMap.emp)
      (nvR2RtBytes.At nvRtAddr) := by
    simp only [lcnfHeap, Std.ExtHashMap.sep_emp]; exact nvRtMem_inv
  refine ⟨nvRtSt, 42, [], Std.ExtHashMap.emp, by simp [NatInHeap]; decide,
    fun _ h => by contradiction, hm0, ?_⟩
  rw [ite_eq_left (by decide), natToDecimalBytes_42]
  refine ⟨Or.inr (by decide), fun s st' m' hs0 hs8 hpr hrem hcan hm' => ?_⟩
  simp only [lcnfHeap, Std.ExtHashMap.sep_emp, List.length_cons, List.length_nil] at hm'
  exact ⟨hs0, hs8, st', hpr, hrem, hm'⟩

theorem nv_lcnf_nat_to_str_mpz :
    Func.wp rtR2bEnv lcnf_nat_to_str_body (nvRtAddr, nvStr1Addr, ())
      nvMpzSlabMem
      (fun (s, _) m' => s ≠ 0#64 ∧ s.toNat % 8 = 0 ∧
        ∃ st' objs', st'.PreservesMeta nvRtSt ∧ st'.rem ≤ nvRtSt.rem ∧
          DecObjRel nvStr1Addr [nvMpz1] objs' ∧
          (rtC0Inv nvRtAddr st' ⋆ lcnfObjMem (mkStrObj s 1#32 2 [55] 1) ⋆
            lcnfHeap objs') m')
      (fun _ _ _ _ => False) := by
  apply lcnf_nat_to_str_sound
  have hwf : nvMpz1.Wf := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, ?_⟩
    simp [nvMpz1, closureTag, arrayTag, sarrayTag, stringTag, mpzTag]
  have hm0 : (rtC0Inv nvRtAddr nvRtSt ⋆ lcnfHeap [nvMpz1] ⋆ Std.ExtHashMap.emp) nvMpzSlabMem := by
    rw [Std.ExtHashMap.sep_emp]; exact nvMpzSlabMem_split
  refine ⟨nvRtSt, 7, [nvMpz1], Std.ExtHashMap.emp,
    by rw [NatInHeap, ite_eq_right (by decide)]
       exact ⟨nvMpz1, by simp, rfl, nvMpz1_canon, by decide⟩,
    fun o ho => by simp at ho; subst ho; exact hwf, hm0, ?_⟩
  rw [ite_eq_right (by decide)]
  refine ⟨nvMpz1, by simp, rfl, nvMpz1_canon,
    fun _ => ⟨by decide,
      fun o ho f hf => by simp at ho; subst ho; simp [LcnfObj.childFields, nvMpz1, mpzTag] at hf,
      ⟨fun p hp hp0 => by simp at hp; subst hp; exact absurd hp0 (by decide),
       fun y hy _ => by
         simp at hy; subst hy
         rw [show nonPersistRefs [nvMpz1] nvMpz1.addr = 0 from by decide]; decide⟩⟩,
    ?_⟩
  rw [ite_eq_right (by decide), ite_eq_right (by decide), natToDecimalBytes_7]
  refine ⟨by decide, fun s st' objs' m' hs0 hs8 hpr hrem hcan hdec hm' => ?_⟩
  rw [Std.ExtHashMap.sep_emp] at hm'
  simp only [List.length_singleton] at hm'
  exact ⟨hs0, hs8, st', objs', hpr, hrem, hdec, hm'⟩

theorem nv_lcnf_clo_under :
    Func.wp rtC0Env lcnf_clo_under.body (nvRtAddr, nvStr1Addr, 1#64, ())
      nvCloSlabMem
      (fun (c, _) m' => c ≠ 0#64 ∧ c.toNat % 8 = 0 ∧
        ∃ st', st'.PreservesMeta nvRtSt ∧ st'.rem ≤ nvRtSt.rem ∧
          (rtC0Inv nvRtAddr st' ⋆
            cell64 c (1#64 ||| BitVec.ofNat 64 40 <<< 32 |||
              BitVec.ofNat 64 closureTag <<< 56) ⋆
            cell64 (c + 8#64) 1024#64 ⋆
            cell64 (c + 16#64) (cloMetaWord 2 2) ⋆
            array64 (c + 24#64) [1#64] ⋆
            region (c + 32#64) 8) m')
      (fun _ _ _ _ => False) := by
  apply rtC0Env_clo_under_wp
  have hwf : nvClo0.Wf := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, by decide, ?_⟩
    simp [nvClo0, closureTag]
  have hm0 : (rtC0Inv nvRtAddr nvRtSt ⋆ lcnfObjMem nvClo0 ⋆ lcnfHeap [] ⋆ Std.ExtHashMap.emp)
      nvCloSlabMem := by
    simp only [lcnfHeap, Std.ExtHashMap.sep_emp]; exact nvCloSlabMem_split
  refine ⟨nvRtSt, nvClo0, [], Std.ExtHashMap.emp, rfl, rfl, hwf,
    fun o ho => by contradiction, fun o ho => by contradiction,
    fun p hp hp0 => by simp [nvClo0] at hp; subst hp; exact absurd hp0 (by decide),
    fun o ho => by contradiction,
    by decide, by decide, by decide, by decide, by decide, Or.inr (by decide), hm0,
    fun c st' objs' m' hc0 hc8 hpr hrem hrel hm' => ?_⟩
  rw [ite_eq_left (by decide)] at hrel
  subst hrel
  simp only [lcnfHeap, Std.ExtHashMap.sep_emp, show nvClo0.rc = 1#32 from rfl, ↓reduceIte,
    Std.ExtHashMap.sep_emp] at hm'
  exact ⟨hc0, hc8, st', hpr, hrem, by simpa [nvClo0, cloMetaWord] using hm'⟩

end LeanQbe.T.LeanLCNF
