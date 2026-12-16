/-
Copyright (c) 2026 LeanQbe contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import LeanQbe.T.FastInterp.ScanKernel

/-!
# Linear Flat-Frame Executor for `ScanKernel` (`LeanQbe.T.FastInterp.ScanKernelLin`)
Zero-COW linear `KernelLinOut` flat-`ByteArray` executors (`execScanKernelHiLin`) and their
equivalence proofs split out of `ScanKernel.lean` to keep both modules well below the 2,500 LOC
hygiene limit.
-/

namespace LeanQbe.T.FastInterp

public section

@[inline] def scanOptSlotOk (s? : @& Option Slot) (sz : Nat) : Bool :=
  match s? with
  | none => true
  | some s => s.toNat * 8 + 7 < sz
private theorem scanOptSlot_some_ok {s : Slot} {sz : Nat}
    (hok : scanOptSlotOk (some s) sz = true) : s.toNat * 8 + 7 < sz :=
  of_decide_eq_true hok
private theorem scanOptSlot_some_bad {s : Slot} {sz : Nat}
    (hbad : scanOptSlotOk (some s) sz = false) : ¬ (s.toNat * 8 + 7 < sz) :=
  of_decide_eq_false hbad
@[inline] def scanFrameSetOptLin (sz : Nat) (hlim : sz < USize.size) (hi : ByteArray)
    (hsz : hi.size = sz) (s? : @& Option Slot) (v : UInt64) (hok : scanOptSlotOk s? sz = true) :
    { out : ByteArray // out.size = sz } :=
  match hs? : s? with
  | none => ⟨hi, hsz⟩
  | some s =>
    frameSetSzHi sz hlim hi hsz s v (scanOptSlot_some_ok (hs? ▸ hok))
private theorem scanFrameSetOptLin_eq {sz : Nat} {hlim : sz < USize.size} {hi : ByteArray}
    {hsz : hi.size = sz} {s? : Option Slot} {v : UInt64}
    (hok : scanOptSlotOk s? sz = true) :
    frameSetOptHi hi s? v (hsz ▸ hlim) = some (scanFrameSetOptLin sz hlim hi hsz s? v hok).1 := by
  cases s? with
  | none => rfl
  | some s =>
    have hs : s.toNat * 8 + 7 < hi.size := hsz.symm ▸ scanOptSlot_some_ok hok
    dsimp only [frameSetOptHi, scanFrameSetOptLin, frameSetSzHi]
    rw [dite_eq_left hs]
private theorem scanU8WsOpt_none_eq {sz : Nat} {hi : ByteArray} {hsz : hi.size = sz}
    {hhi : hi.size < USize.size} {s? : Option Slot} {v : UInt64}
    (hbad : scanOptSlotOk s? sz = false) :
    frameSetOptHi hi s? v hhi = none := by
  cases s? with
  | none => cases hbad
  | some s =>
    have hnb : ¬ (s.toNat * 8 + 7 < hi.size) := hsz.symm ▸ scanOptSlot_some_bad hbad
    dsimp only [frameSetOptHi]; rw [dite_eq_right hnb]
@[always_inline] private def scanReadOptLin (hi : @& ByteArray) (hhi : hi.size < USize.size)
    (s? : @& Option Slot) (hok : scanOptSlotOk s? hi.size = true) : UInt64 :=
  match hs? : s? with
  | none => 0
  | some s => Frame.get hi s (scanOptSlot_some_ok (hs? ▸ hok)) hhi
private theorem scanReadOptHi_eq_of_ok {hi : ByteArray} {hhi : hi.size < USize.size}
    {s? : Option Slot} (hok : scanOptSlotOk s? hi.size = true) :
    scanReadOptHi hi hhi s? = some (scanReadOptLin hi hhi s? hok) := by
  cases s? with
  | none => rfl
  | some s =>
    dsimp only [scanReadOptHi, scanReadOptLin]; rw [dite_eq_left (scanOptSlot_some_ok hok)]
private theorem scanReadOptHi_none_of_bad {hi : ByteArray} {hhi : hi.size < USize.size}
    {s? : Option Slot} (hbad : scanOptSlotOk s? hi.size = false) :
    scanReadOptHi hi hhi s? = none := by
  cases s? with
  | none => cases hbad
  | some s => dsimp only [scanReadOptHi]; rw [dite_eq_right (scanOptSlot_some_bad hbad)]
private theorem scan_u64_add1_toNat {a b : UInt64} (h : a < b) :
    (a + 1).toNat = a.toNat + 1 := by
  rw [UInt64.toNat_add, show (1 : UInt64).toNat = 1 from rfl]
  exact Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt h b.toNat_lt)
private theorem scan_u64_add1_le {a b : UInt64} (h : a < b) : a + 1 ≤ b :=
  UInt64.le_iff_toNat_le.mpr (scan_u64_add1_toNat h ▸ h)
private theorem scan_u64_le_add1 {a b c : UInt64} (hle : a ≤ b) (hlt : b < c) : a ≤ b + 1 :=
  UInt64.le_iff_toNat_le.mpr (scan_u64_add1_toNat hlt ▸ Nat.le_succ_of_le hle)
private theorem scan_u64_add1_ne_le {a b c : UInt64} (hle : a ≤ b) (hlt : b < c)
    (heq : b + 1 = a) : False := by
  have h1 : b.toNat + 1 = a.toNat :=
    (scan_u64_add1_toNat hlt).symm.trans (congrArg UInt64.toNat heq)
  have hleN : a.toNat ≤ b.toNat := hle
  exact Nat.not_lt_of_ge hleN (h1 ▸ Nat.lt_succ_self b.toNat)
private theorem scan_u64_add1_sub1 {a b : UInt64} (h : a < b) : a + 1 - 1 = a := by
  have hadd := scan_u64_add1_toNat h
  have hge1 : (1 : UInt64) ≤ a + 1 :=
    UInt64.le_iff_toNat_le.mpr (hadd ▸ Nat.succ_le_succ (Nat.zero_le a.toNat))
  apply UInt64.toNat.inj
  rw [UInt64.toNat_sub_of_le (a + 1) 1 hge1, hadd]; exact Nat.add_sub_cancel a.toNat 1
private theorem scan_u64_eq_of_le_not_lt {a b : UInt64} (hle : a ≤ b) (hnlt : ¬ a < b) : a = b :=
  UInt64.toNat.inj (Nat.le_antisymm hle (Nat.le_of_not_lt hnlt))
private theorem scan_dec_lt {a b : UInt64} (h : a < b) :
    b.toNat - (a + 1).toNat < b.toNat - a.toNat := by
  rw [scan_u64_add1_toNat h, ← Nat.sub_sub]
  exact Nat.sub_lt (Nat.sub_pos_of_lt h) (Nat.zero_lt_one)
private theorem scan_usize_toUInt64_toNat {sz : Nat} (hsz : sz < USize.size) :
    sz.toUInt64.toNat = sz := by
  rw [Nat.toUInt64, UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le hsz USize.size_le)
private theorem scan_dite_true_elim {P : Prop} [Decidable P] {f : P → Bool}
    (h : (if hp : P then f hp else false) = true) : ∃ hp : P, f hp = true := by
  by_cases hp : P
  · exact ⟨hp, by rwa [dite_eq_left hp] at h⟩
  · rw [dite_eq_right hp] at h; cases h
private theorem scan_u64_bounds_hsz {idx32 : Bool} {i0 lim base : UInt64} {mem : ByteArray}
    (hchk : checkScanU64Bounds idx32 i0 lim base mem = true) : mem.size < USize.size :=
  (scan_dite_true_elim hchk).1
private theorem scan_u64_bounds_parts {idx32 : Bool} {i0 lim base : UInt64} {mem : ByteArray}
    (hchk : checkScanU64Bounds idx32 i0 lim base mem = true) :
    scanIdxNoWrapB idx32 i0 lim = true ∧
    scanAddr8OkU64 mem.size.toUInt64 (scanU64Addr base i0) = true ∧
    scanRange8OkU64 mem.size.toUInt64 (i0 + 1) lim base = true := by
  obtain ⟨h12, h3⟩ := (Bool.and_eq_true _ _).mp (scan_dite_true_elim hchk).2
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h12; exact ⟨h1, h2, h3⟩
private theorem scanRange8OkU64_fit {mem : ByteArray} {i1 lim base : UInt64}
    (hsz : mem.size < USize.size) (hlt : i1 < lim)
    (hok : scanRange8OkU64 mem.size.toUInt64 i1 lim base = true) :
    base.toNat + lim.toNat * 8 ≤ mem.size := by
  unfold scanRange8OkU64 at hok; rw [decide_eq_true hlt, Bool.not_true, Bool.false_or] at hok
  obtain ⟨hb, hl⟩ := (Bool.and_eq_true _ _).mp hok
  have hbL : base ≤ mem.size.toUInt64 := of_decide_eq_true hb
  have hlL : lim ≤ (mem.size.toUInt64 - base) >>> 3 := of_decide_eq_true hl
  have hszNat := scan_usize_toUInt64_toNat hsz
  have hsub : (mem.size.toUInt64 - base).toNat = mem.size - base.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ hbL, hszNat]
  have hshr : ((mem.size.toUInt64 - base) >>> 3).toNat = (mem.size - base.toNat) / 8 := by
    rw [UInt64.toNat_shiftRight, show (3 : UInt64).toNat % 64 = 3 from rfl, hsub,
      Nat.shiftRight_eq_div_pow]
  exact Nat.add_comm _ base.toNat ▸ Nat.add_le_of_le_sub (hszNat ▸ hbL)
    (Nat.le_trans (Nat.mul_le_mul_right 8 (hshr ▸ hlL)) (Nat.div_mul_le_self _ 8))
private theorem scan_u8Ws_bounds_hsz {p0 pEnd : UInt64} {mem : ByteArray}
    (hchk : checkScanU8WsBounds p0 pEnd mem = true) : mem.size < USize.size :=
  (scan_dite_true_elim hchk).1
private theorem scan_u8Ws_bounds_end {p0 pEnd : UInt64} {mem : ByteArray}
    (hchk : checkScanU8WsBounds p0 pEnd mem = true) : pEnd.toNat ≤ mem.size :=
  scan_usize_toUInt64_toNat (scan_dite_true_elim hchk).1 ▸
    of_decide_eq_true ((Bool.and_eq_true _ _).mp (scan_dite_true_elim hchk).2).2
private theorem scan_u8Dec_bounds_hsz {isRot : Bool} {p0 pEnd : UInt64} {mem : ByteArray}
    (hchk : checkScanU8DecBounds isRot p0 pEnd mem = true) : mem.size < USize.size :=
  (scan_dite_true_elim hchk).1
private theorem scan_u8Dec_bounds_end {isRot : Bool} {p0 pEnd : UInt64} {mem : ByteArray}
    (hchk : checkScanU8DecBounds isRot p0 pEnd mem = true) : pEnd.toNat ≤ mem.size :=
  scan_usize_toUInt64_toNat (scan_dite_true_elim hchk).1 ▸
    of_decide_eq_true ((Bool.and_eq_true _ _).mp (scan_dite_true_elim hchk).2).2
private theorem scan_u8WsRot_bounds_hsz {p0 pEnd : UInt64} {mem : ByteArray}
    (hchk : checkScanU8WsRotBounds p0 pEnd mem = true) : mem.size < USize.size :=
  (scan_dite_true_elim hchk).1
private theorem scan_u8WsRot_bounds_end {p0 pEnd : UInt64} {mem : ByteArray}
    (hchk : checkScanU8WsRotBounds p0 pEnd mem = true) : pEnd.toNat ≤ mem.size :=
  scanMemU64Size_toNat (scan_dite_true_elim hchk).1 ▸
    of_decide_eq_true ((Bool.and_eq_true _ _).mp (scan_dite_true_elim hchk).2).2
private theorem scan_u32OrEq_bounds_hsz {idx32 : Bool} {i0 lim base : UInt64} {mem : ByteArray}
    (hchk : checkScanU32OrEqBounds idx32 i0 lim base mem = true) : mem.size < USize.size :=
  (scan_dite_true_elim hchk).1
private theorem scan_u32OrEq_bounds_parts {idx32 : Bool} {i0 lim base : UInt64} {mem : ByteArray}
    (hchk : checkScanU32OrEqBounds idx32 i0 lim base mem = true) :
    scanIdxNoWrapB idx32 i0 lim = true ∧
    scanAddr4OkU64 mem.size.toUInt64 (scanU32Addr base i0) = true ∧
    scanRange4OkU64 mem.size.toUInt64 (i0 + 1) lim base = true := by
  obtain ⟨hsz, hb⟩ := scan_dite_true_elim hchk
  rw [scanMemU64Size_eq_toUInt64 hsz] at hb
  obtain ⟨h12, h3⟩ := (Bool.and_eq_true _ _).mp hb
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h12; exact ⟨h1, h2, h3⟩
private theorem scan_u32AndNz_bounds_hsz {idx32 : Bool} {stride i0 lim base : UInt64}
    {mem : ByteArray} (hchk : checkScanU32AndNzBounds idx32 stride i0 lim base mem = true) :
    mem.size < USize.size := (scan_dite_true_elim hchk).1
private theorem scan_u32AndNz_bounds_parts {idx32 : Bool} {stride i0 lim base : UInt64}
    {mem : ByteArray} (hchk : checkScanU32AndNzBounds idx32 stride i0 lim base mem = true) :
    scanStrideNoWrapB idx32 stride i0 lim = true ∧
    scanAddr4OkU64 mem.size.toUInt64 (scanU32Addr base i0) = true ∧
    scanRange4OkU64 mem.size.toUInt64 (i0 + stride) lim base = true := by
  obtain ⟨hsz, hb⟩ := scan_dite_true_elim hchk
  rw [scanMemU64Size_eq_toUInt64 hsz] at hb
  obtain ⟨h12, h3⟩ := (Bool.and_eq_true _ _).mp hb
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h12; exact ⟨h1, h2, h3⟩
private theorem scan_u32ShlEq_bounds_hsz {idx32 isRot : Bool} {i0 lim base : UInt64}
    {mem : ByteArray} (hchk : checkScanU32ShlEqBounds idx32 isRot i0 lim base mem = true) :
    mem.size < USize.size := (scan_dite_true_elim hchk).1
private theorem scan_u32ShlEq_rot_parts {idx32 : Bool} {i0 lim base : UInt64} {mem : ByteArray}
    (hchk : checkScanU32ShlEqBounds idx32 true i0 lim base mem = true) :
    scanIdxNoWrapB idx32 i0 lim = true ∧
    scanAddr4OkU64 mem.size.toUInt64 (scanU32Addr base i0) = true ∧
    scanRange4OkU64 mem.size.toUInt64 (i0 + 1) lim base = true := by
  obtain ⟨hsz, hb⟩ := scan_dite_true_elim hchk
  rw [ite_eq_left rfl, scanMemU64Size_eq_toUInt64 hsz] at hb
  obtain ⟨h12, h3⟩ := (Bool.and_eq_true _ _).mp hb
  obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h12; exact ⟨h1, h2, h3⟩
private theorem scan_u32ShlEq_nonrot_ok {idx32 : Bool} {i0 lim base : UInt64} {mem : ByteArray}
    (hchk : checkScanU32ShlEqBounds idx32 false i0 lim base mem = true) (hlt : i0 < lim) :
    scanRange4OkU64 mem.size.toUInt64 i0 lim base = true := by
  obtain ⟨hsz, hb⟩ := scan_dite_true_elim hchk
  rw [ite_eq_right Bool.false_ne_true, decide_eq_true hlt, Bool.not_true, Bool.false_or,
    scanMemU64Size_eq_toUInt64 hsz] at hb
  exact ((Bool.and_eq_true _ _).mp hb).2

/-- Linear tail-recursive `scanU64AndNz` executor writing `hi` cleanly with 0 tuple allocs. -/
def scanU64AndNzCoreLin (desc : @& ScanU64AndNzDesc) (base mask lim : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfit : base.toNat + lim.toNat * 8 ≤ mem.size)
    (sz : Nat) (hlim : sz < USize.size) (hsIdx : desc.sIdx.toNat * 8 + 7 < sz)
    (hsVal : desc.sVal.toNat * 8 + 7 < sz) (hi : ByteArray) (hhiSz : hi.size = sz)
    (i : UInt64) : KernelLinOut Nat :=
  if hlt : i < lim then
    let addr := scanU64Addr base i
    let w := ld8 mem addr.toUSize (scanRange8_addr_ok hfit hsz hlt) hsz
    let v := w &&& mask
    if v != 0 then
      let r1 := frameSetSzHi sz hlim hi hhiSz desc.sIdx i hsIdx
      let r2 := frameSetSzHi sz hlim r1.1 r1.2 desc.sVal v hsVal
      .ok desc.foundOff r2.1 mem
    else
      scanU64AndNzCoreLin desc base mask lim mem hsz hfit sz hlim hsIdx hsVal hi hhiSz
        (i + 1)
  else
    let r1 := frameSetSzHi sz hlim hi hhiSz desc.sIdx i hsIdx
    let r2 := frameSetSzHi sz hlim r1.1 r1.2 desc.sVal 0 hsVal
    .ok desc.exitOff r2.1 mem
termination_by lim.toNat - i.toNat
decreasing_by exact scan_dec_lt hlt
private theorem scanU64AndNzCoreLin_eq (desc : ScanU64AndNzDesc) (base mask lim : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfit : base.toNat + lim.toNat * 8 ≤ mem.size)
    (sz : Nat) (hlim : sz < USize.size) (hsIdx : desc.sIdx.toNat * 8 + 7 < sz)
    (hsVal : desc.sVal.toNat * 8 + 7 < sz) (hi : ByteArray) (hhiSz : hi.size = sz)
    (i : UInt64) :
    scanU64AndNzCoreLin desc base mask lim mem hsz hfit sz hlim hsIdx hsVal hi hhiSz i =
      let (found, iF, vF) := scanU64AndNzCore base mask lim mem hsz hfit i
      let r1 := frameSetSzHi sz hlim hi hhiSz desc.sIdx iF hsIdx
      let r2 := frameSetSzHi sz hlim r1.1 r1.2 desc.sVal vF hsVal
      .ok (if found then desc.foundOff else desc.exitOff) r2.1 mem := by
  unfold scanU64AndNzCoreLin; rw [scanU64AndNzCore_eq_unfold]
  by_cases hlt : i < lim
  · rw [dite_eq_left hlt, dite_eq_left hlt]
    by_cases hv : ((ld8 mem (scanU64Addr base i).toUSize
        (scanRange8_addr_ok hfit hsz hlt) hsz &&& mask) != 0) = true
    · rw [ite_eq_left hv, ite_eq_left hv]; rfl
    · rw [ite_eq_right hv, ite_eq_right hv]
      exact scanU64AndNzCoreLin_eq desc base mask lim mem hsz hfit sz hlim hsIdx hsVal hi hhiSz
        (i + 1)
  · rw [dite_eq_right hlt, dite_eq_right hlt]; rfl
termination_by lim.toNat - i.toNat
decreasing_by exact scan_dec_lt hlt
@[inline] def execScanU64HiLin (desc : @& ScanU64AndNzDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  let sz := hi.size
  if hsIdx : desc.sIdx.toNat * 8 + 7 < sz then
    if hsLim : desc.sLim.toNat * 8 + 7 < sz then
      if hsBase : desc.sBase.toNat * 8 + 7 < sz then
        if hsMask : desc.sMask.toNat * 8 + 7 < sz then
          if hsVal : desc.sVal.toNat * 8 + 7 < sz then
            let i0 := Frame.get hi desc.sIdx hsIdx hhi
            let lim := Frame.get hi desc.sLim hsLim hhi
            let base := Frame.get hi desc.sBase hsBase hhi
            let mask := Frame.get hi desc.sMask hsMask hhi
            if hchk : checkScanU64Bounds desc.idx32 i0 lim base mem then
              let hsz := scan_u64_bounds_hsz hchk
              let hparts := scan_u64_bounds_parts hchk
              let w0 := ld8 mem (scanU64Addr base i0).toUSize (scanAddr8OkU64_lt hsz hparts.2.1) hsz
              let v0 := w0 &&& mask
              if v0 != 0 then
                let r1 := frameSetSzHi sz hhi hi rfl desc.sIdx i0 hsIdx
                let r2 := frameSetSzHi sz hhi r1.1 r1.2 desc.sVal v0 hsVal
                .ok desc.foundOff r2.1 mem
              else
                let i1 := i0 + 1
                if hlt : i1 < lim then
                  let hfit := scanRange8OkU64_fit hsz hlt hparts.2.2
                  scanU64AndNzCoreLin desc base mask lim mem hsz hfit sz hhi hsIdx hsVal hi rfl i1
                else
                  let r1 := frameSetSzHi sz hhi hi rfl desc.sIdx i1 hsIdx
                  let r2 := frameSetSzHi sz hhi r1.1 r1.2 desc.sVal 0 hsVal
                  .ok desc.exitOff r2.1 mem
            else .fallback hi mem
          else .fallback hi mem
        else .fallback hi mem
      else .fallback hi mem
    else .fallback hi mem
  else .fallback hi mem
private theorem execScanU64HiLin_enter {desc : ScanU64AndNzDesc} {hi mem : ByteArray}
    {hhi : hi.size < USize.size} {i0 lim base mask : UInt64}
    (hsIdx : desc.sIdx.toNat * 8 + 7 < hi.size) (hsLim : desc.sLim.toNat * 8 + 7 < hi.size)
    (hsBase : desc.sBase.toNat * 8 + 7 < hi.size) (hsMask : desc.sMask.toNat * 8 + 7 < hi.size)
    (hsVal : desc.sVal.toNat * 8 + 7 < hi.size)
    (hi0 : i0 = Frame.get hi desc.sIdx hsIdx hhi) (hlim : lim = Frame.get hi desc.sLim hsLim hhi)
    (hbase : base = Frame.get hi desc.sBase hsBase hhi)
    (hmask : mask = Frame.get hi desc.sMask hsMask hhi) :
    execScanU64HiLin desc hi mem hhi =
      if hchk : checkScanU64Bounds desc.idx32 i0 lim base mem then
        let hsz := scan_u64_bounds_hsz hchk
        let hparts := scan_u64_bounds_parts hchk
        let w0 := ld8 mem (scanU64Addr base i0).toUSize (scanAddr8OkU64_lt hsz hparts.2.1) hsz
        let v0 := w0 &&& mask
        if v0 != 0 then
          let r1 := frameSetSzHi hi.size hhi hi rfl desc.sIdx i0 hsIdx
          let r2 := frameSetSzHi hi.size hhi r1.1 r1.2 desc.sVal v0 hsVal
          .ok desc.foundOff r2.1 mem
        else
          let i1 := i0 + 1
          if hlt : i1 < lim then
            let hfit := scanRange8OkU64_fit hsz hlt hparts.2.2
            scanU64AndNzCoreLin desc base mask lim mem hsz hfit hi.size hhi hsIdx hsVal hi rfl i1
          else
            let r1 := frameSetSzHi hi.size hhi hi rfl desc.sIdx i1 hsIdx
            let r2 := frameSetSzHi hi.size hhi r1.1 r1.2 desc.sVal 0 hsVal
            .ok desc.exitOff r2.1 mem
      else .fallback hi mem := by
  subst hi0; subst hlim; subst hbase; subst hmask
  unfold execScanU64HiLin
  rw [dite_eq_left hsIdx, dite_eq_left hsLim, dite_eq_left hsBase, dite_eq_left hsMask,
    dite_eq_left hsVal]
private theorem execScanU64HiLin_match (desc : ScanU64AndNzDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) :
    execScanU64HiLin desc hi mem hhi =
      match execScanU64Hi desc hi mem hhi with
      | none => .fallback hi mem
      | some (off, hi') => .ok off hi' mem := by
  unfold execScanU64HiLin execScanU64Hi scanU64AndNz
  by_cases hsIdx : desc.sIdx.toNat * 8 + 7 < hi.size <;> simp only [hsIdx, ↓reduceDIte]
  by_cases hsLim : desc.sLim.toNat * 8 + 7 < hi.size <;> simp only [hsLim, ↓reduceDIte]
  by_cases hsBase : desc.sBase.toNat * 8 + 7 < hi.size <;> simp only [hsBase, ↓reduceDIte]
  by_cases hsMask : desc.sMask.toNat * 8 + 7 < hi.size <;> simp only [hsMask, ↓reduceDIte]
  by_cases hsVal : desc.sVal.toNat * 8 + 7 < hi.size <;> simp only [hsVal, ↓reduceDIte]
  by_cases hchk : checkScanU64Bounds desc.idx32 (Frame.get hi desc.sIdx hsIdx hhi)
      (Frame.get hi desc.sLim hsLim hhi) (Frame.get hi desc.sBase hsBase hhi) mem = true <;>
    simp only [hchk, Bool.false_eq_true, ↓reduceDIte, frameSetSzHi]
  let hsz := scan_u64_bounds_hsz hchk
  let hparts := scan_u64_bounds_parts hchk
  by_cases hv0 : ((ld8 mem (scanU64Addr (Frame.get hi desc.sBase hsBase hhi)
      (Frame.get hi desc.sIdx hsIdx hhi)).toUSize (scanAddr8OkU64_lt hsz hparts.2.1)
      hsz &&& Frame.get hi desc.sMask hsMask hhi) != 0) = true <;>
    simp only [hv0, Bool.false_eq_true, ↓reduceIte]
  by_cases hlt : Frame.get hi desc.sIdx hsIdx hhi + 1 < Frame.get hi desc.sLim hsLim hhi
  · simp only [dite_eq_left hlt]; rw [scanU64AndNzCoreLin_eq]; rfl
  · simp only [dite_eq_right hlt, ↓reduceIte, Bool.false_eq_true]

/-- Linear tail-recursive `scanU8SkipWs` writing `hi` cleanly without tuple/Option boxes. -/
def scanU8SkipWsCoreLin (desc : @& ScanU8WsDesc) (pEnd : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size)
    (sz : Nat) (hlim : sz < USize.size) (hsP : desc.sP.toNat * 8 + 7 < sz)
    (hOkC : scanOptSlotOk desc.sC? sz = true) (hOkP1 : scanOptSlotOk desc.sP1? sz = true)
    (hi : ByteArray) (hhiSz : hi.size = sz) (p lastC lastP1 : UInt64) : KernelLinOut Nat :=
  if hlt : p < pEnd then
    let c := ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend)
    let p1 := p + 1
    if isAsciiWs c then
      scanU8SkipWsCoreLin desc pEnd mem hsz hend sz hlim hsP hOkC hOkP1 hi hhiSz p1 c p1
    else
      let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP p hsP
      let r2 := scanFrameSetOptLin sz hlim r1.1 r1.2 desc.sC? c hOkC
      let r3 := scanFrameSetOptLin sz hlim r2.1 r2.2 desc.sP1? p1 hOkP1
      .ok desc.nonWsOff r3.1 mem
  else
    let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP p hsP
    let r2 := scanFrameSetOptLin sz hlim r1.1 r1.2 desc.sC? lastC hOkC
    let r3 := scanFrameSetOptLin sz hlim r2.1 r2.2 desc.sP1? lastP1 hOkP1
    .ok desc.eofOff r3.1 mem
termination_by pEnd.toNat - p.toNat
decreasing_by exact scan_dec_lt hlt
private theorem scanU8SkipWsCoreLin_eq (desc : ScanU8WsDesc) (pEnd : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size)
    (sz : Nat) (hlim : sz < USize.size) (hsP : desc.sP.toNat * 8 + 7 < sz)
    (hOkC : scanOptSlotOk desc.sC? sz = true) (hOkP1 : scanOptSlotOk desc.sP1? sz = true)
    (hi : ByteArray) (hhiSz : hi.size = sz) (p lastC lastP1 : UInt64) :
    scanU8SkipWsCoreLin desc pEnd mem hsz hend sz hlim hsP hOkC hOkP1 hi hhiSz
        p lastC lastP1 =
      let (isEof, pF, cF, p1F) := scanU8SkipWsCore pEnd mem hsz hend p lastC lastP1
      let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP pF hsP
      let r2 := scanFrameSetOptLin sz hlim r1.1 r1.2 desc.sC? cF hOkC
      let r3 := scanFrameSetOptLin sz hlim r2.1 r2.2 desc.sP1? p1F hOkP1
      .ok (if isEof then desc.eofOff else desc.nonWsOff) r3.1 mem := by
  unfold scanU8SkipWsCoreLin; rw [scanU8SkipWsCore_eq_unfold]
  by_cases hlt : p < pEnd
  · rw [dite_eq_left hlt, dite_eq_left hlt]
    by_cases hws : isAsciiWs (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend)) = true
    · rw [ite_eq_left hws, ite_eq_left hws]
      exact scanU8SkipWsCoreLin_eq desc pEnd mem hsz hend sz hlim hsP hOkC hOkP1 hi hhiSz
        (p + 1) (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend)) (p + 1)
    · rw [ite_eq_right hws, ite_eq_right hws]; rfl
  · rw [dite_eq_right hlt, dite_eq_right hlt]; rfl
termination_by pEnd.toNat - p.toNat
decreasing_by exact scan_dec_lt hlt
@[inline] def execScanU8WsHiLin (desc : @& ScanU8WsDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  let sz := hi.size
  if hsP : desc.sP.toNat * 8 + 7 < sz then
    if hsEnd : desc.sEnd.toNat * 8 + 7 < sz then
      if hOkC : scanOptSlotOk desc.sC? sz then
        if hOkP1 : scanOptSlotOk desc.sP1? sz then
          let c0 := scanReadOptLin hi hhi desc.sC? hOkC
          let p10 := scanReadOptLin hi hhi desc.sP1? hOkP1
          let p0 := Frame.get hi desc.sP hsP hhi
          let pEnd := Frame.get hi desc.sEnd hsEnd hhi
          if hchk : checkScanU8WsBounds p0 pEnd mem then
            scanU8SkipWsCoreLin desc pEnd mem (scan_u8Ws_bounds_hsz hchk)
              (scan_u8Ws_bounds_end hchk) sz hhi hsP hOkC hOkP1 hi rfl p0 c0 p10
          else .fallback hi mem
        else .fallback hi mem
      else .fallback hi mem
    else .fallback hi mem
  else .fallback hi mem
private theorem execScanU8WsHiLin_match (desc : ScanU8WsDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) :
    execScanU8WsHiLin desc hi mem hhi =
      match execScanU8WsHi desc hi mem hhi with
      | none => .fallback hi mem
      | some (off, hi') => .ok off hi' mem := by
  unfold execScanU8WsHiLin execScanU8WsHi
  by_cases hsP : desc.sP.toNat * 8 + 7 < hi.size
  · simp only [dite_eq_left hsP]
    by_cases hsEnd : desc.sEnd.toNat * 8 + 7 < hi.size
    · simp only [dite_eq_left hsEnd]
      by_cases hOkC : scanOptSlotOk desc.sC? hi.size = true
      · simp only [dite_eq_left hOkC, scanReadOptHi_eq_of_ok hOkC]
        by_cases hOkP1 : scanOptSlotOk desc.sP1? hi.size = true
        · simp only [dite_eq_left hOkP1, scanReadOptHi_eq_of_ok hOkP1]
          unfold scanU8SkipWs
          by_cases hchk : checkScanU8WsBounds (Frame.get hi desc.sP hsP hhi)
              (Frame.get hi desc.sEnd hsEnd hhi) mem = true
          · simp only [dite_eq_left hchk]
            rw [scanU8SkipWsCoreLin_eq]
            rcases scanU8SkipWsCore .. with ⟨isEof, pF, cF, p1F⟩
            dsimp only
            let r1 := frameSetSzHi hi.size hhi hi rfl desc.sP pF hsP
            let r2 := scanFrameSetOptLin hi.size hhi r1.1 r1.2 desc.sC? cF hOkC
            have h2 := scanFrameSetOptLin_eq (sz := hi.size) (hlim := hhi) (hi := r1.1)
              (hsz := r1.2) (s? := desc.sC?) (v := cF) hOkC
            have h3 := scanFrameSetOptLin_eq (sz := hi.size) (hlim := hhi) (hi := r2.1)
              (hsz := r2.2) (s? := desc.sP1?) (v := p1F) hOkP1
            change KernelLinOut.ok (if isEof = true then desc.eofOff else desc.nonWsOff)
              (scanFrameSetOptLin hi.size hhi r2.1 r2.2 desc.sP1? p1F hOkP1).1 mem = _
            have hhi1 : r1.1.size < USize.size := r1.2.symm ▸ hhi
            have hhi2 : r2.1.size < USize.size := r2.2.symm ▸ hhi
            change _ = match (match frameSetOptHi r1.1 desc.sC? cF hhi1 with
              | none => none
              | some hi2 =>
                if hhi2' : hi2.size < USize.size then
                  match frameSetOptHi hi2 desc.sP1? p1F hhi2' with
                  | none => none
                  | some hi3 => some (if isEof = true then desc.eofOff else desc.nonWsOff, hi3)
                else none) with
              | none => KernelLinOut.fallback hi mem
              | some (off, hi') => KernelLinOut.ok off hi' mem
            rw [h2]; dsimp only; rw [dite_eq_left hhi2, h3]
          · simp only [dite_eq_right hchk]
        · simp only [dite_eq_right hOkP1, scanReadOptHi_none_of_bad (Bool.eq_false_iff.mpr hOkP1)]
      · simp only [dite_eq_right hOkC, scanReadOptHi_none_of_bad (Bool.eq_false_iff.mpr hOkC)]
    · simp only [dite_eq_right hsEnd]
  · simp only [dite_eq_right hsP]

/-- Linear tail-recursive `scanU8ParseDec` writing `hi` cleanly with 0 tuple/Option allocs. -/
def scanU8ParseDecCoreLin (desc : @& ScanU8DecDesc) (pEnd lim : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size)
    (sz : Nat) (hlim : sz < USize.size)
    (hsP : desc.sP.toNat * 8 + 7 < sz) (hsVal : desc.sVal.toNat * 8 + 7 < sz)
    (hsC : desc.sC.toNat * 8 + 7 < sz) (hsD : desc.sD.toNat * 8 + 7 < sz)
    (hi : ByteArray) (hhiSz : hi.size = sz) (p val lastC lastD : UInt64) :
    KernelLinOut Nat :=
  if hlt : p < pEnd then
    let c := ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend)
    let d := c - 48
    if d < 10 then
      let val' := val * 10 + d
      if val' < lim then
        scanU8ParseDecCoreLin desc pEnd lim mem hsz hend sz hlim hsP hsVal hsC hsD
          hi hhiSz (p + 1) val' c d
      else
        let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP p hsP
        let r2 := frameSetSzHi sz hlim r1.1 r1.2 desc.sVal val' hsVal
        let r3 := frameSetSzHi sz hlim r2.1 r2.2 desc.sC c hsC
        let r4 := frameSetSzHi sz hlim r3.1 r3.2 desc.sD d hsD
        .ok desc.ovfOff r4.1 mem
    else
      let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP p hsP
      let r2 := frameSetSzHi sz hlim r1.1 r1.2 desc.sVal val hsVal
      let r3 := frameSetSzHi sz hlim r2.1 r2.2 desc.sC c hsC
      let r4 := frameSetSzHi sz hlim r3.1 r3.2 desc.sD d hsD
      .ok desc.nonDigOff r4.1 mem
  else
    let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP p hsP
    let r2 := frameSetSzHi sz hlim r1.1 r1.2 desc.sVal val hsVal
    let r3 := frameSetSzHi sz hlim r2.1 r2.2 desc.sC lastC hsC
    let r4 := frameSetSzHi sz hlim r3.1 r3.2 desc.sD lastD hsD
    .ok desc.eofOff r4.1 mem
termination_by pEnd.toNat - p.toNat
decreasing_by exact scan_dec_lt hlt
private theorem scanU8ParseDecCoreLin_eq (desc : ScanU8DecDesc) (pEnd lim : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size)
    (sz : Nat) (hlim : sz < USize.size)
    (hsP : desc.sP.toNat * 8 + 7 < sz) (hsVal : desc.sVal.toNat * 8 + 7 < sz)
    (hsC : desc.sC.toNat * 8 + 7 < sz) (hsD : desc.sD.toNat * 8 + 7 < sz)
    (hi : ByteArray) (hhiSz : hi.size = sz) (p val lastC lastD : UInt64) :
    scanU8ParseDecCoreLin desc pEnd lim mem hsz hend sz hlim hsP hsVal hsC hsD
        hi hhiSz p val lastC lastD =
      let (ex, pF, valF, cF, dF) := scanU8ParseDecCore pEnd lim mem hsz hend p val lastC lastD
      let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP pF hsP
      let r2 := frameSetSzHi sz hlim r1.1 r1.2 desc.sVal valF hsVal
      let r3 := frameSetSzHi sz hlim r2.1 r2.2 desc.sC cF hsC
      let r4 := frameSetSzHi sz hlim r3.1 r3.2 desc.sD dF hsD
      let nextOff := match ex with
        | .nonDig => desc.nonDigOff
        | .ovf => desc.ovfOff
        | .eof => desc.eofOff
      .ok nextOff r4.1 mem := by
  unfold scanU8ParseDecCoreLin; rw [scanU8ParseDecCore_eq_unfold]
  by_cases hlt : p < pEnd
  · rw [dite_eq_left hlt, dite_eq_left hlt]
    by_cases hdig : (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend) - 48) < 10
    · rw [ite_eq_left hdig, ite_eq_left hdig]
      by_cases hval : val * 10 + (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend) - 48) < lim
      · rw [ite_eq_left hval, ite_eq_left hval]
        exact scanU8ParseDecCoreLin_eq desc pEnd lim mem hsz hend sz hlim hsP hsVal hsC hsD
          hi hhiSz (p + 1) _ _ _
      · rw [ite_eq_right hval, ite_eq_right hval]
    · rw [ite_eq_right hdig, ite_eq_right hdig]
  · rw [dite_eq_right hlt, dite_eq_right hlt]
termination_by pEnd.toNat - p.toNat
decreasing_by exact scan_dec_lt hlt
@[inline] def execScanU8DecHiLin (desc : @& ScanU8DecDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  let sz := hi.size
  if hsP : desc.sP.toNat * 8 + 7 < sz then
    if hsEnd : desc.sEnd.toNat * 8 + 7 < sz then
      if hsVal : desc.sVal.toNat * 8 + 7 < sz then
        if hsC : desc.sC.toNat * 8 + 7 < sz then
          if hsD : desc.sD.toNat * 8 + 7 < sz then
            let p0 := Frame.get hi desc.sP hsP hhi
            let pEnd := Frame.get hi desc.sEnd hsEnd hhi
            let val0 := Frame.get hi desc.sVal hsVal hhi
            let c0 := Frame.get hi desc.sC hsC hhi
            let d0 := Frame.get hi desc.sD hsD hhi
            if hchk : checkScanU8DecBounds desc.isRotated p0 pEnd mem then
              scanU8ParseDecCoreLin desc pEnd desc.lim mem (scan_u8Dec_bounds_hsz hchk)
                (scan_u8Dec_bounds_end hchk) sz hhi hsP hsVal hsC hsD hi rfl p0 val0 c0 d0
            else .fallback hi mem
          else .fallback hi mem
        else .fallback hi mem
      else .fallback hi mem
    else .fallback hi mem
  else .fallback hi mem
private theorem execScanU8DecHiLin_match (desc : ScanU8DecDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) :
    execScanU8DecHiLin desc hi mem hhi =
      match execScanU8DecHi desc hi mem hhi with
      | none => .fallback hi mem
      | some (off, hi') => .ok off hi' mem := by
  unfold execScanU8DecHiLin execScanU8DecHi scanU8ParseDec
  by_cases hsP : desc.sP.toNat * 8 + 7 < hi.size <;> simp only [hsP, ↓reduceDIte]
  by_cases hsEnd : desc.sEnd.toNat * 8 + 7 < hi.size <;> simp only [hsEnd, ↓reduceDIte]
  by_cases hsVal : desc.sVal.toNat * 8 + 7 < hi.size <;> simp only [hsVal, ↓reduceDIte]
  by_cases hsC : desc.sC.toNat * 8 + 7 < hi.size <;> simp only [hsC, ↓reduceDIte]
  by_cases hsD : desc.sD.toNat * 8 + 7 < hi.size <;> simp only [hsD, ↓reduceDIte]
  by_cases hchk : checkScanU8DecBounds desc.isRotated (Frame.get hi desc.sP hsP hhi)
      (Frame.get hi desc.sEnd hsEnd hhi) mem = true <;>
    simp only [hchk, Bool.false_eq_true, ↓reduceDIte]
  rw [scanU8ParseDecCoreLin_eq]; rfl

/-- Linear tail-recursive rotated `scanU8SkipWsRot` executor writing `hi` cleanly. -/
def scanU8SkipWsRotCoreLin (desc : @& ScanU8WsDesc) (pEnd : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size)
    (sz : Nat) (hlim : sz < USize.size) (hsP : desc.sP.toNat * 8 + 7 < sz)
    (hOkC : scanOptSlotOk desc.sC? sz = true)
    (hi : ByteArray) (hhiSz : hi.size = sz) (p lastC : UInt64) : KernelLinOut Nat :=
  if hlt : p < pEnd then
    let c := ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend)
    let p1 := p + 1
    if isAsciiWs c then
      scanU8SkipWsRotCoreLin desc pEnd mem hsz hend sz hlim hsP hOkC hi hhiSz p1 c
    else
      let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP p hsP
      let r2 := scanFrameSetOptLin sz hlim r1.1 r1.2 desc.sC? c hOkC
      .ok desc.nonWsOff r2.1 mem
  else
    let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP p hsP
    let r2 := scanFrameSetOptLin sz hlim r1.1 r1.2 desc.sC? lastC hOkC
    .ok desc.eofOff r2.1 mem
termination_by pEnd.toNat - p.toNat
decreasing_by exact scan_dec_lt hlt
private theorem scanU8SkipWsRotCoreLin_eq (desc : ScanU8WsDesc) (pEnd : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size)
    (sz : Nat) (hlim : sz < USize.size) (hsP : desc.sP.toNat * 8 + 7 < sz)
    (hOkC : scanOptSlotOk desc.sC? sz = true)
    (hi : ByteArray) (hhiSz : hi.size = sz) (p lastC lastP1 : UInt64) :
    scanU8SkipWsRotCoreLin desc pEnd mem hsz hend sz hlim hsP hOkC hi hhiSz p lastC =
      let (isEof, pF, cF, _) := scanU8SkipWsCore pEnd mem hsz hend p lastC lastP1
      let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP pF hsP
      let r2 := scanFrameSetOptLin sz hlim r1.1 r1.2 desc.sC? cF hOkC
      .ok (if isEof then desc.eofOff else desc.nonWsOff) r2.1 mem := by
  unfold scanU8SkipWsRotCoreLin; rw [scanU8SkipWsCore_eq_unfold]
  by_cases hlt : p < pEnd
  · rw [dite_eq_left hlt, dite_eq_left hlt]
    by_cases hws : isAsciiWs (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend)) = true
    · rw [ite_eq_left hws, ite_eq_left hws]
      exact scanU8SkipWsRotCoreLin_eq desc pEnd mem hsz hend sz hlim hsP hOkC hi hhiSz
        (p + 1) (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend)) (p + 1)
    · rw [ite_eq_right hws, ite_eq_right hws]; rfl
  · rw [dite_eq_right hlt, dite_eq_right hlt]; rfl
termination_by pEnd.toNat - p.toNat
decreasing_by exact scan_dec_lt hlt
@[inline] def execScanU8WsRotHiLin (desc : @& ScanU8WsDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  let sz := hi.size
  if hsP : desc.sP.toNat * 8 + 7 < sz then
    if hsEnd : desc.sEnd.toNat * 8 + 7 < sz then
      if hOkC : scanOptSlotOk desc.sC? sz then
        let p0 := Frame.get hi desc.sP hsP hhi
        let pEnd := Frame.get hi desc.sEnd hsEnd hhi
        if hchk : checkScanU8WsRotBounds p0 pEnd mem then
          scanU8SkipWsRotCoreLin desc pEnd mem (scan_u8WsRot_bounds_hsz hchk)
            (scan_u8WsRot_bounds_end hchk) sz hhi hsP hOkC hi rfl p0 0
        else .fallback hi mem
      else .fallback hi mem
    else .fallback hi mem
  else .fallback hi mem
private theorem execScanU8WsRotHiLin_match (desc : ScanU8WsDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) :
    execScanU8WsRotHiLin desc hi mem hhi =
      match execScanU8WsRotHi desc hi mem hhi with
      | none => .fallback hi mem
      | some (off, hi') => .ok off hi' mem := by
  unfold execScanU8WsRotHiLin execScanU8WsRotHi
  by_cases hsP : desc.sP.toNat * 8 + 7 < hi.size
  · simp only [dite_eq_left hsP]
    by_cases hsEnd : desc.sEnd.toNat * 8 + 7 < hi.size
    · simp only [dite_eq_left hsEnd]
      by_cases hOkC : scanOptSlotOk desc.sC? hi.size = true
      · simp only [dite_eq_left hOkC]; unfold scanU8SkipWsRot
        by_cases hchk : checkScanU8WsRotBounds (Frame.get hi desc.sP hsP hhi)
            (Frame.get hi desc.sEnd hsEnd hhi) mem = true
        · simp only [dite_eq_left hchk]
          rw [scanU8SkipWsRotCoreLin_eq (lastP1 := 0)]
          rcases scanU8SkipWsCore .. with ⟨isEof, pF, cF, _⟩
          dsimp only
          let r1 := frameSetSzHi hi.size hhi hi rfl desc.sP pF hsP
          have h2 := scanFrameSetOptLin_eq (sz := hi.size) (hlim := hhi) (hi := r1.1)
            (hsz := r1.2) (s? := desc.sC?) (v := cF) hOkC
          have hhi1 : r1.1.size < USize.size := r1.2.symm ▸ hhi
          change KernelLinOut.ok (if isEof = true then desc.eofOff else desc.nonWsOff)
            (scanFrameSetOptLin hi.size hhi r1.1 r1.2 desc.sC? cF hOkC).1 mem =
            match (match frameSetOptHi r1.1 desc.sC? cF hhi1 with
              | none => none
              | some hi2 => some (if isEof = true then desc.eofOff else desc.nonWsOff, hi2)) with
            | none => .fallback hi mem | some (off, hi') => .ok off hi' mem
          rw [h2]
        · simp only [dite_eq_right hchk]
      · simp only [dite_eq_right hOkC]
        cases scanU8SkipWsRot .. with
        | none => rfl
        | some res =>
          dsimp only
          rw [scanU8WsOpt_none_eq (hsz := Frame.set_size hi desc.sP res.2.1 hsP hhi)
            (Bool.eq_false_iff.mpr hOkC)]
    · simp only [dite_eq_right hsEnd]
  · simp only [dite_eq_right hsP]
@[inline] def execScanU32OrEqHiLin (desc : @& ScanU32OrEqDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  let sz := hi.size
  if hsIdx : desc.sIdx.toNat * 8 + 7 < sz then
    if hsLim : desc.sLim.toNat * 8 + 7 < sz then
      if hsBase : desc.sBase.toNat * 8 + 7 < sz then
        if hsTgt : desc.sTarget.toNat * 8 + 7 < sz then
          if hsAcc : desc.sAcc.toNat * 8 + 7 < sz then
            let i0 := Frame.get hi desc.sIdx hsIdx hhi
            let lim := Frame.get hi desc.sLim hsLim hhi
            let base := Frame.get hi desc.sBase hsBase hhi
            let target := Frame.get hi desc.sTarget hsTgt hhi
            let acc0 := Frame.get hi desc.sAcc hsAcc hhi
            match scanU32OrEq desc.idx32 i0 lim base target acc0 mem with
            | none => .fallback hi mem
            | some (iFinal, accFinal) =>
              let r1 := frameSetSzHi sz hhi hi rfl desc.sIdx iFinal hsIdx
              let r2 := frameSetSzHi sz hhi r1.1 r1.2 desc.sAcc accFinal hsAcc
              .ok desc.exitOff r2.1 mem
          else .fallback hi mem
        else .fallback hi mem
      else .fallback hi mem
    else .fallback hi mem
  else .fallback hi mem
private theorem execScanU32OrEqHiLin_match (desc : ScanU32OrEqDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) :
    execScanU32OrEqHiLin desc hi mem hhi =
      match execScanU32OrEqHi desc hi mem hhi with
      | none => .fallback hi mem
      | some (off, hi') => .ok off hi' mem := by
  rw [execScanU32OrEqHi_eq_scan]; unfold execScanU32OrEqHiLin; simp only [frameSetSzHi]
  by_cases hsIdx : desc.sIdx.toNat * 8 + 7 < hi.size <;> simp only [hsIdx, ↓reduceDIte]
  by_cases hsLim : desc.sLim.toNat * 8 + 7 < hi.size <;> simp only [hsLim, ↓reduceDIte]
  by_cases hsBase : desc.sBase.toNat * 8 + 7 < hi.size <;> simp only [hsBase, ↓reduceDIte]
  by_cases hsTgt : desc.sTarget.toNat * 8 + 7 < hi.size <;> simp only [hsTgt, ↓reduceDIte]
  by_cases hsAcc : desc.sAcc.toNat * 8 + 7 < hi.size <;> simp only [hsAcc, ↓reduceDIte]
  cases scanU32OrEq .. <;> rfl
@[inline] def execScanU32ShlEqHiLin (desc : @& ScanU32ShlEqDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  let sz := hi.size
  if hsIdx : desc.sIdx.toNat * 8 + 7 < sz then
    if hsLim : desc.sLim.toNat * 8 + 7 < sz then
      if hsBase : desc.sBase.toNat * 8 + 7 < sz then
        if hsTgt : desc.sTarget.toNat * 8 + 7 < sz then
          let i0 := Frame.get hi desc.sIdx hsIdx hhi
          let lim := Frame.get hi desc.sLim hsLim hhi
          let base := Frame.get hi desc.sBase hsBase hhi
          let target := Frame.get hi desc.sTarget hsTgt hhi
          match execScanU32ShlEqStep desc hi mem hhi hsIdx i0 lim base target with
          | none => .fallback hi mem
          | some (found, hi1) =>
            .ok (if found then desc.foundOff else desc.exitOff) hi1 mem
        else .fallback hi mem
      else .fallback hi mem
    else .fallback hi mem
  else .fallback hi mem
private theorem execScanU32ShlEqHiLin_match (desc : ScanU32ShlEqDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) :
    execScanU32ShlEqHiLin desc hi mem hhi =
      match execScanU32ShlEqHi desc hi mem hhi with
      | none => .fallback hi mem
      | some (off, hi') => .ok off hi' mem := by
  unfold execScanU32ShlEqHiLin execScanU32ShlEqHi
  by_cases hsIdx : desc.sIdx.toNat * 8 + 7 < hi.size <;> simp only [hsIdx, ↓reduceDIte]
  by_cases hsLim : desc.sLim.toNat * 8 + 7 < hi.size <;> simp only [hsLim, ↓reduceDIte]
  by_cases hsBase : desc.sBase.toNat * 8 + 7 < hi.size <;> simp only [hsBase, ↓reduceDIte]
  by_cases hsTgt : desc.sTarget.toNat * 8 + 7 < hi.size <;> simp only [hsTgt, ↓reduceDIte]
  cases execScanU32ShlEqStep .. <;> rfl

/-- Zero-allocation linear unified flat-`ByteArray` executor for `ScanKernelDesc` (`KernelLinOut`).
Borrows `desc` (`@&`), writes `hi` linearly without `hi` COW clones or boxed `Option`/`Prod`. -/
@[noinline] def execScanKernelHiLin (desc : @& ScanKernelDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) : KernelLinOut Nat :=
  match desc with
  | .u64AndNz d => execScanU64HiLin d hi mem hhi
  | .u8Ws d => execScanU8WsHiLin d hi mem hhi
  | .u8Dec d => execScanU8DecHiLin d hi mem hhi
  | .u8WsRot d => execScanU8WsRotHiLin d hi mem hhi
  | .u32OrEq d => execScanU32OrEqHiLin d hi mem hhi
  | .u32ShlEq d => execScanU32ShlEqHiLin d hi mem hhi
private theorem execScanKernelHiLin_match (desc : ScanKernelDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size) :
    execScanKernelHiLin desc hi mem hhi =
      match execScanKernelHi desc hi mem hhi with
      | none => .fallback hi mem
      | some (off, hi') => .ok off hi' mem := by
  cases desc <;> dsimp only [execScanKernelHiLin, execScanKernelHi]
  · exact execScanU64HiLin_match ..
  · exact execScanU8WsHiLin_match ..
  · exact execScanU8DecHiLin_match ..
  · exact execScanU8WsRotHiLin_match ..
  · exact execScanU32OrEqHiLin_match ..
  · exact execScanU32ShlEqHiLin_match ..
public theorem execScanKernelHiLin_fallback_eq {desc : ScanKernelDesc}
    {hi mem hi' mem' : ByteArray} {hhi : hi.size < USize.size}
    (h : execScanKernelHiLin desc hi mem hhi = .fallback hi' mem') :
    hi' = hi ∧ mem' = mem := by
  rw [execScanKernelHiLin_match] at h
  cases hx : execScanKernelHi desc hi mem hhi <;> simp only [hx] at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h
public theorem execScanKernelHiLin_ok {desc : ScanKernelDesc}
    {hi mem hi' mem' : ByteArray} {off : Nat} {hhi : hi.size < USize.size}
    (h : execScanKernelHiLin desc hi mem hhi = .ok off hi' mem') :
    mem' = mem ∧ execScanKernelHi desc hi mem hhi = some (off, hi') := by
  rw [execScanKernelHiLin_match] at h
  cases hx : execScanKernelHi desc hi mem hhi <;> simp only [hx] at h
  · cases h
  · cases h; exact ⟨rfl, rfl⟩

/-! ## Zero-Allocation Pure-`USize` CPS `ScanKernel` Executor (`execScanKernelHiCPS`) -/
@[inline] def scanOptSlotOkU (s? : @& Option Slot) (hiSz : USize) : Bool :=
  match s? with
  | none => true
  | some s => scanSlotByteOkU hiSz s
public theorem scanOptSlotOkU_iff {hi : ByteArray} {s? : Option Slot}
    (hhi : hi.size < USize.size) :
    scanOptSlotOkU s? hi.usize = true ↔ scanOptSlotOk s? hi.size = true := by
  cases s? with
  | none => simp [scanOptSlotOkU, scanOptSlotOk]
  | some s =>
    simp only [scanOptSlotOkU, scanOptSlotOk, decide_eq_true_iff]
    exact scanSlotByteOkU_iff hhi s

/-- Dependent CPS eliminator over `KernelLinOut Nat` (proof-only helper). -/
@[expose] def scanLinOutDispatch {α : Type} (o : KernelLinOut Nat)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ o = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) → o = .fallback hi' mem' → α) : α :=
  @KernelLinOut.casesOn Nat (fun x => o = x → α) o
    (fun ex hi' mem' h => kOk (USize.ofNat ex) hi' mem' ⟨ex, rfl, h⟩)
    (fun hi' mem' h => kFail hi' mem' h) rfl
private theorem scanLinOutDispatch_okEx {α : Type} {o : KernelLinOut Nat}
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ o = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) → o = .fallback hi' mem' → α)
    {exitOffU : USize} {hi' mem' : ByteArray}
    (h : ∃ ex, exitOffU = USize.ofNat ex ∧ o = .ok ex hi' mem') :
    kOk exitOffU hi' mem' h = scanLinOutDispatch o kOk kFail := by
  rcases h with ⟨ex, rfl, ho⟩; subst ho; rfl
private theorem scanLinOutDispatch_fallback {α : Type} {o : KernelLinOut Nat}
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ o = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) → o = .fallback hi' mem' → α)
    {hi' mem' : ByteArray} (h : o = .fallback hi' mem') :
    kFail hi' mem' h = scanLinOutDispatch o kOk kFail := by
  subst h; rfl
@[always_inline] def withScanSlotU {α : Type} (hi : @& ByteArray) (hhi : hi.size < USize.size)
    (s : Slot) (onFail : (¬ s.toNat * 8 + 7 < hi.size) → α)
    (k : (v : UInt64) → (hs : s.toNat * 8 + 7 < hi.size) → v = Frame.get hi s hs hhi → α) : α :=
  if hU : scanSlotByteOkU hi.usize s then
    let hs := (scanSlotByteOkU_iff hhi s).mp hU
    k (Frame.get hi s hs hhi) hs rfl
  else
    onFail (fun h => hU ((scanSlotByteOkU_iff hhi s).mpr h))
private theorem withScanSlotU_eq {α : Type} {hi : ByteArray} {hhi : hi.size < USize.size}
    {s : Slot} {x : α}
    {onFail : (¬ s.toNat * 8 + 7 < hi.size) → α}
    {k : (v : UInt64) → (hs : s.toNat * 8 + 7 < hi.size) → v = Frame.get hi s hs hhi → α}
    (hF : ∀ h, onFail h = x) (hT : ∀ v hs hv, k v hs hv = x) :
    withScanSlotU hi hhi s onFail k = x := by
  unfold withScanSlotU
  by_cases hU : scanSlotByteOkU hi.usize s
  · rw [dite_eq_left hU]; exact hT _ _ _
  · rw [dite_eq_right hU]; exact hF _
private theorem scan_dite_eq {P : Prop} [Decidable P] {α : Type} {x : α}
    {t : P → α} {e : ¬ P → α} (ht : ∀ h, t h = x) (he : ∀ h, e h = x) :
    (if h : P then t h else e h) = x := by
  by_cases h : P
  · rw [dite_eq_left h]; exact ht h
  · rw [dite_eq_right h]; exact he h
private theorem scan_klo_eq {α : Type} {x : α} {o : KernelLinOut Nat}
    {kOk : (ex : Nat) → (hi' mem' : ByteArray) → o = .ok ex hi' mem' → α}
    {kFl : (hi' mem' : ByteArray) → o = .fallback hi' mem' → α}
    (hOk : ∀ ex hi' mem' h, kOk ex hi' mem' h = x)
    (hFl : ∀ hi' mem' h, kFl hi' mem' h = x) :
    @KernelLinOut.casesOn Nat (fun y => o = y → α) o kOk kFl rfl = x := by
  cases o with
  | ok ex hi' mem' => exact hOk ex hi' mem' rfl
  | fallback hi' mem' => exact hFl hi' mem' rfl
private theorem scan_slotGet_set_self {hi : ByteArray} {s : Slot} {v : UInt64}
    (hs : Frame.SlotOk hi s) (hhi : hi.size < USize.size)
    (hs' : Frame.SlotOk (Frame.set hi s v hs hhi) s)
    (hhi' : (Frame.set hi s v hs hhi).size < USize.size) :
    Frame.get (Frame.set hi s v hs hhi) s hs' hhi' = v := by
  unfold Frame.get Frame.set Frame.slotGet Frame.slotSet ld8 st8
  exact ByteArray.ugetUInt64LE_usetUInt64LE_self hi (Frame.slotOff s) v _
private theorem scan_slot_disj_byte {s1 s2 k : Nat} (hne : s1 ≠ s2) (hk : k < 8) :
    ¬ (s1 * 8 ≤ s2 * 8 + k ∧ s2 * 8 + k < s1 * 8 + 8) := by
  intro ⟨hlo, hhi⟩
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have : (s1 + 1) * 8 ≤ s2 * 8 := Nat.mul_le_mul_right 8 hlt
    rw [Nat.add_mul, Nat.one_mul] at this
    exact Nat.not_lt_of_ge (Nat.le_trans this (Nat.le_add_right _ k)) hhi
  · have : (s2 + 1) * 8 ≤ s1 * 8 := Nat.mul_le_mul_right 8 hgt
    rw [Nat.add_mul, Nat.one_mul] at this
    exact Nat.not_lt_of_ge hlo (Nat.lt_of_lt_of_le (Nat.add_lt_add_left hk _) this)
private theorem scan_slotGet_set_other {hi : ByteArray} {s1 s2 : Slot} {v : UInt64}
    (hne : s1 ≠ s2) (hs1 : Frame.SlotOk hi s1) (hs2 : Frame.SlotOk hi s2)
    (hhi : hi.size < USize.size)
    (hs2' : Frame.SlotOk (Frame.set hi s1 v hs1 hhi) s2)
    (hhi' : (Frame.set hi s1 v hs1 hhi).size < USize.size) :
    Frame.get (Frame.set hi s1 v hs1 hhi) s2 hs2' hhi' = Frame.get hi s2 hs2 hhi := by
  unfold Frame.SlotOk at hs1 hs2
  unfold Frame.get Frame.set Frame.slotGet Frame.slotSet ld8 st8
  rw [ByteArray.ugetUInt64LE_eq_bytes, ByteArray.ugetUInt64LE_eq_bytes]
  have h1 := Frame.slotOff_toNat s1
  have h2 := Frame.slotOff_toNat s2
  have hneN : s1.toNat ≠ s2.toNat := fun h => hne (UInt16.toNat.inj h)
  have hst : (Frame.slotOff s1).toNat + 8 ≤ hi.size := h1.symm ▸ hs1
  have hbyte : ∀ (k : Nat) (hk : k < 8)
      (h' : (Frame.slotOff s2).toNat + k < (hi.usetUInt64LE (Frame.slotOff s1) v hst).size),
      (hi.usetUInt64LE (Frame.slotOff s1) v hst)[(Frame.slotOff s2).toNat + k]'h' =
        hi[(Frame.slotOff s2).toNat + k]'(Nat.lt_of_le_of_lt
          (Nat.add_le_add_left (Nat.le_of_lt_succ hk) _) (h2.symm ▸ hs2)) := by
    intro k hk h'
    rw [ByteArray.getElem_usetUInt64LE, ite_eq_right (by
      rw [h1, h2]; exact scan_slot_disj_byte hneN hk)]
  have h0 : ∀ (h' : (Frame.slotOff s2).toNat < (hi.usetUInt64LE (Frame.slotOff s1) v hst).size),
      (hi.usetUInt64LE (Frame.slotOff s1) v hst)[(Frame.slotOff s2).toNat]'h' =
        hi[(Frame.slotOff s2).toNat]'(Nat.lt_of_le_of_lt (Nat.le_add_right _ 7) (h2.symm ▸ hs2)) :=
    fun h' => hbyte 0 (by decide) h'
  rw [h0, hbyte 1 (by decide), hbyte 2 (by decide), hbyte 3 (by decide),
    hbyte 4 (by decide), hbyte 5 (by decide), hbyte 6 (by decide), hbyte 7 (by decide)]
private theorem scan_frameSetSz_get_self {sz : Nat} {hlim : sz < USize.size} {hi : ByteArray}
    {hsz : hi.size = sz} {s : Slot} {v : UInt64} {hs : s.toNat * 8 + 7 < sz}
    {hs' : Frame.SlotOk (frameSetSzHi sz hlim hi hsz s v hs).1 s}
    {hlim' : (frameSetSzHi sz hlim hi hsz s v hs).1.size < USize.size} :
    Frame.get (frameSetSzHi sz hlim hi hsz s v hs).1 s hs' hlim' = v := by
  dsimp only [frameSetSzHi]; exact scan_slotGet_set_self ..
private theorem scan_frameSetSz_get_other {sz : Nat} {hlim : sz < USize.size} {hi : ByteArray}
    {hsz : hi.size = sz} {s1 s2 : Slot} {v : UInt64} (hne : s1 ≠ s2)
    {hs1 : s1.toNat * 8 + 7 < sz} {hs2 : s2.toNat * 8 + 7 < sz}
    {hs2' : Frame.SlotOk (frameSetSzHi sz hlim hi hsz s1 v hs1).1 s2}
    {hlim' : (frameSetSzHi sz hlim hi hsz s1 v hs1).1.size < USize.size} :
    Frame.get (frameSetSzHi sz hlim hi hsz s1 v hs1).1 s2 hs2' hlim' =
      Frame.get hi s2 (by unfold Frame.SlotOk; rw [hsz]; exact hs2) (by rw [hsz]; exact hlim) := by
  dsimp only [frameSetSzHi]
  exact scan_slotGet_set_other hne _ (by unfold Frame.SlotOk; rw [hsz]; exact hs2) _ hs2' hlim'

/-- Non-CPS zero-allocation `scanU64AndNz` tail loop returning a single unboxed `UInt64` `iF`. -/
def scanU64AndNzIdxFast (base mask lim : UInt64) (mem : @& ByteArray)
    (hsz : mem.size < USize.size) (hfit : base.toNat + lim.toNat * 8 ≤ mem.size)
    (i : UInt64) : UInt64 :=
  if hlt : i < lim then
    let w := ld8 mem (scanU64Addr base i).toUSize (scanRange8_addr_ok hfit hsz hlt) hsz
    if (w &&& mask) != 0 then i
    else scanU64AndNzIdxFast base mask lim mem hsz hfit (i + 1)
  else i
termination_by lim.toNat - i.toNat
decreasing_by exact scan_dec_lt hlt
public theorem scanU64AndNzIdxFast_spec (desc : ScanU64AndNzDesc) (base mask lim : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfit : base.toNat + lim.toNat * 8 ≤ mem.size)
    (sz : Nat) (hlim : sz < USize.size) (hsIdx : desc.sIdx.toNat * 8 + 7 < sz)
    (hsVal : desc.sVal.toNat * 8 + 7 < sz) (hi : ByteArray) (hhiSz : hi.size = sz) (i : UInt64) :
    let iF := scanU64AndNzIdxFast base mask lim mem hsz hfit i
    (if hlt : iF < lim then
      let w := ld8 mem (scanU64Addr base iF).toUSize (scanRange8_addr_ok hfit hsz hlt) hsz
      let r1 := frameSetSzHi sz hlim hi hhiSz desc.sIdx iF hsIdx
      let r2 := frameSetSzHi sz hlim r1.1 r1.2 desc.sVal (w &&& mask) hsVal
      .ok desc.foundOff r2.1 mem
    else
      let r1 := frameSetSzHi sz hlim hi hhiSz desc.sIdx iF hsIdx
      let r2 := frameSetSzHi sz hlim r1.1 r1.2 desc.sVal 0 hsVal
      .ok desc.exitOff r2.1 mem) =
    scanU64AndNzCoreLin desc base mask lim mem hsz hfit sz hlim hsIdx hsVal hi hhiSz i := by
  dsimp only; rw [scanU64AndNzIdxFast, scanU64AndNzCoreLin]
  by_cases hlt : i < lim
  · simp only [hlt, ↓reduceDIte]
    by_cases hv : ((ld8 mem (scanU64Addr base i).toUSize
        (scanRange8_addr_ok hfit hsz hlt) hsz &&& mask) != 0) = true
    · simp only [hv, ↓reduceIte, hlt, ↓reduceDIte]
    · simp only [hv, Bool.false_eq_true, ↓reduceIte]
      exact scanU64AndNzIdxFast_spec desc base mask lim mem hsz hfit sz hlim hsIdx hsVal hi hhiSz
        (i + 1)
  · simp only [hlt, ↓reduceDIte]
termination_by lim.toNat - i.toNat
decreasing_by exact scan_dec_lt hlt
@[inline] def execScanU64HiCPS {α : Type} (desc : @& ScanU64AndNzDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execScanU64HiLin desc hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) →
      execScanU64HiLin desc hi mem hhi = .fallback hi' mem' → α) : α :=
  withScanSlotU hi hhi desc.sIdx
    (fun h => kFail hi mem (by unfold execScanU64HiLin; exact dite_eq_right h))
    fun i0 hsIdx hi0 =>
  withScanSlotU hi hhi desc.sLim
    (fun h => kFail hi mem (by unfold execScanU64HiLin; rw [dite_eq_left hsIdx, dite_eq_right h]))
    fun lim hsLim hlim =>
  withScanSlotU hi hhi desc.sBase
    (fun h => kFail hi mem (by
      unfold execScanU64HiLin; rw [dite_eq_left hsIdx, dite_eq_left hsLim, dite_eq_right h]))
    fun base hsBase hbase =>
  withScanSlotU hi hhi desc.sMask
    (fun h => kFail hi mem (by
      unfold execScanU64HiLin
      rw [dite_eq_left hsIdx, dite_eq_left hsLim, dite_eq_left hsBase, dite_eq_right h]))
    fun mask hsMask hmask =>
  if hsValU : scanSlotByteOkU hi.usize desc.sVal then
    let hsVal := (scanSlotByteOkU_iff hhi desc.sVal).mp hsValU
    have hBody := execScanU64HiLin_enter hsIdx hsLim hsBase hsMask hsVal hi0 hlim hbase hmask
    if hchk : checkScanU64Bounds desc.idx32 i0 lim base mem then
      let hsz := scan_u64_bounds_hsz hchk
      let hparts := scan_u64_bounds_parts hchk
      let addr0 := scanU64Addr base i0
      let w0 := ld8 mem addr0.toUSize (scanAddr8OkU64_lt hsz hparts.2.1) hsz
      let v0 := w0 &&& mask
      if hv0 : v0 != 0 then
        let r1 := frameSetSzHi hi.size hhi hi rfl desc.sIdx i0 hsIdx
        let r2 := frameSetSzHi hi.size hhi r1.1 r1.2 desc.sVal v0 hsVal
        kOk (USize.ofNat desc.foundOff) r2.1 mem ⟨desc.foundOff, rfl, by
          rw [hBody, dite_eq_left hchk]; exact ite_eq_left hv0⟩
      else
        let i1 := i0 + 1
        if hlt : i1 < lim then
          let hfit := scanRange8OkU64_fit hsz hlt hparts.2.2
          let iF := scanU64AndNzIdxFast base mask lim mem hsz hfit i1
          have hSpec := scanU64AndNzIdxFast_spec desc base mask lim mem hsz hfit hi.size hhi
            hsIdx hsVal hi rfl i1
          have hCore : execScanU64HiLin desc hi mem hhi =
              scanU64AndNzCoreLin desc base mask lim mem hsz hfit hi.size hhi hsIdx hsVal hi
                rfl i1 := by
            rw [hBody, dite_eq_left hchk, ite_eq_right hv0, dite_eq_left hlt]
          if hltF : iF < lim then
            let w := ld8 mem (scanU64Addr base iF).toUSize (scanRange8_addr_ok hfit hsz hltF) hsz
            let r1 := frameSetSzHi hi.size hhi hi rfl desc.sIdx iF hsIdx
            let r2 := frameSetSzHi hi.size hhi r1.1 r1.2 desc.sVal (w &&& mask) hsVal
            kOk (USize.ofNat desc.foundOff) r2.1 mem ⟨desc.foundOff, rfl, by
              rw [hCore, ← hSpec]; exact dite_eq_left hltF⟩
          else
            let r1 := frameSetSzHi hi.size hhi hi rfl desc.sIdx iF hsIdx
            let r2 := frameSetSzHi hi.size hhi r1.1 r1.2 desc.sVal 0 hsVal
            kOk (USize.ofNat desc.exitOff) r2.1 mem ⟨desc.exitOff, rfl, by
              rw [hCore, ← hSpec]; exact dite_eq_right hltF⟩
        else
          let r1 := frameSetSzHi hi.size hhi hi rfl desc.sIdx i1 hsIdx
          let r2 := frameSetSzHi hi.size hhi r1.1 r1.2 desc.sVal 0 hsVal
          kOk (USize.ofNat desc.exitOff) r2.1 mem ⟨desc.exitOff, rfl, by
            rw [hBody, dite_eq_left hchk, ite_eq_right hv0, dite_eq_right hlt]⟩
    else kFail hi mem (by rw [hBody]; exact dite_eq_right hchk)
  else kFail hi mem (by
    have hnv : ¬ desc.sVal.toNat * 8 + 7 < hi.size :=
      fun h => hsValU ((scanSlotByteOkU_iff hhi desc.sVal).mpr h)
    unfold execScanU64HiLin
    rw [dite_eq_left hsIdx, dite_eq_left hsLim, dite_eq_left hsBase, dite_eq_left hsMask,
      dite_eq_right hnv])

/-- Non-CPS zero-allocation shared `scanU8SkipWs` / `scanU8SkipWsRot` tail loop returning a single
unboxed `UInt64` pointer `pF`. -/
def scanU8SkipWsPtrFast (pEnd : UInt64) (mem : @& ByteArray)
    (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size) (p : UInt64) : UInt64 :=
  if hlt : p < pEnd then
    let c := ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend)
    if isAsciiWs c then scanU8SkipWsPtrFast pEnd mem hsz hend (p + 1)
    else p
  else p
termination_by pEnd.toNat - p.toNat
decreasing_by exact scan_dec_lt hlt
public theorem scanU8_prev_ptr_lt {p0 p pEnd : UInt64} {mem : ByteArray}
    (hsz : mem.size < USize.size) (hgt : p0 < p) (hle : p ≤ pEnd) (hend : pEnd.toNat ≤ mem.size) :
    (p - 1).toUSize.toNat < mem.size := by
  have hpos : 0 < p.toNat := Nat.lt_of_le_of_lt (Nat.zero_le _) hgt
  have hge1 : (1 : UInt64) ≤ p := UInt64.le_iff_toNat_le.mpr hpos
  have hsub : (p - 1).toNat = p.toNat - 1 := by rw [UInt64.toNat_sub_of_le p 1 hge1]; rfl
  have hlt : (p - 1).toNat < mem.size :=
    Nat.lt_of_lt_of_le (hsub ▸ Nat.sub_lt hpos Nat.zero_lt_one) (Nat.le_trans hle hend)
  rw [UInt64.toNat_toUSize, Nat.mod_eq_of_lt (Nat.lt_trans hlt hsz)]; exact hlt
public theorem scanU8SkipWsPtrFast_bounds (pEnd : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size) (p0 p : UInt64)
    (hge : p0 ≤ p) (hp : p0 < p → p ≤ pEnd) :
    let pF := scanU8SkipWsPtrFast pEnd mem hsz hend p
    p0 ≤ pF ∧ (p0 < pF → pF ≤ pEnd) := by
  dsimp only; rw [scanU8SkipWsPtrFast]
  by_cases hlt : p < pEnd
  · rw [dite_eq_left hlt]
    by_cases hws : isAsciiWs (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend)) = true
    · rw [ite_eq_left hws]
      exact scanU8SkipWsPtrFast_bounds pEnd mem hsz hend p0 (p + 1)
        (scan_u64_le_add1 hge hlt) (fun _ => scan_u64_add1_le hlt)
    · rw [ite_eq_right hws]; exact ⟨hge, hp⟩
  · rw [dite_eq_right hlt]; exact ⟨hge, hp⟩
termination_by pEnd.toNat - p.toNat
decreasing_by exact scan_dec_lt hlt
public theorem scanU8SkipWsPtrFast_spec (desc : ScanU8WsDesc) (pEnd : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size)
    (sz : Nat) (hlim : sz < USize.size) (hsP : desc.sP.toNat * 8 + 7 < sz)
    (hOkC : scanOptSlotOk desc.sC? sz = true) (hOkP1 : scanOptSlotOk desc.sP1? sz = true)
    (hi : ByteArray) (hhiSz : hi.size = sz) (p0 c0 p10 p lastC lastP1 : UInt64)
    (hge : p0 ≤ p) (hp : p0 < p → p ≤ pEnd)
    (h0 : p = p0 → lastC = c0 ∧ lastP1 = p10)
    (hprev : ∀ (hgt : p0 < p),
      lastC = ld1 mem (p - 1).toUSize (scanU8_prev_ptr_lt hsz hgt (hp hgt) hend) ∧
      lastP1 = p) :
    let pF := scanU8SkipWsPtrFast pEnd mem hsz hend p
    (if hlt : pF < pEnd then
      let c := ld1 mem pF.toUSize (scanU8_ptr_lt hsz hlt hend)
      let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP pF hsP
      let r2 := scanFrameSetOptLin sz hlim r1.1 r1.2 desc.sC? c hOkC
      let r3 := scanFrameSetOptLin sz hlim r2.1 r2.2 desc.sP1? (pF + 1) hOkP1
      .ok desc.nonWsOff r3.1 mem
    else if hgt : p0 < pF then
      let cF := ld1 mem (pF - 1).toUSize
        (scanU8_prev_ptr_lt hsz hgt ((scanU8SkipWsPtrFast_bounds pEnd mem hsz hend p0 p hge hp).2
          hgt) hend)
      let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP pF hsP
      let r2 := scanFrameSetOptLin sz hlim r1.1 r1.2 desc.sC? cF hOkC
      let r3 := scanFrameSetOptLin sz hlim r2.1 r2.2 desc.sP1? pF hOkP1
      .ok desc.eofOff r3.1 mem
    else
      let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP pF hsP
      let r2 := scanFrameSetOptLin sz hlim r1.1 r1.2 desc.sC? c0 hOkC
      let r3 := scanFrameSetOptLin sz hlim r2.1 r2.2 desc.sP1? p10 hOkP1
      .ok desc.eofOff r3.1 mem) =
    scanU8SkipWsCoreLin desc pEnd mem hsz hend sz hlim hsP hOkC hOkP1 hi hhiSz p lastC lastP1 := by
  have hUnf : scanU8SkipWsPtrFast pEnd mem hsz hend p =
      (if hlt : p < pEnd then
        if isAsciiWs (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend)) then
          scanU8SkipWsPtrFast pEnd mem hsz hend (p + 1)
        else p
      else p) := by conv => lhs; rw [scanU8SkipWsPtrFast]
  dsimp only; rw [scanU8SkipWsCoreLin]
  by_cases hlt : p < pEnd
  · rw [dite_eq_left hlt] at hUnf ⊢
    by_cases hws : isAsciiWs (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend)) = true
    · rw [ite_eq_left hws] at hUnf ⊢
      have hrec := scanU8SkipWsPtrFast_spec desc pEnd mem hsz hend sz hlim hsP hOkC hOkP1 hi hhiSz
        p0 c0 p10 (p + 1) (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend)) (p + 1)
        (scan_u64_le_add1 hge hlt) (fun _ => scan_u64_add1_le hlt)
        (fun heq => False.elim (scan_u64_add1_ne_le hge hlt heq))
        (fun _ => ⟨by simp only [scan_u64_add1_sub1 hlt], rfl⟩)
      dsimp only at hrec; simp only [hUnf]; exact hrec
    · rw [ite_eq_right hws] at hUnf ⊢; simp only [hUnf, hlt, ↓reduceDIte]
  · rw [dite_eq_right hlt] at hUnf ⊢; simp only [hUnf, hlt, ↓reduceDIte]
    by_cases hgt : p0 < p
    · rw [dite_eq_left hgt]; rcases hprev hgt with ⟨hc, hp1⟩; rw [hc, hp1]
    · rw [dite_eq_right hgt]; rcases h0 (scan_u64_eq_of_le_not_lt hge hgt).symm with ⟨hc, hp1⟩
      rw [hc, hp1]
termination_by pEnd.toNat - p.toNat
decreasing_by exact scan_dec_lt hlt
@[inline] def execScanU8WsHiCPS {α : Type} (desc : @& ScanU8WsDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execScanU8WsHiLin desc hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) →
      execScanU8WsHiLin desc hi mem hhi = .fallback hi' mem' → α) : α :=
  withScanSlotU hi hhi desc.sP
    (fun h => kFail hi mem (by unfold execScanU8WsHiLin; exact dite_eq_right h))
    fun p0 hsP hp0 =>
  withScanSlotU hi hhi desc.sEnd
    (fun h => kFail hi mem (by unfold execScanU8WsHiLin; rw [dite_eq_left hsP, dite_eq_right h]))
    fun pEnd hsEnd hpEnd =>
  if hOkCU : scanOptSlotOkU desc.sC? hi.usize then
    let hOkC := (scanOptSlotOkU_iff hhi).mp hOkCU
    if hOkP1U : scanOptSlotOkU desc.sP1? hi.usize then
      let hOkP1 := (scanOptSlotOkU_iff hhi).mp hOkP1U
      let c0 := scanReadOptLin hi hhi desc.sC? hOkC
      let p10 := scanReadOptLin hi hhi desc.sP1? hOkP1
      if hchk : checkScanU8WsBounds p0 pEnd mem then
        let hsz := scan_u8Ws_bounds_hsz hchk
        let hend := scan_u8Ws_bounds_end hchk
        let pF := scanU8SkipWsPtrFast pEnd mem hsz hend p0
        have hSpec := scanU8SkipWsPtrFast_spec desc pEnd mem hsz hend hi.size hhi hsP hOkC hOkP1
          hi rfl p0 c0 p10 p0 c0 p10 (UInt64.le_refl p0)
          (fun h => absurd h (Nat.lt_irrefl _)) (fun _ => ⟨rfl, rfl⟩)
          (fun h => absurd h (Nat.lt_irrefl _))
        have hCore : execScanU8WsHiLin desc hi mem hhi =
            scanU8SkipWsCoreLin desc pEnd mem hsz hend hi.size hhi hsP hOkC hOkP1 hi rfl
              p0 c0 p10 := by
          unfold execScanU8WsHiLin
          rw [dite_eq_left hsP, dite_eq_left hsEnd, dite_eq_left hOkC, dite_eq_left hOkP1]
          dsimp only; rw [← hp0, ← hpEnd, dite_eq_left hchk]
        if hlt : pF < pEnd then
          let c := ld1 mem pF.toUSize (scanU8_ptr_lt hsz hlt hend)
          let r1 := frameSetSzHi hi.size hhi hi rfl desc.sP pF hsP
          let r2 := scanFrameSetOptLin hi.size hhi r1.1 r1.2 desc.sC? c hOkC
          let r3 := scanFrameSetOptLin hi.size hhi r2.1 r2.2 desc.sP1? (pF + 1) hOkP1
          kOk (USize.ofNat desc.nonWsOff) r3.1 mem ⟨desc.nonWsOff, rfl, by
            rw [hCore, ← hSpec]; exact dite_eq_left hlt⟩
        else if hgt : p0 < pF then
          let cF := ld1 mem (pF - 1).toUSize
            (scanU8_prev_ptr_lt hsz hgt
              ((scanU8SkipWsPtrFast_bounds pEnd mem hsz hend p0 p0 (UInt64.le_refl p0)
                (fun h => absurd h (Nat.lt_irrefl _))).2 hgt) hend)
          let r1 := frameSetSzHi hi.size hhi hi rfl desc.sP pF hsP
          let r2 := scanFrameSetOptLin hi.size hhi r1.1 r1.2 desc.sC? cF hOkC
          let r3 := scanFrameSetOptLin hi.size hhi r2.1 r2.2 desc.sP1? pF hOkP1
          kOk (USize.ofNat desc.eofOff) r3.1 mem ⟨desc.eofOff, rfl, by
            rw [hCore, ← hSpec, dite_eq_right hlt]; exact dite_eq_left hgt⟩
        else
          let r1 := frameSetSzHi hi.size hhi hi rfl desc.sP pF hsP
          let r2 := scanFrameSetOptLin hi.size hhi r1.1 r1.2 desc.sC? c0 hOkC
          let r3 := scanFrameSetOptLin hi.size hhi r2.1 r2.2 desc.sP1? p10 hOkP1
          kOk (USize.ofNat desc.eofOff) r3.1 mem ⟨desc.eofOff, rfl, by
            rw [hCore, ← hSpec, dite_eq_right hlt]; exact dite_eq_right hgt⟩
      else kFail hi mem (by
        unfold execScanU8WsHiLin
        rw [dite_eq_left hsP, dite_eq_left hsEnd, dite_eq_left hOkC, dite_eq_left hOkP1]
        dsimp only; rw [← hp0, ← hpEnd, dite_eq_right hchk])
    else kFail hi mem (by
      have hn : ¬ scanOptSlotOk desc.sP1? hi.size = true :=
        fun h => hOkP1U ((scanOptSlotOkU_iff hhi).mpr h)
      unfold execScanU8WsHiLin
      rw [dite_eq_left hsP, dite_eq_left hsEnd, dite_eq_left hOkC, dite_eq_right hn])
  else kFail hi mem (by
    have hn : ¬ scanOptSlotOk desc.sC? hi.size = true :=
      fun h => hOkCU ((scanOptSlotOkU_iff hhi).mpr h)
    unfold execScanU8WsHiLin; rw [dite_eq_left hsP, dite_eq_left hsEnd, dite_eq_right hn])

/-- Non-CPS zero-allocation `scanU8ParseDec` tail loop returning the linearly updated frame
`ByteArray` directly (`0` heap allocations). -/
def scanU8ParseDecHiFast (desc : @& ScanU8DecDesc) (pEnd lim : UInt64)
    (mem : @& ByteArray) (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size)
    (sz : Nat) (hlim : sz < USize.size)
    (hsP : desc.sP.toNat * 8 + 7 < sz) (hsVal : desc.sVal.toNat * 8 + 7 < sz)
    (hsC : desc.sC.toNat * 8 + 7 < sz) (hsD : desc.sD.toNat * 8 + 7 < sz)
    (hi : ByteArray) (hhiSz : hi.size = sz) (p val lastC lastD : UInt64) : ByteArray :=
  if hlt : p < pEnd then
    let c := ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend)
    let d := c - 48
    if d < 10 then
      let val' := val * 10 + d
      if val' < lim then
        scanU8ParseDecHiFast desc pEnd lim mem hsz hend sz hlim hsP hsVal hsC hsD
          hi hhiSz (p + 1) val' c d
      else
        let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP p hsP
        let r2 := frameSetSzHi sz hlim r1.1 r1.2 desc.sVal val' hsVal
        let r3 := frameSetSzHi sz hlim r2.1 r2.2 desc.sC c hsC
        (frameSetSzHi sz hlim r3.1 r3.2 desc.sD d hsD).1
    else
      let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP p hsP
      let r2 := frameSetSzHi sz hlim r1.1 r1.2 desc.sVal val hsVal
      let r3 := frameSetSzHi sz hlim r2.1 r2.2 desc.sC c hsC
      (frameSetSzHi sz hlim r3.1 r3.2 desc.sD d hsD).1
  else
    let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP p hsP
    let r2 := frameSetSzHi sz hlim r1.1 r1.2 desc.sVal val hsVal
    let r3 := frameSetSzHi sz hlim r2.1 r2.2 desc.sC lastC hsC
    (frameSetSzHi sz hlim r3.1 r3.2 desc.sD lastD hsD).1
termination_by pEnd.toNat - p.toNat
decreasing_by exact scan_dec_lt hlt
public theorem scanU8ParseDecHiFast_size (desc : ScanU8DecDesc) (pEnd lim : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size)
    (sz : Nat) (hlim : sz < USize.size)
    (hsP : desc.sP.toNat * 8 + 7 < sz) (hsVal : desc.sVal.toNat * 8 + 7 < sz)
    (hsC : desc.sC.toNat * 8 + 7 < sz) (hsD : desc.sD.toNat * 8 + 7 < sz)
    (hi : ByteArray) (hhiSz : hi.size = sz) (p val lastC lastD : UInt64) :
    (scanU8ParseDecHiFast desc pEnd lim mem hsz hend sz hlim hsP hsVal hsC hsD
      hi hhiSz p val lastC lastD).size = sz := by
  rw [scanU8ParseDecHiFast]
  by_cases hlt : p < pEnd
  · rw [dite_eq_left hlt]
    by_cases hd : (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend) - 48) < 10
    · rw [ite_eq_left hd]
      by_cases hv : val * 10 + (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend) - 48) < lim
      · rw [ite_eq_left hv]
        exact scanU8ParseDecHiFast_size desc pEnd lim mem hsz hend sz hlim hsP hsVal hsC hsD
          hi hhiSz (p + 1) _ _ _
      · rw [ite_eq_right hv]; exact (frameSetSzHi sz hlim _ _ desc.sD _ hsD).2
    · rw [ite_eq_right hd]; exact (frameSetSzHi sz hlim _ _ desc.sD _ hsD).2
  · rw [dite_eq_right hlt]; exact (frameSetSzHi sz hlim _ _ desc.sD _ hsD).2
termination_by pEnd.toNat - p.toNat
decreasing_by exact scan_dec_lt hlt
private theorem scanU8ParseDec_getP {sz : Nat} {hlim : sz < USize.size} {hi : ByteArray}
    {hhiSz : hi.size = sz} {sP sVal sC sD : Slot}
    {hsP : sP.toNat * 8 + 7 < sz} {hsVal : sVal.toNat * 8 + 7 < sz}
    {hsC : sC.toNat * 8 + 7 < sz} {hsD : sD.toNat * 8 + 7 < sz}
    (hPV : sP ≠ sVal) (hPC : sP ≠ sC) (hPD : sP ≠ sD) (v1 v2 v3 v4 : UInt64) :
    let r1 := frameSetSzHi sz hlim hi hhiSz sP v1 hsP
    let r2 := frameSetSzHi sz hlim r1.1 r1.2 sVal v2 hsVal
    let r3 := frameSetSzHi sz hlim r2.1 r2.2 sC v3 hsC
    let r4 := frameSetSzHi sz hlim r3.1 r3.2 sD v4 hsD
    Frame.get r4.1 sP (by unfold Frame.SlotOk; rw [r4.2]; exact hsP)
      (by rw [r4.2]; exact hlim) = v1 := by
  dsimp only
  rw [scan_frameSetSz_get_other hPD.symm (hs2 := hsP),
    scan_frameSetSz_get_other hPC.symm (hs2 := hsP),
    scan_frameSetSz_get_other hPV.symm (hs2 := hsP),
    scan_frameSetSz_get_self]
public theorem scanU8ParseDecHiFast_spec (desc : ScanU8DecDesc) (pEnd lim : UInt64)
    (mem : ByteArray) (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size)
    (sz : Nat) (hlim : sz < USize.size)
    (hsP : desc.sP.toNat * 8 + 7 < sz) (hsVal : desc.sVal.toNat * 8 + 7 < sz)
    (hsC : desc.sC.toNat * 8 + 7 < sz) (hsD : desc.sD.toNat * 8 + 7 < sz)
    (hPV : desc.sP ≠ desc.sVal) (hPC : desc.sP ≠ desc.sC) (hPD : desc.sP ≠ desc.sD)
    (hi : ByteArray) (hhiSz : hi.size = sz) (p val lastC lastD : UInt64) :
    let hi' := scanU8ParseDecHiFast desc pEnd lim mem hsz hend sz hlim hsP hsVal hsC hsD
      hi hhiSz p val lastC lastD
    have hsz' : hi'.size = sz := scanU8ParseDecHiFast_size desc pEnd lim mem hsz hend sz hlim
      hsP hsVal hsC hsD hi hhiSz p val lastC lastD
    let pF := Frame.get hi' desc.sP (by unfold Frame.SlotOk; rw [hsz']; exact hsP)
      (by rw [hsz']; exact hlim)
    let ex :=
      if hlt : pF < pEnd then
        if (ld1 mem pF.toUSize (scanU8_ptr_lt hsz hlt hend) - 48) < 10 then desc.ovfOff
        else desc.nonDigOff
      else desc.eofOff
    .ok ex hi' mem =
      scanU8ParseDecCoreLin desc pEnd lim mem hsz hend sz hlim hsP hsVal hsC hsD
        hi hhiSz p val lastC lastD := by
  have hUnf := scanU8ParseDecHiFast.eq_1 desc pEnd lim mem hsz hend sz hlim hsP hsVal hsC hsD
    hi hhiSz p val lastC lastD
  dsimp only; rw [scanU8ParseDecCoreLin]
  by_cases hlt : p < pEnd
  · rw [dite_eq_left hlt] at hUnf ⊢
    by_cases hd : (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend) - 48) < 10
    · rw [ite_eq_left hd] at hUnf ⊢
      by_cases hv : val * 10 + (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend) - 48) < lim
      · rw [ite_eq_left hv] at hUnf ⊢
        have hrec := scanU8ParseDecHiFast_spec desc pEnd lim mem hsz hend sz hlim hsP hsVal hsC hsD
          hPV hPC hPD hi hhiSz (p + 1)
          (val * 10 + (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend) - 48))
          (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend))
          (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend) - 48)
        dsimp only at hrec; simp only [hUnf]; exact hrec
      · rw [ite_eq_right hv] at hUnf ⊢
        simp only [hUnf, scanU8ParseDec_getP hPV hPC hPD, hlt, ↓reduceDIte, hd, ↓reduceIte]
    · rw [ite_eq_right hd] at hUnf ⊢
      simp only [hUnf, scanU8ParseDec_getP hPV hPC hPD, hlt, ↓reduceDIte, hd, ↓reduceIte]
  · rw [dite_eq_right hlt] at hUnf ⊢
    simp only [hUnf, scanU8ParseDec_getP hPV hPC hPD, hlt, ↓reduceDIte]
termination_by pEnd.toNat - p.toNat
decreasing_by exact scan_dec_lt hlt
@[inline] def execScanU8DecHiCPS {α : Type} (desc : @& ScanU8DecDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execScanU8DecHiLin desc hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) →
      execScanU8DecHiLin desc hi mem hhi = .fallback hi' mem' → α) : α :=
  withScanSlotU hi hhi desc.sP
    (fun h => kFail hi mem (by unfold execScanU8DecHiLin; exact dite_eq_right h))
    fun p0 hsP hp0 =>
  withScanSlotU hi hhi desc.sEnd
    (fun h => kFail hi mem (by unfold execScanU8DecHiLin; rw [dite_eq_left hsP, dite_eq_right h]))
    fun pEnd hsEnd hpEnd =>
  withScanSlotU hi hhi desc.sVal
    (fun h => kFail hi mem (by
      unfold execScanU8DecHiLin; rw [dite_eq_left hsP, dite_eq_left hsEnd, dite_eq_right h]))
    fun val0 hsVal hval0 =>
  withScanSlotU hi hhi desc.sC
    (fun h => kFail hi mem (by
      unfold execScanU8DecHiLin
      rw [dite_eq_left hsP, dite_eq_left hsEnd, dite_eq_left hsVal, dite_eq_right h]))
    fun c0 hsC hc0 =>
  withScanSlotU hi hhi desc.sD
    (fun h => kFail hi mem (by
      unfold execScanU8DecHiLin
      rw [dite_eq_left hsP, dite_eq_left hsEnd, dite_eq_left hsVal, dite_eq_left hsC,
        dite_eq_right h]))
    fun d0 hsD hd0 =>
  if hchk : checkScanU8DecBounds desc.isRotated p0 pEnd mem then
    let hsz := scan_u8Dec_bounds_hsz hchk
    let hend := scan_u8Dec_bounds_end hchk
    have hCore : execScanU8DecHiLin desc hi mem hhi =
        scanU8ParseDecCoreLin desc pEnd desc.lim mem hsz hend hi.size hhi hsP hsVal hsC hsD
          hi rfl p0 val0 c0 d0 := by
      subst hp0; subst hpEnd; subst hval0; subst hc0; subst hd0
      unfold execScanU8DecHiLin
      rw [dite_eq_left hsP, dite_eq_left hsEnd, dite_eq_left hsVal, dite_eq_left hsC,
        dite_eq_left hsD, dite_eq_left hchk]
    if hdisj : desc.sP != desc.sVal && desc.sP != desc.sC && desc.sP != desc.sD then
      have hd : desc.sP ≠ desc.sVal ∧ desc.sP ≠ desc.sC ∧ desc.sP ≠ desc.sD := by
        obtain ⟨h12, h3⟩ := (Bool.and_eq_true _ _).mp hdisj
        obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h12
        exact ⟨bne_iff_ne.mp h1, bne_iff_ne.mp h2, bne_iff_ne.mp h3⟩
      let hi' := scanU8ParseDecHiFast desc pEnd desc.lim mem hsz hend hi.size hhi hsP hsVal hsC
        hsD hi rfl p0 val0 c0 d0
      have hsz' : hi'.size = hi.size := scanU8ParseDecHiFast_size desc pEnd desc.lim mem hsz hend
        hi.size hhi hsP hsVal hsC hsD hi rfl p0 val0 c0 d0
      let pF := Frame.get hi' desc.sP (by unfold Frame.SlotOk; rw [hsz']; exact hsP)
        (by rw [hsz']; exact hhi)
      let ex :=
        if hlt : pF < pEnd then
          if (ld1 mem pF.toUSize (scanU8_ptr_lt hsz hlt hend) - 48) < 10 then desc.ovfOff
          else desc.nonDigOff
        else desc.eofOff
      kOk (USize.ofNat ex) hi' mem ⟨ex, rfl, by
        rw [hCore]
        exact (scanU8ParseDecHiFast_spec desc pEnd desc.lim mem hsz hend hi.size hhi hsP hsVal hsC
          hsD hd.1 hd.2.1 hd.2.2 hi rfl p0 val0 c0 d0).symm⟩
    else
      @KernelLinOut.casesOn Nat
        (fun y => scanU8ParseDecCoreLin desc pEnd desc.lim mem hsz hend hi.size hhi hsP hsVal hsC
          hsD hi rfl p0 val0 c0 d0 = y → α)
        (scanU8ParseDecCoreLin desc pEnd desc.lim mem hsz hend hi.size hhi hsP hsVal hsC
          hsD hi rfl p0 val0 c0 d0)
        (fun ex hi' mem' hm => kOk (USize.ofNat ex) hi' mem' ⟨ex, rfl, hCore.trans hm⟩)
        (fun hi' mem' hm => kFail hi' mem' (hCore.trans hm)) rfl
  else kFail hi mem (by
    subst hp0; subst hpEnd; subst hval0; subst hc0; subst hd0
    unfold execScanU8DecHiLin
    rw [dite_eq_left hsP, dite_eq_left hsEnd, dite_eq_left hsVal, dite_eq_left hsC,
      dite_eq_left hsD, dite_eq_right hchk])
public theorem scanU8SkipWsRotPtrFast_spec (desc : ScanU8WsDesc) (pEnd : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hend : pEnd.toNat ≤ mem.size)
    (sz : Nat) (hlim : sz < USize.size) (hsP : desc.sP.toNat * 8 + 7 < sz)
    (hOkC : scanOptSlotOk desc.sC? sz = true)
    (hi : ByteArray) (hhiSz : hi.size = sz) (p0 p lastC : UInt64)
    (hge : p0 ≤ p) (hp : p0 < p → p ≤ pEnd)
    (h0 : p = p0 → lastC = 0)
    (hprev : ∀ (hgt : p0 < p),
      lastC = ld1 mem (p - 1).toUSize (scanU8_prev_ptr_lt hsz hgt (hp hgt) hend)) :
    let pF := scanU8SkipWsPtrFast pEnd mem hsz hend p
    (if hlt : pF < pEnd then
      let c := ld1 mem pF.toUSize (scanU8_ptr_lt hsz hlt hend)
      let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP pF hsP
      let r2 := scanFrameSetOptLin sz hlim r1.1 r1.2 desc.sC? c hOkC
      .ok desc.nonWsOff r2.1 mem
    else if hgt : p0 < pF then
      let cF := ld1 mem (pF - 1).toUSize
        (scanU8_prev_ptr_lt hsz hgt ((scanU8SkipWsPtrFast_bounds pEnd mem hsz hend p0 p hge hp).2
          hgt) hend)
      let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP pF hsP
      let r2 := scanFrameSetOptLin sz hlim r1.1 r1.2 desc.sC? cF hOkC
      .ok desc.eofOff r2.1 mem
    else
      let r1 := frameSetSzHi sz hlim hi hhiSz desc.sP pF hsP
      let r2 := scanFrameSetOptLin sz hlim r1.1 r1.2 desc.sC? 0 hOkC
      .ok desc.eofOff r2.1 mem) =
    scanU8SkipWsRotCoreLin desc pEnd mem hsz hend sz hlim hsP hOkC hi hhiSz p lastC := by
  have hUnf : scanU8SkipWsPtrFast pEnd mem hsz hend p =
      (if hlt : p < pEnd then
        if isAsciiWs (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend)) then
          scanU8SkipWsPtrFast pEnd mem hsz hend (p + 1)
        else p
      else p) := by conv => lhs; rw [scanU8SkipWsPtrFast]
  dsimp only; rw [scanU8SkipWsRotCoreLin]
  by_cases hlt : p < pEnd
  · rw [dite_eq_left hlt] at hUnf ⊢
    by_cases hws : isAsciiWs (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend)) = true
    · rw [ite_eq_left hws] at hUnf ⊢
      have hrec := scanU8SkipWsRotPtrFast_spec desc pEnd mem hsz hend sz hlim hsP hOkC hi hhiSz
        p0 (p + 1) (ld1 mem p.toUSize (scanU8_ptr_lt hsz hlt hend))
        (scan_u64_le_add1 hge hlt) (fun _ => scan_u64_add1_le hlt)
        (fun heq => False.elim (scan_u64_add1_ne_le hge hlt heq))
        (fun _ => by simp only [scan_u64_add1_sub1 hlt])
      dsimp only at hrec; simp only [hUnf]; exact hrec
    · rw [ite_eq_right hws] at hUnf ⊢; simp only [hUnf, hlt, ↓reduceDIte]
  · rw [dite_eq_right hlt] at hUnf ⊢; simp only [hUnf, hlt, ↓reduceDIte]
    by_cases hgt : p0 < p
    · rw [dite_eq_left hgt, hprev hgt]
    · rw [dite_eq_right hgt, h0 (scan_u64_eq_of_le_not_lt hge hgt).symm]
termination_by pEnd.toNat - p.toNat
decreasing_by exact scan_dec_lt hlt
@[inline] def execScanU8WsRotHiCPS {α : Type} (desc : @& ScanU8WsDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execScanU8WsRotHiLin desc hi mem hhi = .ok ex hi' mem') →
        α)
    (kFail : (hi' mem' : ByteArray) →
      execScanU8WsRotHiLin desc hi mem hhi = .fallback hi' mem' → α) : α :=
  withScanSlotU hi hhi desc.sP
    (fun h => kFail hi mem (by unfold execScanU8WsRotHiLin; exact dite_eq_right h))
    fun p0 hsP hp0 =>
  withScanSlotU hi hhi desc.sEnd
    (fun h => kFail hi mem (by
      unfold execScanU8WsRotHiLin; rw [dite_eq_left hsP, dite_eq_right h]))
    fun pEnd hsEnd hpEnd =>
  if hOkCU : scanOptSlotOkU desc.sC? hi.usize then
    let hOkC := (scanOptSlotOkU_iff hhi).mp hOkCU
    if hchk : checkScanU8WsRotBounds p0 pEnd mem then
      let hsz := scan_u8WsRot_bounds_hsz hchk
      let hend := scan_u8WsRot_bounds_end hchk
      let pF := scanU8SkipWsPtrFast pEnd mem hsz hend p0
      have hSpec := scanU8SkipWsRotPtrFast_spec desc pEnd mem hsz hend hi.size hhi hsP hOkC hi rfl
        p0 p0 0 (UInt64.le_refl p0) (fun h => absurd h (Nat.lt_irrefl _)) (fun _ => rfl)
        (fun h => absurd h (Nat.lt_irrefl _))
      have hCore : execScanU8WsRotHiLin desc hi mem hhi =
          scanU8SkipWsRotCoreLin desc pEnd mem hsz hend hi.size hhi hsP hOkC hi rfl p0 0 := by
        unfold execScanU8WsRotHiLin
        rw [dite_eq_left hsP, dite_eq_left hsEnd, dite_eq_left hOkC]
        dsimp only; rw [← hp0, ← hpEnd, dite_eq_left hchk]
      if hlt : pF < pEnd then
        let c := ld1 mem pF.toUSize (scanU8_ptr_lt hsz hlt hend)
        let r1 := frameSetSzHi hi.size hhi hi rfl desc.sP pF hsP
        let r2 := scanFrameSetOptLin hi.size hhi r1.1 r1.2 desc.sC? c hOkC
        kOk (USize.ofNat desc.nonWsOff) r2.1 mem ⟨desc.nonWsOff, rfl, by
          rw [hCore, ← hSpec]; exact dite_eq_left hlt⟩
      else if hgt : p0 < pF then
        let cF := ld1 mem (pF - 1).toUSize
          (scanU8_prev_ptr_lt hsz hgt
            ((scanU8SkipWsPtrFast_bounds pEnd mem hsz hend p0 p0 (UInt64.le_refl p0)
              (fun h => absurd h (Nat.lt_irrefl _))).2 hgt) hend)
        let r1 := frameSetSzHi hi.size hhi hi rfl desc.sP pF hsP
        let r2 := scanFrameSetOptLin hi.size hhi r1.1 r1.2 desc.sC? cF hOkC
        kOk (USize.ofNat desc.eofOff) r2.1 mem ⟨desc.eofOff, rfl, by
          rw [hCore, ← hSpec, dite_eq_right hlt]; exact dite_eq_left hgt⟩
      else
        let r1 := frameSetSzHi hi.size hhi hi rfl desc.sP pF hsP
        let r2 := scanFrameSetOptLin hi.size hhi r1.1 r1.2 desc.sC? 0 hOkC
        kOk (USize.ofNat desc.eofOff) r2.1 mem ⟨desc.eofOff, rfl, by
          rw [hCore, ← hSpec, dite_eq_right hlt]; exact dite_eq_right hgt⟩
    else kFail hi mem (by
      unfold execScanU8WsRotHiLin
      rw [dite_eq_left hsP, dite_eq_left hsEnd, dite_eq_left hOkC]
      dsimp only; rw [← hp0, ← hpEnd, dite_eq_right hchk])
  else kFail hi mem (by
    have hn : ¬ scanOptSlotOk desc.sC? hi.size = true :=
      fun h => hOkCU ((scanOptSlotOkU_iff hhi).mpr h)
    unfold execScanU8WsRotHiLin; rw [dite_eq_left hsP, dite_eq_left hsEnd, dite_eq_right hn])

/-- Non-CPS zero-allocation `scanU32OrEq` tail loop returning a single `Bool`. -/
def scanU32OrEqFoundFast (base target lim : UInt64) (mem : @& ByteArray)
    (hsz : mem.size < USize.size) (hfit : base.toNat + lim.toNat * 4 ≤ mem.size)
    (i : UInt64) : Bool :=
  if hlt : i < lim then
    let v := ld4 mem (scanU32Addr base i).toUSize (scanRange4_addr_ok hfit hsz hlt) hsz
    if v == target then true
    else scanU32OrEqFoundFast base target lim mem hsz hfit (i + 1)
  else false
termination_by lim.toNat - i.toNat
decreasing_by exact scan_dec_lt hlt
public theorem scanU32OrEqFoundFast_spec (base target lim : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hfit : base.toNat + lim.toNat * 4 ≤ mem.size)
    (i acc : UInt64) (hle : i ≤ lim) :
    scanU32OrEqCore base target lim mem hsz hfit i acc =
      (lim, if scanU32OrEqFoundFast base target lim mem hsz hfit i then acc ||| 1 else acc) := by
  rw [scanU32OrEqCore_eq_unfold, scanU32OrEqFoundFast]
  by_cases hlt : i < lim
  · rw [dite_eq_left hlt, dite_eq_left hlt]
    by_cases hv : (ld4 mem (scanU32Addr base i).toUSize
        (scanRange4_addr_ok hfit hsz hlt) hsz == target) = true
    · rw [ite_eq_left hv, ite_eq_left hv, ite_eq_left rfl]
    · rw [ite_eq_right hv, ite_eq_right hv]
      exact scanU32OrEqFoundFast_spec base target lim mem hsz hfit (i + 1) acc
        (scan_u64_add1_le hlt)
  · rw [dite_eq_right hlt, dite_eq_right hlt, ite_eq_right Bool.false_ne_true,
      scan_u64_eq_of_le_not_lt hle hlt]
termination_by lim.toNat - i.toNat
decreasing_by exact scan_dec_lt hlt
@[inline] def execScanU32OrEqHiCPS {α : Type} (desc : @& ScanU32OrEqDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execScanU32OrEqHiLin desc hi mem hhi = .ok ex hi' mem') →
        α)
    (kFail : (hi' mem' : ByteArray) →
      execScanU32OrEqHiLin desc hi mem hhi = .fallback hi' mem' → α) : α :=
  withScanSlotU hi hhi desc.sIdx
    (fun h => kFail hi mem (by unfold execScanU32OrEqHiLin; exact dite_eq_right h))
    fun i0 hsIdx hi0 =>
  withScanSlotU hi hhi desc.sLim
    (fun h => kFail hi mem (by
      unfold execScanU32OrEqHiLin; rw [dite_eq_left hsIdx, dite_eq_right h]))
    fun lim hsLim hlim =>
  withScanSlotU hi hhi desc.sBase
    (fun h => kFail hi mem (by
      unfold execScanU32OrEqHiLin; rw [dite_eq_left hsIdx, dite_eq_left hsLim, dite_eq_right h]))
    fun base hsBase hbase =>
  withScanSlotU hi hhi desc.sTarget
    (fun h => kFail hi mem (by
      unfold execScanU32OrEqHiLin
      rw [dite_eq_left hsIdx, dite_eq_left hsLim, dite_eq_left hsBase, dite_eq_right h]))
    fun target hsTgt htgt =>
  withScanSlotU hi hhi desc.sAcc
    (fun h => kFail hi mem (by
      unfold execScanU32OrEqHiLin
      rw [dite_eq_left hsIdx, dite_eq_left hsLim, dite_eq_left hsBase, dite_eq_left hsTgt,
        dite_eq_right h]))
    fun acc0 hsAcc hacc =>
  have hOrLin : execScanU32OrEqHiLin desc hi mem hhi =
      match scanU32OrEq desc.idx32 i0 lim base target acc0 mem with
      | none => .fallback hi mem
      | some (iFinal, accFinal) =>
        let r1 := frameSetSzHi hi.size hhi hi rfl desc.sIdx iFinal hsIdx
        let r2 := frameSetSzHi hi.size hhi r1.1 r1.2 desc.sAcc accFinal hsAcc
        .ok desc.exitOff r2.1 mem := by
    subst hi0; subst hlim; subst hbase; subst htgt; subst hacc
    unfold execScanU32OrEqHiLin
    rw [dite_eq_left hsIdx, dite_eq_left hsLim, dite_eq_left hsBase, dite_eq_left hsTgt,
      dite_eq_left hsAcc]
  if hchk : checkScanU32OrEqBounds desc.idx32 i0 lim base mem then
    let hsz := scan_u32OrEq_bounds_hsz hchk
    let hparts := scan_u32OrEq_bounds_parts hchk
    let v0 := ld4 mem (scanU32Addr base i0).toUSize (scanAddr4OkU64_lt hsz hparts.2.1) hsz
    let acc1 := if v0 == target then acc0 ||| 1 else acc0
    let i1 := i0 + 1
    let finishOr (iF accF : UInt64)
        (hres : scanU32OrEq desc.idx32 i0 lim base target acc0 mem = some (iF, accF)) : α :=
      let r1 := frameSetSzHi hi.size hhi hi rfl desc.sIdx iF hsIdx
      let r2 := frameSetSzHi hi.size hhi r1.1 r1.2 desc.sAcc accF hsAcc
      kOk (USize.ofNat desc.exitOff) r2.1 mem ⟨desc.exitOff, rfl, by rw [hOrLin, hres]⟩
    if hlt : i1 < lim then
      if hhit : (acc1 &&& 1) != 0 then
        finishOr lim acc1 (by
          unfold scanU32OrEq; rw [dite_eq_left hchk, dite_eq_left hlt]; exact ite_eq_left hhit)
      else
        let hfit := scanRange4OkU64_fit hsz hlt hparts.2.2
        let found := scanU32OrEqFoundFast base target lim mem hsz hfit i1
        let accF := if found then acc1 ||| 1 else acc1
        finishOr lim accF (by
          unfold scanU32OrEq
          rw [dite_eq_left hchk, dite_eq_left hlt, ite_eq_right hhit]
          exact congrArg some (scanU32OrEqFoundFast_spec base target lim mem hsz hfit i1 acc1
            (UInt64.le_of_lt hlt)))
    else
      finishOr i1 acc1 (by
        unfold scanU32OrEq; rw [dite_eq_left hchk, dite_eq_right hlt])
  else kFail hi mem (by
    rw [hOrLin]
    have hn : scanU32OrEq desc.idx32 i0 lim base target acc0 mem = none := by
      unfold scanU32OrEq; exact dite_eq_right_of_eq_false (eq_false hchk)
    rw [hn])

/-- Non-CPS zero-allocation `scanU32ShlEq` tail loop returning a single unboxed `UInt64` `iF`. -/
def scanU32ShlEqIdxFast (base target maskSh lim : UInt64) (sh : UInt8)
    (mem : @& ByteArray) (hsz : mem.size < USize.size)
    (hfit : base.toNat + lim.toNat * 4 ≤ mem.size) (i : UInt64) : UInt64 :=
  if hlt : i < lim then
    let v := ld4 mem (scanU32Addr base i).toUSize (scanRange4_addr_ok hfit hsz hlt) hsz
    if ((v <<< sh.toUInt64) &&& maskSh) == target then i
    else scanU32ShlEqIdxFast base target maskSh lim sh mem hsz hfit (i + 1)
  else i
termination_by lim.toNat - i.toNat
decreasing_by exact scan_dec_lt hlt
public theorem scanU32ShlEqIdxFast_spec (base target maskSh lim : UInt64) (sh : UInt8)
    (mem : ByteArray) (hsz : mem.size < USize.size)
    (hfit : base.toNat + lim.toNat * 4 ≤ mem.size) (i : UInt64) :
    let iF := scanU32ShlEqIdxFast base target maskSh lim sh mem hsz hfit i
    scanU32ShlEqCore base target maskSh lim sh mem hsz hfit i = (decide (iF < lim), iF) := by
  dsimp only; rw [scanU32ShlEqCore_eq_unfold, scanU32ShlEqIdxFast]
  by_cases hlt : i < lim
  · rw [dite_eq_left hlt, dite_eq_left hlt]
    by_cases hw : (((ld4 mem (scanU32Addr base i).toUSize
        (scanRange4_addr_ok hfit hsz hlt) hsz <<< sh.toUInt64) &&& maskSh) == target) = true
    · rw [ite_eq_left hw, ite_eq_left hw, decide_eq_true hlt]
    · rw [ite_eq_right hw, ite_eq_right hw]
      exact scanU32ShlEqIdxFast_spec base target maskSh lim sh mem hsz hfit (i + 1)
  · rw [dite_eq_right hlt, dite_eq_right hlt, decide_eq_false hlt]
termination_by lim.toNat - i.toNat
decreasing_by exact scan_dec_lt hlt

/-- Fast specialized `u32` equality scan (`sh = 0, maskSh = 0xffffffff`): zero shift/mask. -/
def scanU32EqIdxFast (base target lim : UInt64) (mem : @& ByteArray)
    (hsz : mem.size < USize.size) (hfit : base.toNat + lim.toNat * 4 ≤ mem.size)
    (i : UInt64) : UInt64 :=
  if hlt : i < lim then
    let v := ld4 mem (scanU32Addr base i).toUSize (scanRange4_addr_ok hfit hsz hlt) hsz
    if v == target then i
    else scanU32EqIdxFast base target lim mem hsz hfit (i + 1)
  else i
termination_by lim.toNat - i.toNat
decreasing_by exact scan_dec_lt hlt
private theorem scan_ld4_shl0_u32 {mem : ByteArray} {off : USize}
    (h : off.toNat + 3 < mem.size) (hsz : mem.size < USize.size) :
    (ld4 mem off h hsz <<< (0 : UInt8).toUInt64) &&& 0xffffffff = ld4 mem off h hsz := by
  have hlt32 : (ld4 mem off h hsz).toNat < 2 ^ 32 := by unfold ld4; exact UInt32.toNat_lt _
  apply UInt64.toNat.inj
  rw [UInt64.toNat_and, UInt64.toNat_shiftLeft]
  change (((ld4 mem off h hsz).toNat <<< 0) % 2 ^ 64) &&& (2 ^ 32 - 1) = (ld4 mem off h hsz).toNat
  rw [Nat.shiftLeft_zero, Nat.mod_eq_of_lt (Nat.lt_trans hlt32 (by decide)),
    Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hlt32]
private theorem scanU32EqIdxFast_eq (base target lim : UInt64) (mem : ByteArray)
    (hsz : mem.size < USize.size) (hfit : base.toNat + lim.toNat * 4 ≤ mem.size)
    (i : UInt64) :
    scanU32EqIdxFast base target lim mem hsz hfit i =
      scanU32ShlEqIdxFast base target 0xffffffff lim 0 mem hsz hfit i := by
  rw [scanU32EqIdxFast, scanU32ShlEqIdxFast]
  by_cases hlt : i < lim
  · rw [dite_eq_left hlt, dite_eq_left hlt]; dsimp only; rw [scan_ld4_shl0_u32]
    by_cases hv : (ld4 mem (scanU32Addr base i).toUSize
        (scanRange4_addr_ok hfit hsz hlt) hsz == target) = true
    · rw [ite_eq_left hv, ite_eq_left hv]
    · rw [ite_eq_right hv, ite_eq_right hv]
      exact scanU32EqIdxFast_eq base target lim mem hsz hfit (i + 1)
  · rw [dite_eq_right hlt, dite_eq_right hlt]
termination_by lim.toNat - i.toNat
decreasing_by exact scan_dec_lt hlt
@[inline] def execScanU32ShlEqHiCPS {α : Type} (desc : @& ScanU32ShlEqDesc) (hi mem : ByteArray)
    (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execScanU32ShlEqHiLin desc hi mem hhi = .ok ex hi' mem') →
        α)
    (kFail : (hi' mem' : ByteArray) →
      execScanU32ShlEqHiLin desc hi mem hhi = .fallback hi' mem' → α) : α :=
  withScanSlotU hi hhi desc.sIdx
    (fun h => kFail hi mem (by unfold execScanU32ShlEqHiLin; exact dite_eq_right h))
    fun i0 hsIdx hi0 =>
  withScanSlotU hi hhi desc.sLim
    (fun h => kFail hi mem (by
      unfold execScanU32ShlEqHiLin; rw [dite_eq_left hsIdx, dite_eq_right h]))
    fun lim hsLim hlim =>
  withScanSlotU hi hhi desc.sBase
    (fun h => kFail hi mem (by
      unfold execScanU32ShlEqHiLin; rw [dite_eq_left hsIdx, dite_eq_left hsLim, dite_eq_right h]))
    fun base hsBase hbase =>
  withScanSlotU hi hhi desc.sTarget
    (fun h => kFail hi mem (by
      unfold execScanU32ShlEqHiLin
      rw [dite_eq_left hsIdx, dite_eq_left hsLim, dite_eq_left hsBase, dite_eq_right h]))
    fun target hsTgt htgt =>
  have hShlLin : execScanU32ShlEqHiLin desc hi mem hhi =
      match execScanU32ShlEqStep desc hi mem hhi hsIdx i0 lim base target with
      | none => .fallback hi mem
      | some (found, hi1) => .ok (if found then desc.foundOff else desc.exitOff) hi1 mem := by
    subst hi0; subst hlim; subst hbase; subst htgt
    unfold execScanU32ShlEqHiLin
    rw [dite_eq_left hsIdx, dite_eq_left hsLim, dite_eq_left hsBase, dite_eq_left hsTgt]
  if hand : desc.isAndNz then
    let sVal := desc.andNzValSlot
    if hsValU : scanSlotByteOkU hi.usize sVal then
      let hsVal := (scanSlotByteOkU_iff hhi desc.andNzValSlot).mp hsValU
      if hchk : checkScanU32AndNzBounds desc.idx32 desc.andNzStride i0 lim base mem then
        let hsz := scan_u32AndNz_bounds_hsz hchk
        let hparts := scan_u32AndNz_bounds_parts hchk
        let hsw := scanStrideNoWrapB_bounds hparts.1
        let finishAnd (found : Bool) (iF vF : UInt64)
            (hres : scanU32AndNz desc.idx32 desc.andNzStride desc.andNzMask i0 lim base mem =
              some (found, iF, vF)) : α :=
          let r1 := frameSetSzHi hi.size hhi hi rfl desc.sIdx iF hsIdx
          let hi1 := if found then (frameSetSzHi hi.size hhi r1.1 r1.2 sVal vF hsVal).1 else r1.1
          let ex := if found then desc.foundOff else desc.exitOff
          kOk (USize.ofNat ex) hi1 mem ⟨ex, rfl, by
            rw [hShlLin]; unfold execScanU32ShlEqStep
            rw [ite_eq_left hand, dite_eq_left hsVal, hres]; cases found <;> rfl⟩
        let v0 := ld4 mem (scanU32Addr base i0).toUSize (scanAddr4OkU64_lt hsz hparts.2.1) hsz
        if hv0 : (v0 &&& desc.andNzMask) != 0 then
          finishAnd true i0 v0 (by
            unfold scanU32AndNz; rw [dite_eq_left hchk]; exact ite_eq_left hv0)
        else
          let i1 := i0 + desc.andNzStride
          if hlt1 : i1 < lim then
            let hfit := scanRange4OkU64_fit hsz hlt1 hparts.2.2
            let iF := scanU32AndNzIdxFast base desc.andNzMask desc.andNzStride lim
              hsw.1 hsw.2.2.2.1 mem hsz hfit i1
            if hltF : iF < lim then
              let vF := ld4 mem (scanU32Addr base iF).toUSize
                (scanRange4_addr_ok hfit hsz hltF) hsz
              finishAnd true iF vF (by
                unfold scanU32AndNz
                rw [dite_eq_left hchk, ite_eq_right hv0, dite_eq_left hlt1, dite_eq_left hltF])
            else
              finishAnd false iF 0 (by
                unfold scanU32AndNz
                rw [dite_eq_left hchk, ite_eq_right hv0, dite_eq_left hlt1, dite_eq_right hltF])
          else
            finishAnd false i1 0 (by
              unfold scanU32AndNz
              rw [dite_eq_left hchk, ite_eq_right hv0, dite_eq_right hlt1])
      else kFail hi mem (by
        rw [hShlLin]; unfold execScanU32ShlEqStep; rw [ite_eq_left hand, dite_eq_left hsVal]
        have hn : scanU32AndNz desc.idx32 desc.andNzStride desc.andNzMask i0 lim base mem =
            none := by unfold scanU32AndNz; exact dite_eq_right_of_eq_false (eq_false hchk)
        rw [hn])
    else kFail hi mem (by
      have hnVal : ¬ desc.andNzValSlot.toNat * 8 + 7 < hi.size :=
        fun h => hsValU ((scanSlotByteOkU_iff hhi desc.andNzValSlot).mpr h)
      rw [hShlLin]; unfold execScanU32ShlEqStep; rw [ite_eq_left hand, dite_eq_right hnVal])
  else if hne : desc.isNeSent then
    if hnw0 : i0 < 0xffffffffffffffff then
      let i1 := i0 + 1
      if hchk : checkScanU32ShlEqBounds false false i1 lim base mem then
        let hsz := scan_u32ShlEq_bounds_hsz hchk
        let finishNe (found : Bool) (iF : UInt64)
            (hres : scanU32ShlEq false false 0 0xffffffff i1 lim base desc.maskSh mem =
              some (found, iF)) : α :=
          let hi1 := Frame.set hi desc.sIdx iF hsIdx hhi
          let ex := if found then desc.foundOff else desc.exitOff
          kOk (USize.ofNat ex) hi1 mem ⟨ex, rfl, by
            rw [hShlLin]; unfold execScanU32ShlEqStep
            rw [ite_eq_right hand, ite_eq_left hne, ite_eq_left hnw0, hres]⟩
        if hlt : i1 < lim then
          let hfit := scanRange4OkU64_fit hsz hlt (scan_u32ShlEq_nonrot_ok hchk hlt)
          let iF := scanU32EqIdxFast base desc.maskSh lim mem hsz hfit i1
          have hiFEq : iF = scanU32ShlEqIdxFast base desc.maskSh 0xffffffff lim 0
              mem hsz hfit i1 := scanU32EqIdxFast_eq ..
          finishNe (decide (iF < lim)) iF (by
            unfold scanU32ShlEq
            rw [dite_eq_left hchk, dite_eq_right Bool.false_ne_true, dite_eq_left hlt, hiFEq]
            exact congrArg some (scanU32ShlEqIdxFast_spec base desc.maskSh 0xffffffff lim 0
              mem hsz hfit i1))
        else
          finishNe false i1 (by
            unfold scanU32ShlEq
            rw [dite_eq_left hchk, dite_eq_right Bool.false_ne_true, dite_eq_right hlt])
      else kFail hi mem (by
        rw [hShlLin]; unfold execScanU32ShlEqStep
        rw [ite_eq_right hand, ite_eq_left hne, ite_eq_left hnw0]
        have hn : scanU32ShlEq false false 0 0xffffffff i1 lim base desc.maskSh mem = none := by
          unfold scanU32ShlEq; exact dite_eq_right_of_eq_false (eq_false hchk)
        rw [hn])
    else kFail hi mem (by
      rw [hShlLin]; unfold execScanU32ShlEqStep
      rw [ite_eq_right hand, ite_eq_left hne, ite_eq_right hnw0])
  else
  if hchk : checkScanU32ShlEqBounds desc.idx32 desc.isRotated i0 lim base mem then
    let hsz := scan_u32ShlEq_bounds_hsz hchk
    let finishShl (found : Bool) (iF : UInt64)
        (hres : scanU32ShlEq desc.idx32 desc.isRotated desc.sh desc.maskSh i0 lim base target mem =
          some (found, iF)) : α :=
      let iOut := if found && desc.postInc then iF + 1 else iF
      let hi1 := Frame.set hi desc.sIdx iOut hsIdx hhi
      let ex := if found then desc.foundOff else desc.exitOff
      kOk (USize.ofNat ex) hi1 mem ⟨ex, rfl, by
        rw [hShlLin]; unfold execScanU32ShlEqStep
        rw [ite_eq_right hand, ite_eq_right hne, hres]⟩
    if hrot : desc.isRotated then
      let hparts := scan_u32ShlEq_rot_parts (hrot ▸ hchk)
      let v0 := ld4 mem (scanU32Addr base i0).toUSize (scanAddr4OkU64_lt hsz hparts.2.1) hsz
      let w0 := (v0 <<< desc.sh.toUInt64) &&& desc.maskSh
      if hw0 : w0 == target then
        finishShl true i0 (by
          unfold scanU32ShlEq; rw [dite_eq_left hchk, dite_eq_left hrot]; exact ite_eq_left hw0)
      else
        let i1 := i0 + 1
        if hlt : i1 < lim then
          let hfit := scanRange4OkU64_fit hsz hlt hparts.2.2
          let iF := if desc.sh == 0 && desc.maskSh == 0xffffffff then
              scanU32EqIdxFast base target lim mem hsz hfit i1
            else
              scanU32ShlEqIdxFast base target desc.maskSh lim desc.sh mem hsz hfit i1
          have hiFEq : iF = scanU32ShlEqIdxFast base target desc.maskSh lim desc.sh
              mem hsz hfit i1 := by
            dsimp only [iF]
            by_cases hEq : (desc.sh == 0 && desc.maskSh == 0xffffffff) = true
            · rw [ite_eq_left hEq]
              obtain ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp hEq
              rw [beq_iff_eq.mp h1, beq_iff_eq.mp h2]; exact scanU32EqIdxFast_eq ..
            · rw [ite_eq_right hEq]
          finishShl (decide (iF < lim)) iF (by
            unfold scanU32ShlEq
            rw [dite_eq_left hchk, dite_eq_left hrot, ite_eq_right hw0, dite_eq_left hlt, hiFEq]
            exact congrArg some (scanU32ShlEqIdxFast_spec base target desc.maskSh lim desc.sh
              mem hsz hfit i1))
        else
          finishShl false i1 (by
            unfold scanU32ShlEq
            rw [dite_eq_left hchk, dite_eq_left hrot, ite_eq_right hw0, dite_eq_right hlt])
    else
      if hlt : i0 < lim then
        let hfit := scanRange4OkU64_fit hsz hlt
          (scan_u32ShlEq_nonrot_ok (Bool.eq_false_iff.mpr hrot ▸ hchk) hlt)
        let iF := scanU32ShlEqIdxFast base target desc.maskSh lim desc.sh mem hsz hfit i0
        finishShl (decide (iF < lim)) iF (by
          unfold scanU32ShlEq
          rw [dite_eq_left hchk, dite_eq_right hrot, dite_eq_left hlt]
          exact congrArg some (scanU32ShlEqIdxFast_spec base target desc.maskSh lim desc.sh
            mem hsz hfit i0))
      else
        finishShl false i0 (by
          unfold scanU32ShlEq; rw [dite_eq_left hchk, dite_eq_right hrot, dite_eq_right hlt])
  else kFail hi mem (by
    rw [hShlLin]; unfold execScanU32ShlEqStep; rw [ite_eq_right hand, ite_eq_right hne]
    have hn : scanU32ShlEq desc.idx32 desc.isRotated desc.sh desc.maskSh i0 lim base target mem =
        none := by unfold scanU32ShlEq; exact dite_eq_right_of_eq_false (eq_false hchk)
    rw [hn])

/-- Zero-allocation, pure-`USize` CPS flat-`ByteArray` executor for `ScanKernelDesc` (`subop = 2`).
Inlines into 6-arg `stepPackLimbStdK` and delegates loops to non-CPS single-return helpers
(`0` heap allocations, `O(1)` stack depth). -/
@[inline] def execScanKernelHiCPS {α : Type} (desc : @& ScanKernelDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execScanKernelHiLin desc hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) →
      execScanKernelHiLin desc hi mem hhi = .fallback hi' mem' → α) : α :=
  match desc with
  | .u64AndNz d => execScanU64HiCPS d hi mem hhi kOk kFail
  | .u8Ws d => execScanU8WsHiCPS d hi mem hhi kOk kFail
  | .u8Dec d => execScanU8DecHiCPS d hi mem hhi kOk kFail
  | .u8WsRot d => execScanU8WsRotHiCPS d hi mem hhi kOk kFail
  | .u32OrEq d => execScanU32OrEqHiCPS d hi mem hhi kOk kFail
  | .u32ShlEq d => execScanU32ShlEqHiCPS d hi mem hhi kOk kFail
public theorem execScanKernelHiCPS_eq {α : Type} (desc : ScanKernelDesc)
    (hi mem : ByteArray) (hhi : hi.size < USize.size)
    (kOk : (exitOffU : USize) → (hi' mem' : ByteArray) →
      (∃ ex, exitOffU = USize.ofNat ex ∧ execScanKernelHiLin desc hi mem hhi = .ok ex hi' mem') → α)
    (kFail : (hi' mem' : ByteArray) →
      execScanKernelHiLin desc hi mem hhi = .fallback hi' mem' → α) :
    execScanKernelHiCPS desc hi mem hhi kOk kFail =
      scanLinOutDispatch (execScanKernelHiLin desc hi mem hhi) kOk kFail := by
  have hOk := fun {exitOffU hi' mem'} h =>
    scanLinOutDispatch_okEx kOk kFail (exitOffU := exitOffU) (hi' := hi') (mem' := mem') h
  have hFl := fun {hi' mem'} h =>
    scanLinOutDispatch_fallback kOk kFail (hi' := hi') (mem' := mem') h
  cases desc with
  | u64AndNz d =>
    unfold execScanKernelHiCPS execScanU64HiCPS
    exact withScanSlotU_eq (fun _ => hFl _) fun _ _ _ =>
      withScanSlotU_eq (fun _ => hFl _) fun _ _ _ =>
      withScanSlotU_eq (fun _ => hFl _) fun _ _ _ =>
      withScanSlotU_eq (fun _ => hFl _) fun _ _ _ =>
      scan_dite_eq (fun _ =>
        scan_dite_eq (fun _ =>
          scan_dite_eq (fun _ => hOk _) fun _ =>
          scan_dite_eq (fun _ =>
            scan_dite_eq (fun _ => hOk _) (fun _ => hOk _))
            (fun _ => hOk _))
          (fun _ => hFl _))
        (fun _ => hFl _)
  | u8Ws d =>
    unfold execScanKernelHiCPS execScanU8WsHiCPS
    exact withScanSlotU_eq (fun _ => hFl _) fun _ _ _ =>
      withScanSlotU_eq (fun _ => hFl _) fun _ _ _ =>
      scan_dite_eq (fun _ =>
        scan_dite_eq (fun _ =>
          scan_dite_eq (fun _ =>
            scan_dite_eq (fun _ => hOk _) fun _ =>
            scan_dite_eq (fun _ => hOk _) (fun _ => hOk _))
            (fun _ => hFl _))
          (fun _ => hFl _))
        (fun _ => hFl _)
  | u8Dec d =>
    unfold execScanKernelHiCPS execScanU8DecHiCPS
    exact withScanSlotU_eq (fun _ => hFl _) fun _ _ _ =>
      withScanSlotU_eq (fun _ => hFl _) fun _ _ _ =>
      withScanSlotU_eq (fun _ => hFl _) fun _ _ _ =>
      withScanSlotU_eq (fun _ => hFl _) fun _ _ _ =>
      withScanSlotU_eq (fun _ => hFl _) fun _ _ _ =>
      scan_dite_eq (fun _ =>
        scan_dite_eq (fun _ => hOk _) fun _ =>
        scan_klo_eq (fun _ _ _ _ => hOk _) (fun _ _ _ => hFl _))
        (fun _ => hFl _)
  | u8WsRot d =>
    unfold execScanKernelHiCPS execScanU8WsRotHiCPS
    exact withScanSlotU_eq (fun _ => hFl _) fun _ _ _ =>
      withScanSlotU_eq (fun _ => hFl _) fun _ _ _ =>
      scan_dite_eq (fun _ =>
        scan_dite_eq (fun _ =>
          scan_dite_eq (fun _ => hOk _) fun _ =>
          scan_dite_eq (fun _ => hOk _) (fun _ => hOk _))
          (fun _ => hFl _))
        (fun _ => hFl _)
  | u32OrEq d =>
    unfold execScanKernelHiCPS execScanU32OrEqHiCPS
    exact withScanSlotU_eq (fun _ => hFl _) fun _ _ _ =>
      withScanSlotU_eq (fun _ => hFl _) fun _ _ _ =>
      withScanSlotU_eq (fun _ => hFl _) fun _ _ _ =>
      withScanSlotU_eq (fun _ => hFl _) fun _ _ _ =>
      withScanSlotU_eq (fun _ => hFl _) fun _ _ _ =>
      scan_dite_eq (fun _ =>
        scan_dite_eq (fun _ =>
          scan_dite_eq (fun _ => hOk _) (fun _ => hOk _))
          (fun _ => hOk _))
        (fun _ => hFl _)
  | u32ShlEq d =>
    unfold execScanKernelHiCPS execScanU32ShlEqHiCPS
    exact withScanSlotU_eq (fun _ => hFl _) fun _ _ _ =>
      withScanSlotU_eq (fun _ => hFl _) fun _ _ _ =>
      withScanSlotU_eq (fun _ => hFl _) fun _ _ _ =>
      withScanSlotU_eq (fun _ => hFl _) fun _ _ _ =>
      scan_dite_eq (fun _ =>
        scan_dite_eq (fun _ =>
          scan_dite_eq (fun _ =>
            scan_dite_eq (fun _ => hOk _) fun _ =>
            scan_dite_eq (fun _ =>
              scan_dite_eq (fun _ => hOk _) (fun _ => hOk _))
              (fun _ => hOk _))
            (fun _ => hFl _))
          (fun _ => hFl _))
        fun _ =>
      scan_dite_eq (fun _ =>
        scan_dite_eq (fun _ =>
          scan_dite_eq (fun _ =>
            scan_dite_eq (fun _ => hOk _) (fun _ => hOk _))
            (fun _ => hFl _))
          (fun _ => hFl _))
        fun _ =>
      scan_dite_eq (fun _ =>
        scan_dite_eq (fun _ =>
          scan_dite_eq (fun _ => hOk _) fun _ =>
          scan_dite_eq (fun _ => hOk _) (fun _ => hOk _))
          fun _ =>
        scan_dite_eq (fun _ => hOk _) (fun _ => hOk _))
        (fun _ => hFl _)

end

end LeanQbe.T.FastInterp
