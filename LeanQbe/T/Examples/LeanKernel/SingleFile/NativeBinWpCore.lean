/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.RodataLemmas
public import LeanQbe.T.Native.RoPortable
public import LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
public import LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
import LeanQbe.T.Logic.FrameCalc
import LeanQbe.T.Logic.FrameCalc.Std.C0
import LeanQbe.T.Logic.FrameCalc.Std.Index64
import LeanQbe.T.Logic.FrameCalc.C0Stepper
import LeanQbe.T.Logic.FrameCalc.WpRoHeadRules
import LeanQbe.T.Logic.FrameCalc.Std.Loop
import LeanQbe.T.Logic.MemLemmas
import LeanQbe.T.Logic.Bytes
import LeanQbe.T.OpsLemmas
import LeanQbe.T.FlatLemmas
import LeanQbe.T.Native.Std3Guard
meta import Lean
meta import LeanQbe.T.Native.Std3Guard
import Kraken.Mem
import Kraken.Separation

/-!
# Parametric Multi-Binary Dispatch Layouts & Helper WPs (`SingleFile/NativeBinWpCore`)

100% architecture-free (`0` ISA imports, `set_option framecalc.check true`, `<= std3`, `0` `sorry`,
`0` `maxHeartbeats`, `#assert_std3`) spatial layouts, `.data.rel.ro` dispatch-table extraction
(`rodataMemAt_extract_nativeBinTable`), and FrameCalc V2.10 WPs for the first `11` functions of
`lkSfNativeBin_fns` (`lk_sf_nb_ro_str_eq_slice` through `lk_sf_nb_check_proof`).
-/

set_option autoImplicit false
set_option framecalc.check true

namespace LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWpCore

open _root_.Std _root_.Std.ExtHashMap LeanQbe.T LeanQbe.T.FC LeanQbe.T.FC.Index64
open LeanQbe.T.Rep LeanQbe.T.Native
open LeanQbe.T.Examples.LeanKernel.Env.AddDeclProofs
open LeanQbe.T.Examples.LeanKernel.TypeChecker.EngineWpState
open LeanQbe.T.Examples.LeanKernel.SingleFile.Kernel
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp
open LeanQbe.T.Examples.LeanKernel.SingleFile.Wp2
open LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinCb
open scoped LeanQbe.T.FC

-- Strict architecture-isolation guard: 0 X64 / Amd64 / Arm64 / AArch64 imports!
#eval show Lean.CoreM Unit from do
  let mods := (← Lean.getEnv).allImportedModuleNames
  let arch := mods.filter fun m =>
    let s := m.toString
    s.startsWith "Kraken.X64" || s.startsWith "LeanQbe.T.Amd64" ||
      s.startsWith "Kraken.AArch64" || s.startsWith "LeanQbe.T.Arm64"
  if !arch.isEmpty then
    throwError "SingleFile.NativeBinWpCore leaked arch imports: {arch.toList}"

public section

/-! ## 1. Spatial Layouts & `.data.rel.ro` Table Extraction -/

/-- Decoded 5-word concrete value of one 40-byte `LkSfNativeBinEntry`. -/
structure NativeBinEntryVal where
  trigPtr : BitVec 64
  trigLen : BitVec 64
  fnPtr   : BitVec 64
  maxWork : BitVec 64
  outLen  : BitVec 64
  deriving DecidableEq

/-- Exact 40-byte spatial layout of one `LkSfNativeBinEntry`. -/
@[expose] def lkSfNativeBinEntryMem (p : BitVec 64) (e : NativeBinEntryVal) : Mem 64 → Prop :=
  cell64 p e.trigPtr ⋆ cell64 (p + 8#64) e.trigLen ⋆ cell64 (p + 16#64) e.fnPtr ⋆
  cell64 (p + 24#64) e.maxWork ⋆ cell64 (p + 32#64) e.outLen

/-- Iterated 40-byte-stride spatial layout of a `.data.rel.ro` dispatch table array. -/
@[expose] def lkSfNativeBinTableMem (tbl : BitVec 64) : List NativeBinEntryVal → Mem 64 → Prop
  | [] => emp
  | e :: es => lkSfNativeBinEntryMem tbl e ⋆ lkSfNativeBinTableMem (tbl + 40#64) es

/-- Exact 56-byte spatial layout of `LkSfNativeBinTrig`. -/
@[expose] def lkSfNativeBinTrigMem (p idx b0N b1N b0L b1L wCap proofE : BitVec 64) :
    Mem 64 → Prop :=
  cell64 p idx ⋆ cell64 (p + 8#64) b0N ⋆ cell64 (p + 16#64) b1N ⋆
  cell64 (p + 24#64) b0L ⋆ cell64 (p + 32#64) b1L ⋆ cell64 (p + 40#64) wCap ⋆
  cell64 (p + 48#64) proofE

/-- Exact 104-byte spatial layout of `LkSfNativeBinCtx`. -/
@[expose] def lkSfNativeBinCtxMem (p tcSt pins nPins tbl nEnt trigBuf singH sbaH zbaH u64H
    mrd fl rsv : BitVec 64) : Mem 64 → Prop :=
  cell64 p tcSt ⋆ cell64 (p + 8#64) pins ⋆ cell64 (p + 16#64) nPins ⋆
  cell64 (p + 24#64) tbl ⋆ cell64 (p + 32#64) nEnt ⋆ cell64 (p + 40#64) trigBuf ⋆
  cell64 (p + 48#64) singH ⋆ cell64 (p + 56#64) sbaH ⋆ cell64 (p + 64#64) zbaH ⋆
  cell64 (p + 72#64) u64H ⋆ cell64 (p + 80#64) mrd ⋆ cell64 (p + 88#64) fl ⋆
  cell64 (p + 96#64) rsv

theorem lkSfNativeBinTableMem_split (tbl : BitVec 64) :
    ∀ (es : List NativeBinEntryVal) (i : Nat) (hi : i < es.length),
      lkSfNativeBinTableMem tbl es =
        (lkSfNativeBinTableMem tbl (es.take i) ⋆
         lkSfNativeBinEntryMem (tbl + BitVec.ofNat 64 (i * 40)) (es[i]'hi) ⋆
         lkSfNativeBinTableMem (tbl + BitVec.ofNat 64 ((i + 1) * 40)) (es.drop (i + 1)))
  | [], _, hi => nomatch hi
  | e :: es, 0, _ => by
    simp only [List.take_zero, List.drop_succ_cons, List.drop_zero, lkSfNativeBinTableMem,
      Nat.zero_mul, Nat.zero_add, Nat.one_mul, List.getElem_cons_zero, BitVec.add_zero, emp_sep]
  | e :: es, i + 1, hi => by
    have hi' : i < es.length := Nat.lt_of_succ_lt_succ hi
    have ih := lkSfNativeBinTableMem_split (tbl + 40#64) es i hi'
    have h1 : (tbl + 40#64) + BitVec.ofNat 64 (i * 40) = tbl + BitVec.ofNat 64 ((i + 1) * 40) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    have h2 : (tbl + 40#64) + BitVec.ofNat 64 ((i + 1) * 40) =
        tbl + BitVec.ofNat 64 ((i + 1 + 1) * 40) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]; congr 2; omega
    simp only [List.take_succ_cons, List.drop_succ_cons, lkSfNativeBinTableMem,
      List.getElem_cons_succ]
    rw [ih, h1, h2]; ac_rfl

private theorem bv_toInt_take {w : Nat} (v : BitVec w) : v.toInt.take w = (v.toNat : Int) := by
  dsimp only [Int.take]
  have hlt : (v.toNat : Int) < (2 : Int) ^ w := by exact_mod_cast v.isLt
  have hnn : (0 : Int) ≤ (v.toNat : Int) := Int.natCast_nonneg _
  rw [BitVec.toInt]
  split
  · exact Int.emod_eq_of_lt hnn hlt
  · have h2 : ((2 ^ w : Nat) : Int) = (2 : Int) ^ w := by simp
    rw [h2, Int.sub_emod, Int.emod_self, Int.sub_zero, Int.emod_emod]
    exact Int.emod_eq_of_lt hnn hlt

private theorem u64ToLeBytes_eq_int_toBytes (v : BitVec 64) :
    u64ToLeBytes v = Int.toBytes 8 v.toInt := by
  have hnat : u64ToLeBytes v = Int.toBytes 8 (v.toNat : Int) := by
    have h255 : ∀ n : Nat, n &&& 0xFF = n % 256 := fun n => Nat.and_two_pow_sub_one_eq_mod n 8
    have hsh : ∀ n k : Nat, n >>> k = n / 2 ^ k := fun n k => Nat.shiftRight_eq_div_pow n k
    have hed : ∀ n : Nat, ((n : Int) / (256 : Int)) = ((n / 256 : Nat) : Int) := fun _ => rfl
    have hdiv : ∀ n k : Nat, n / 2 ^ k / 256 = n / 2 ^ (k + 8) := fun n k => by
      rw [Nat.div_div_eq_div_mul, show (256 : Nat) = 2 ^ 8 from rfl, ← Nat.pow_add]
    simp only [u64ToLeBytes, Int.toBytes, Int.take, h255, hsh, hed]
    have h8 : v.toNat / 256 = v.toNat / 2 ^ 8 := rfl
    rw [h8, hdiv, hdiv, hdiv, hdiv, hdiv, hdiv]
    rfl
  rw [hnat, ← bv_toInt_take v]
  exact Int.toBytes_emod 8 v.toInt

private theorem eq_u64ToLeBytes_at_eq_cell64 (p v : BitVec 64) :
    Eq ((u64ToLeBytes v).At p) = cell64 p v := by
  rw [u64ToLeBytes_eq_int_toBytes]
  change Eq ((Int.toBytes 8 v.toInt).At p) =
    Eq ((Int.toBytes (i64.bytes) ((toBits i64 v).setWidth (8 * i64.bytes)).toInt).At p)
  rfl

private theorem listEvalBytesAt_append {roAddr : RoEnv} {ca : CodeAddrEnv} :
    ∀ (xs ys : List RodataItem),
      RodataItem.listEvalBytesAt roAddr ca (xs ++ ys) =
        (do let a ← RodataItem.listEvalBytesAt roAddr ca xs
            let b ← RodataItem.listEvalBytesAt roAddr ca ys
            pure (a ++ b))
  | [], ys => by
    change RodataItem.listEvalBytesAt roAddr ca ys =
      Option.bind (RodataItem.listEvalBytesAt roAddr ca ys) (fun b => some ([] ++ b))
    cases RodataItem.listEvalBytesAt roAddr ca ys <;> rfl
  | x :: xs, ys => by
    change Option.bind (x.evalBytesAt roAddr ca) (fun a =>
        Option.bind (RodataItem.listEvalBytesAt roAddr ca (xs ++ ys)) (fun b => some (a ++ b))) =
      Option.bind
        (Option.bind (x.evalBytesAt roAddr ca) (fun a =>
          Option.bind (RodataItem.listEvalBytesAt roAddr ca xs) (fun b => some (a ++ b))))
        (fun a => Option.bind (RodataItem.listEvalBytesAt roAddr ca ys) (fun b => some (a ++ b)))
    cases x.evalBytesAt roAddr ca with
    | none => rfl
    | some a =>
      change Option.bind (RodataItem.listEvalBytesAt roAddr ca (xs ++ ys))
            (fun b => some (a ++ b)) =
        Option.bind
          (Option.bind (RodataItem.listEvalBytesAt roAddr ca xs) (fun b => some (a ++ b)))
          (fun ab => Option.bind (RodataItem.listEvalBytesAt roAddr ca ys)
            (fun c => some (ab ++ c)))
      rw [listEvalBytesAt_append xs ys]
      cases RodataItem.listEvalBytesAt roAddr ca xs with
      | none => rfl
      | some b =>
        cases RodataItem.listEvalBytesAt roAddr ca ys with
        | none => rfl
        | some c =>
          change some (a ++ (b ++ c)) = some ((a ++ b) ++ c)
          rw [List.append_assoc]

/-- Relocated 40-byte `RodataItem` chunk for one `NativeBinTableEntry`. -/
@[expose] def nativeBinEntryRodataItems (e : NativeBinTableEntry) : List RodataItem :=
  [ .roPtr e.roNameSym 0
  , .bytes (ByteArray.mk (u64ToLeBytes (BitVec.ofNat 64 e.triggerName.utf8ByteSize)).toArray)
  , .fnPtr e.fnSym
  , .bytes (ByteArray.mk (u64ToLeBytes (BitVec.ofNat 64 e.maxWorkCap)).toArray)
  , .bytes (ByteArray.mk (u64ToLeBytes (BitVec.ofNat 64 e.outLen)).toArray) ]

private theorem evalBytesAt_entryItems {ro : RoState} {e : NativeBinTableEntry} {bs : List UInt8}
    (hev : RodataItem.listEvalBytesAt ro.addr ro.codeAddr (nativeBinEntryRodataItems e) = some bs) :
    ∃ (pTrig pFn : BitVec 64),
      ro.addr e.roNameSym = some pTrig ∧ ro.codeAddr e.fnSym = some pFn ∧
      bs = u64ToLeBytes pTrig ++ u64ToLeBytes (BitVec.ofNat 64 e.triggerName.utf8ByteSize) ++
           u64ToLeBytes pFn ++ u64ToLeBytes (BitVec.ofNat 64 e.maxWorkCap) ++
           u64ToLeBytes (BitVec.ofNat 64 e.outLen) := by
  have hev' :
      Option.bind ((ro.addr e.roNameSym).map fun p => u64ToLeBytes (p + (0 : Int64).toBitVec))
        (fun b0 =>
          Option.bind
            (Option.bind
              (Option.bind ((ro.codeAddr e.fnSym).map u64ToLeBytes)
                (fun b2 => some (b2 ++
                  (u64ToLeBytes (BitVec.ofNat 64 e.maxWorkCap) ++
                    (u64ToLeBytes (BitVec.ofNat 64 e.outLen) ++ [])))))
              (fun r1 => some (u64ToLeBytes (BitVec.ofNat 64 e.triggerName.utf8ByteSize) ++ r1)))
            (fun r0 => some (b0 ++ r0))) = some bs := hev
  cases htr : ro.addr e.roNameSym with
  | none => rw [htr] at hev'; cases hev'
  | some pTrig =>
    rw [htr] at hev'
    cases hfn : ro.codeAddr e.fnSym with
    | none => rw [hfn] at hev'; cases hev'
    | some pFn =>
      rw [hfn] at hev'
      simp only [Option.map_some, Option.bind_some, Option.some.injEq,
        Int64.toBitVec_zero, BitVec.add_zero, List.append_nil] at hev'
      refine ⟨pTrig, pFn, rfl, rfl, ?_⟩
      simpa [List.append_assoc] using hev'.symm

private theorem entryBytes_at_eq_entryMem (p : BitVec 64) (v : NativeBinEntryVal) :
    Eq ((u64ToLeBytes v.trigPtr ++ u64ToLeBytes v.trigLen ++ u64ToLeBytes v.fnPtr ++
         u64ToLeBytes v.maxWork ++ u64ToLeBytes v.outLen).At p) =
      lkSfNativeBinEntryMem p v := by
  have hlen : ∀ w : BitVec 64, (u64ToLeBytes w).length = 8 := fun _ => rfl
  rw [eq_append_At _ _ _ (by simp [hlen])]
  rw [eq_append_At _ _ _ (by simp [hlen])]
  rw [eq_append_At _ _ _ (by simp [hlen])]
  rw [eq_append_At _ _ _ (by simp [hlen])]
  simp only [List.length_append, hlen, eq_u64ToLeBytes_at_eq_cell64]
  unfold lkSfNativeBinEntryMem
  ac_rfl

private theorem evalBytesAt_tableItems (ro : RoState) :
    ∀ (entries : List NativeBinTableEntry) (p : BitVec 64) (bs : List UInt8),
      entries.length * 40 ≤ 2 ^ 64 →
      RodataItem.listEvalBytesAt ro.addr ro.codeAddr
        (entries.flatMap nativeBinEntryRodataItems) = some bs →
      ∃ (vals : List NativeBinEntryVal) (hlen : vals.length = entries.length),
        (∀ i (hi : i < entries.length),
          let e := entries[i]'hi
          let v := vals[i]'(hlen ▸ hi)
          ro.addr e.roNameSym = some v.trigPtr ∧
          v.trigLen = BitVec.ofNat 64 e.triggerName.utf8ByteSize ∧
          ro.codeAddr e.fnSym = some v.fnPtr ∧
          v.maxWork = BitVec.ofNat 64 e.maxWorkCap ∧
          v.outLen = BitVec.ofNat 64 e.outLen) ∧
        Eq (bs.At p) = lkSfNativeBinTableMem p vals
  | [], p, bs, _, hev => by
    change some [] = some bs at hev
    cases hev
    exact ⟨[], rfl, (fun _ hi => nomatch hi), (eq_nil_At p).symm⟩
  | e :: es, p, bs, hfit, hev => by
    simp only [List.flatMap_cons, listEvalBytesAt_append, bind, Option.bind, pure] at hev
    cases h1 : RodataItem.listEvalBytesAt ro.addr ro.codeAddr (nativeBinEntryRodataItems e) with
    | none => rw [h1] at hev; cases hev
    | some bs1 =>
      rw [h1] at hev
      cases h2 : RodataItem.listEvalBytesAt ro.addr ro.codeAddr
          (es.flatMap nativeBinEntryRodataItems) with
      | none => rw [h2] at hev; cases hev
      | some bs2 =>
        rw [h2] at hev; simp only [Option.some.injEq] at hev; subst hev
        obtain ⟨pTrig, pFn, htr, hfn, hbs1⟩ := evalBytesAt_entryItems h1
        have hfit' : es.length * 40 ≤ 2 ^ 64 := by simp at hfit; omega
        obtain ⟨vals', hlen', hall', hmem'⟩ := evalBytesAt_tableItems ro es (p + 40#64) bs2 hfit' h2
        let v0 : NativeBinEntryVal :=
          { trigPtr := pTrig, trigLen := BitVec.ofNat 64 e.triggerName.utf8ByteSize,
            fnPtr := pFn, maxWork := BitVec.ofNat 64 e.maxWorkCap,
            outLen := BitVec.ofNat 64 e.outLen }
        have hbs1Len : bs1.length = 40 := by rw [hbs1]; rfl
        have hbs2Len : bs2.length = es.length * 40 := by
          have h := RodataItem.listEvalBytesAt_length h2
          rw [h]; exact mkNativeBinRodataDefs_tableByteSize es
        refine ⟨v0 :: vals', by simp [hlen'], ?_, ?_⟩
        · intro i hi
          cases i with
          | zero => exact ⟨htr, rfl, hfn, rfl, rfl⟩
          | succ j => exact hall' j (Nat.lt_of_succ_lt_succ hi)
        · rw [eq_append_At p bs1 bs2 (by rw [hbs1Len, hbs2Len]; simp at hfit; omega),
            hbs1Len, hmem', hbs1, entryBytes_at_eq_entryMem p v0]
          rfl

private theorem rodataMemAt_extract_def {roAddr : RoEnv} {ca : CodeAddrEnv} :
    ∀ (ds : List RodataDef) (d : RodataDef), d ∈ ds →
      ∀ {R : Mem 64 → Prop} {m : Mem 64}, (rodataMemAt roAddr ca ds ⋆ R) m →
      ∃ p bs R', roAddr d.name = some p ∧ d.evalBytesAt roAddr ca = some bs ∧
        (Eq (bs.At p) ⋆ R') m
  | [], _, hmem, _, _, _ => nomatch hmem
  | d0 :: ds, d, hmem, R, m, hm => by
    dsimp only [rodataMemAt] at hm
    rcases sep_iff.mp hm with ⟨m1, m2, hu, hd, ⟨p0, bs0, ha0, he0, _, _, _, h12⟩, hR⟩
    have hm' : ((Eq (bs0.At p0) ⋆ rodataMemAt roAddr ca ds) ⋆ R) m :=
      sep_iff.mpr ⟨m1, m2, hu, hd, h12, hR⟩
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact ⟨p0, bs0, rodataMemAt roAddr ca ds ⋆ R, ha0, he0,
        sep_cast hm' (sep_assoc _ _ _)⟩
    · have hm2 : (rodataMemAt roAddr ca ds ⋆ (Eq (bs0.At p0) ⋆ R)) m :=
        by framecalc using hm'
      exact rodataMemAt_extract_def ds d htl hm2

/-- **Relocated `.data.rel.ro` Table Extraction Theorem (`<= std3`):**
From `RoConformsAt (lkSfNativeBinModWithRodata tableSym entries) ro`, extracts the 40B-stride
`lkSfNativeBinTableMem tblPtr vals` in `ro.mem` together with every entry's `.roPtr` UTF-8
trigger-name byte slice in `ro.mem` and `.fnPtr` code address `ro.codeAddr e.fnSym`! -/
theorem rodataMemAt_extract_nativeBinTable {tableSym : Sym} {entries : List NativeBinTableEntry}
    {ro : RoState} (hfit : entries.length * 40 ≤ 2 ^ 64)
    (hconf : RoConformsAt (lkSfNativeBinModWithRodata tableSym entries) ro) :
    ∃ (tblPtr : BitVec 64) (vals : List NativeBinEntryVal) (hlen : vals.length = entries.length)
      (Rtbl : Mem 64 → Prop),
      ro.addr tableSym = some tblPtr ∧
      (lkSfNativeBinTableMem tblPtr vals ⋆ Rtbl) ro.mem ∧
      ∀ i (hi : i < entries.length),
        let e := entries[i]'hi
        let v := vals[i]'(hlen ▸ hi)
        ro.addr e.roNameSym = some v.trigPtr ∧
        v.trigLen = BitVec.ofNat 64 e.triggerName.utf8ByteSize ∧
        ro.codeAddr e.fnSym = some v.fnPtr ∧
        v.maxWork = BitVec.ofNat 64 e.maxWorkCap ∧
        v.outLen = BitVec.ofNat 64 e.outLen ∧
        ∃ Rstr : Mem 64 → Prop,
          (bytes v.trigPtr e.triggerName.toUTF8.data.toList ⋆ Rstr) ro.mem := by
  obtain ⟨_, R0, hm0⟩ := hconf
  let tblDef : RodataDef :=
    { name := tableSym, align := 8, items := entries.flatMap nativeBinEntryRodataItems,
      isGlobal := true }
  have htblMem : tblDef ∈ (lkSfNativeBinModWithRodata tableSym entries).rodata := by
    dsimp only [lkSfNativeBinModWithRodata, mkNativeBinRodataDefs]
    exact List.mem_append_right _ List.mem_cons_self
  obtain ⟨tblPtr, bsTbl, Rtbl, haddrTbl, hevTbl, hmTbl⟩ :=
    rodataMemAt_extract_def _ tblDef htblMem hm0
  obtain ⟨vals, hlen, hall, hEq⟩ := evalBytesAt_tableItems ro entries tblPtr bsTbl hfit hevTbl
  refine ⟨tblPtr, vals, hlen, Rtbl, haddrTbl, ?_, ?_⟩
  · rwa [← hEq]
  · intro i hi
    obtain ⟨h1, h2, h3, h4, h5⟩ := hall i hi
    let e := entries[i]'hi
    let strDef : RodataDef := RodataDef.ofBytes e.roNameSym e.triggerName.toUTF8 1 false
    have hstrMem : strDef ∈ (lkSfNativeBinModWithRodata tableSym entries).rodata := by
      dsimp only [lkSfNativeBinModWithRodata, mkNativeBinRodataDefs]
      exact List.mem_append_left _ (List.mem_map.mpr ⟨e, List.getElem_mem hi, rfl⟩)
    obtain ⟨pS, bsS, Rstr, haddrS, hevS, hmS⟩ := rodataMemAt_extract_def _ strDef hstrMem hm0
    have hpEq : pS = (vals[i]'(hlen ▸ hi)).trigPtr := Option.some.inj (haddrS.symm.trans h1)
    subst hpEq
    have hbsEq : bsS = e.triggerName.toUTF8.data.toList := by
      change some (e.triggerName.toUTF8.data.toList ++ []) = some bsS at hevS
      simp only [List.append_nil, Option.some.injEq] at hevS
      exact hevS.symm
    subst hbsEq
    exact ⟨h1, h2, h3, h4, h5, Rstr, hmS⟩

/-! ## 2. FrameCalc V2.10 WPs for All 16 Functions in `lkSfNativeBin_fns` -/

private theorem eq_singleton_at_eq_cell8 (p : BitVec 64) (b : UInt8) :
    Eq ([b].At p) = cell (t := i8) p b.toBitVec := by
  have hb : Int.toBytes 1 b.toBitVec.toInt = [b] := by
    rw [← Int.toBytes_emod 1 b.toBitVec.toInt, show 8 * 1 = 8 from rfl, bv_toInt_take b.toBitVec]
    simp only [Int.toBytes, Int.take]
    have hmod : (b.toBitVec.toNat : Int) % (2 : Int) ^ 8 = (b.toBitVec.toNat : Int) :=
      Int.emod_eq_of_lt (Int.natCast_nonneg _) (by exact_mod_cast b.toBitVec.isLt)
    rw [hmod]
    change [UInt8.ofNat b.toNat] = [b]
    rw [UInt8.ofNat_toNat]
  funext m0; apply propext
  change (([b].At p) = m0) ↔
    (((Int.toBytes (i8.bytes) ((toBits i8 b.toBitVec).setWidth (8 * i8.bytes)).toInt).At p) = m0)
  have hb' :
      Int.toBytes (i8.bytes) ((toBits i8 b.toBitVec).setWidth (8 * i8.bytes)).toInt = [b] := hb
  rw [hb']

private theorem loadVal_i8_bytes_at {m : Mem 64} {p : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {i : Nat} (hi : i < bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (bytes p bs ⋆ R) m) :
    loadVal m i8 (p + BitVec.ofNat 64 i) = some (bs[i]'hi).toBitVec := by
  have h1 : (bytes p bs ⋆ R) m := hm
  dsimp only [bytes] at h1
  have hsp : Eq (bs.At p) =
      (Eq ((bs.take i).At p) ⋆ Eq ((bs.drop i).At (p + BitVec.ofNat 64 i))) := by
    have h := eq_append_At p (bs.take i) (bs.drop i) (by simp; omega)
    rw [List.take_append_drop, List.length_take_of_le (by omega)] at h
    exact h
  have hdrop : bs.drop i = (bs[i]'hi) :: bs.drop (i + 1) := List.drop_eq_getElem_cons hi
  have hsp2 : Eq ((bs.drop i).At (p + BitVec.ofNat 64 i)) =
      (cell (t := i8) (p + BitVec.ofNat 64 i) (bs[i]'hi).toBitVec ⋆
       Eq ((bs.drop (i + 1)).At (p + BitVec.ofNat 64 i + 1#64))) := by
    rw [hdrop]
    have h := eq_append_At (p + BitVec.ofNat 64 i) [bs[i]'hi] (bs.drop (i + 1)) (by simp; omega)
    simp only [List.singleton_append, List.length_singleton] at h
    rw [h, eq_singleton_at_eq_cell8]
  rw [hsp, hsp2] at h1
  have hcell : (cell (t := i8) (p + BitVec.ofNat 64 i) (bs[i]'hi).toBitVec ⋆
      (Eq ((bs.take i).At p) ⋆ Eq ((bs.drop (i + 1)).At (p + BitVec.ofNat 64 i + 1#64)) ⋆ R)) m :=
    by framecalc using h1
  exact loadVal_cell (by decide) hcell

private theorem loadVal_i64_cell_sep {m : Mem 64} {p v : BitVec 64} {R : Mem 64 → Prop}
    (hm : (cell64 p v ⋆ R) m) : loadVal m i64 p = some v :=
  loadVal_cell64 hm

private theorem roLoad_cell64 {ro : RoState} {m : Mem 64} {p v : BitVec 64} {R : Mem 64 → Prop}
    (hm : (cell64 p v ⋆ R) (roLoadMem ro.mem m)) : loadVal (roLoadMem ro.mem m) i64 p = some v :=
  loadVal_i64_cell_sep hm

private theorem roLoad_bytes_u8 {ro : RoState} {m : Mem 64} {p : BitVec 64} {bs : List UInt8}
    {R : Mem 64 → Prop} {i : Nat} (hi : i < bs.length) (hfit : bs.length ≤ 2 ^ 64)
    (hm : (bytes p bs ⋆ R) (roLoadMem ro.mem m)) :
    loadVal (roLoadMem ro.mem m) i8 (p + BitVec.ofNat 64 i) = some (bs[i]'hi).toBitVec :=
  loadVal_i8_bytes_at hi hfit hm

private theorem wpRoInd_callInd_m_nb {ro : RoState} {Γ : Env} {Ψ : CodeSpecEnv} {rs : List Ty}
    {Q : Post rs} {X : XPost} {f : Arg Val i64} {as bs : List Ty} {xs : Tup (Arg Val) as}
    {k : Tup Val bs → Expr Val Cont rs} {m : Mem 64} {P : Post bs}
    (h : Ψ f.val as bs (vals xs) m P (fun _ _ _ _ => False))
    (hk : ∀ r m', P r m' → wpRoInd ro Γ Ψ Q X (k r) m') :
    wpRoInd ro Γ Ψ Q X (Expr.callInd f xs k) m :=
  ⟨P, fun _ _ _ _ => False, h, hk, fun _ _ _ _ hf => False.elim hf⟩

/-! ### 2.1 `lk_sf_nb_ro_str_eq_slice`, `lk_sf_nb_find_seg_start`, `lk_sf_nb_ro_name_eq_dotted` -/

/-- Exact pure specification of `lk_sf_nb_ro_str_eq_slice`: compares Lean String bytes (incl. NUL)
against raw UTF-8 slice `bs` of length `len`. -/
@[expose] def lkSfNbStrEqSliceSpec (ro : RoState)
    (S_isPtr : Spec [i64] [i32]) (S_tag : Spec [i64] [i32]) :
    Spec [i64, i64, i64] [i32] :=
  fun (sO, ptr, len, ()) m Q _ =>
    if len = 0xFFFFFFFFFFFFFFFF#64 then Q (0#32, ()) m
    else lkCps S_isPtr (sO, ()) (fun (ip, ()) m1 =>
      if ip = 0#32 then Q (0#32, ()) m1
      else lkCps S_tag (sO, ()) (fun (tg, ()) m2 =>
        if tg ≠ 249#32 then Q (0#32, ()) m2
        else ∃ (mSz : BitVec 64) (R0 : Mem 64 → Prop),
          (cell64 (sO + 8#64) mSz ⋆ R0) m2 ∧
          if mSz ≠ len + 1#64 then Q (0#32, ()) m2
          else ∃ (ds ps : List UInt8) (Rd Rp : Mem 64 → Prop),
            ds.length = len.toNat + 1 ∧ ps.length = len.toNat ∧
            (bytes (sO + 32#64) ds ⋆ Rd) m2 ∧
            (bytes ptr ps ⋆ Rp) (roLoadMem ro.mem m2) ∧
            Q (if ds = ps ++ [0] then 1#32 else 0#32, ()) m2) m1) m

theorem lk_sf_nb_ro_str_eq_slice_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_isPtr : Spec [i64] [i32]} {S_tag : Spec [i64] [i32]}
    (hIpM : SpecMono S_isPtr) (hTgM : SpecMono S_tag)
    (hIp : Γ.Has "lk_ro_is_ptr" S_isPtr) (hTg : Γ.Has "lk_ro_obj_tag" S_tag) :
    ∀ xs m Q X, lkSfNbStrEqSliceSpec ro S_isPtr S_tag xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_nb_ro_str_eq_slice.body xs m Q X := by
  dsimp [lk_sf_nb_ro_str_eq_slice]; rintro ⟨sO, ptr, len, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_sf_nb_ro_str_eq_slice_body; dsimp only [lkSfNbStrEqSliceSpec] at h
  by_cases hmax : len = 0xFFFFFFFFFFFFFFFF#64
  · rw [ite_eq_left hmax] at h; subst hmax; sym => fsteps
  rw [ite_eq_right hmax] at h
  have hlt : len.toNat + 1 < 2 ^ 64 := by
    have hne : len.toNat ≠ 0xFFFFFFFFFFFFFFFF := fun he =>
      hmax (BitVec.eq_of_toNat_eq (by simpa using he))
    have := len.isLt; omega
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hIp hIpM h fun ⟨ip, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢
  by_cases hip : ip = 0#32
  · rw [ite_eq_left hip] at h1; subst hip; sym => fsteps
  · rw [ite_eq_right hip] at h1; sym => fsteps; ftactic =>
      refine wpRoInd_call_m hTg hTgM h1 fun ⟨tg, ⟨⟩⟩ m2 h2 => ?_
      dsimp only at h2 ⊢
      by_cases htg : tg ≠ 249#32
      · rw [ite_eq_left htg] at h2; sym => fsteps
      · rw [ite_eq_right htg] at h2
        have htgEq : tg = 249#32 := Classical.not_not.mp htg; subst htgEq
        rcases h2 with ⟨mSz, R0, hm0, hsz⟩
        by_cases hms : mSz ≠ len + 1#64
        · rw [ite_eq_left hms] at hsz; sym => fsteps
        · rw [ite_eq_right hms] at hsz
          have hmsEq : mSz = len + 1#64 := Classical.not_not.mp hms; subst hmsEq
          rcases hsz with ⟨ds, ps, Rd, Rp, hdLen, hpLen, hmD, hmP, hQ⟩
          clear hIp hTg hIpM hTgM
          sym => fsteps_nogrp; ftactic =>
            clear hm0
            refine wpRoInd_while_record_mem (ts := [i64]) (α := BitVec 64)
              (fun i => (i, ())) (fun i => len.toNat - i.toNat)
              (fun i ml => ml = m2 ∧ ∃ hi : i.toNat ≤ len.toNat,
                ∀ j (hj : j < i.toNat), ds[j]'(by omega) = ps[j]'(by omega))
              (fun _L hL => by
                dsimp only [wpRoInd, vals, Arg.val]
                exact hL 0#64 m2 ⟨rfl, Nat.zero_le _, fun _ hj => by simp at hj⟩)
              fun _L i ml ⟨heqM, hile, hpref⟩ ih => ?_
            subst heqM; dsimp only [Blocks.get] at ⊢
            by_cases hilt : i.toNat < len.toNat
            · have hult : i.ult len = true := by simp [BitVec.ult, hilt]
              have hdLoad : loadVal (roLoadMem ro.mem ml) i8 (sO + 32#64 + i) =
                  some (ds[i.toNat]'(by omega)).toBitVec := by
                have h := loadVal_i8_bytes_at (i := i.toNat) (by omega) (by omega) hmD
                rw [BitVec.ofNat_toNat] at h
                exact loadVal_roLoadMem_of_mem h
              have hpLoad : loadVal (roLoadMem ro.mem ml) i8 (ptr + i) =
                  some (ps[i.toNat]'(by omega)).toBitVec := by
                have h := roLoad_bytes_u8 (i := i.toNat) (by omega) (by omega) hmP
                rwa [BitVec.ofNat_toNat] at h
              have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
                rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
                  Nat.mod_eq_of_lt (by omega)]
              clear hmD hmP
              sym => fsteps; ftactic =>
              refine FC.Head.head_wpRoInd_load rfl hdLoad ?_
              sym => fsteps; ftactic =>
              refine FC.Head.head_wpRoInd_load rfl hpLoad ?_
              by_cases hbe : (ds[i.toNat]'(by omega)).toBitVec = (ps[i.toNat]'(by omega)).toBitVec
              · have hEqByte : ds[i.toNat]'(by omega) = ps[i.toNat]'(by omega) :=
                  UInt8.eq_of_toBitVec_eq hbe
                have hnext := ih (i + 1#64) ml (by rw [hi1]; omega) ⟨rfl, by rw [hi1]; omega,
                  fun j hj => by
                    rw [hi1] at hj
                    by_cases hji : j < i.toNat
                    · exact hpref j hji
                    · have hjeq : j = i.toNat := by omega
                      subst hjeq; exact hEqByte⟩
                clear ih; sym => fsteps
              · have hneByte : ds[i.toNat]'(by omega) ≠ ps[i.toNat]'(by omega) :=
                  fun heq => hbe (congrArg UInt8.toBitVec heq)
                have hneList : ds ≠ ps ++ [0] := by
                  intro heq
                  have hg :
                      ds[i.toNat]'(by omega) = (ps ++ [0])[i.toNat]'(by simp [hpLen]; omega) := by
                    simp [heq]
                  rw [List.getElem_append_left (by omega)] at hg
                  exact hneByte hg
                rw [ite_eq_right hneList] at hQ; clear ih; sym => fsteps
            · have hult : i.ult len = false := by simp [BitVec.ult, hilt]
              have hieq : i.toNat = len.toNat := by omega
              have hnulLoad : loadVal (roLoadMem ro.mem ml) i8 (sO + 32#64 + len) =
                  some (ds[len.toNat]'(by omega)).toBitVec := by
                have h := loadVal_i8_bytes_at (i := len.toNat) (by omega) (by omega) hmD
                rw [BitVec.ofNat_toNat] at h
                exact loadVal_roLoadMem_of_mem h
              clear ih hmD hmP
              sym => fsteps; ftactic =>
              refine FC.Head.head_wpRoInd_load rfl hnulLoad ?_
              by_cases hnul : (ds[len.toNat]'(by omega)).toBitVec = 0#8
              · have hnulU : ds[len.toNat]'(by omega) = 0 := UInt8.eq_of_toBitVec_eq hnul
                have hEqList : ds = ps ++ [0] := by
                  apply List.ext_getElem (by simp [hdLen, hpLen])
                  intro j hj1 hj2
                  by_cases hjlt : j < len.toNat
                  · rw [List.getElem_append_left (by omega)]
                    exact hpref j (by omega)
                  · have hjeq : j = len.toNat := by omega
                    subst hjeq
                    rw [List.getElem_append_right (by omega)]
                    simp [hpLen, hnulU]
                rw [ite_eq_left hEqList] at hQ
                sym => fsteps
              · have hneList : ds ≠ ps ++ [0] := by
                  intro heq
                  have hg : ds[len.toNat]'(by omega) =
                      (ps ++ [0])[len.toNat]'(by simp [hpLen]) := by simp [heq]
                  rw [List.getElem_append_right (by omega)] at hg
                  simp [hpLen] at hg
                  exact hnul (congrArg UInt8.toBitVec hg)
                rw [ite_eq_right hneList] at hQ
                sym => fsteps

/-- Pure backward scan finding the start index of the last `.`-component in `bs[0..pos)`. -/
@[expose] def findSegStartPure (bs : List UInt8) : Nat → Nat
  | 0 => 0
  | k + 1 => if bs.getD k 0 == (46 : UInt8) then k + 1 else findSegStartPure bs k

@[expose] def lkSfNbFindSegStartSpec (ro : RoState) : Spec [i64, i64] [i64] :=
  fun (s, pos, ()) m Q _ =>
    ∃ (bs : List UInt8) (R : Mem 64 → Prop),
      pos.toNat ≤ bs.length ∧ bs.length < 2 ^ 64 ∧
      (bytes s bs ⋆ R) (roLoadMem ro.mem m) ∧
      Q (BitVec.ofNat 64 (findSegStartPure bs pos.toNat), ()) m

theorem lk_sf_nb_find_seg_start_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, lkSfNbFindSegStartSpec ro xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_nb_find_seg_start.body xs m Q X := by
  dsimp [lk_sf_nb_find_seg_start]; rintro ⟨s, pos, ⟨⟩⟩ m Q X ⟨bs, R, hple, hblt, hmP, hQ⟩
  unfold Func.wpRoInd lk_sf_nb_find_seg_start_body
  refine wpRoInd_while_record_mem (ts := [i64]) (α := BitVec 64)
    (fun cur => (cur, ())) (fun cur => cur.toNat)
    (fun cur ml => ml = m ∧ cur.toNat ≤ pos.toNat ∧
      findSegStartPure bs cur.toNat = findSegStartPure bs pos.toNat)
    (fun _L hL => by
      dsimp only [wpRoInd, vals, Arg.val]
      exact hL pos m ⟨rfl, Nat.le_refl _, rfl⟩)
    fun _L cur ml ⟨heqM, hcle, hinv⟩ ih => ?_
  subst heqM; dsimp only [Blocks.get] at hcle hinv ⊢
  by_cases hgt : 0 < cur.toNat
  · have hult : (0#64 : BitVec 64).ult cur = true := by simp [BitVec.ult, hgt]
    have hcm1 : (cur - 1#64).toNat = cur.toNat - 1 := by
      rw [BitVec.toNat_sub_of_le (by simp [BitVec.le_def]; omega)]; rfl
    have hload : loadVal (roLoadMem ro.mem ml) i8 (s + (cur - 1#64)) =
        some (bs[cur.toNat - 1]'(by omega)).toBitVec := by
      have h := roLoad_bytes_u8 (i := (cur - 1#64).toNat) (by rw [hcm1]; omega) (by omega) hmP
      rw [BitVec.ofNat_toNat] at h
      simpa [hcm1] using h
    have hstep : findSegStartPure bs cur.toNat =
        if bs[cur.toNat - 1]'(by omega) == (46 : UInt8) then cur.toNat
        else findSegStartPure bs (cur.toNat - 1) := by
      obtain ⟨k, hk⟩ : ∃ k, cur.toNat = k + 1 := ⟨cur.toNat - 1, by omega⟩
      have hkl : k < bs.length := by omega
      have hgd : bs.getD k 0 = bs[k]'hkl := by
        simp [List.getD, List.getElem?_eq_getElem hkl]
      simp only [hk, findSegStartPure, Nat.add_sub_cancel, hgd]
    sym => fsteps; ftactic =>
    refine FC.Head.head_wpRoInd_load rfl hload ?_
    by_cases hdot : (bs[cur.toNat - 1]'(by omega)).toBitVec = 46#8
    · have hdotB : bs[cur.toNat - 1]'(by omega) = (46 : UInt8) := UInt8.eq_of_toBitVec_eq hdot
      rw [hdotB] at hstep; simp only [beq_self_eq_true, ↓reduceIte] at hstep
      rw [← hinv, hstep, BitVec.ofNat_toNat] at hQ
      clear ih; sym => fsteps
    · have hndotB : (bs[cur.toNat - 1]'(by omega) == (46 : UInt8)) = false :=
        beq_false_of_ne (fun heq => hdot (congrArg UInt8.toBitVec heq))
      rw [hndotB] at hstep; simp only [Bool.false_eq_true, ↓reduceIte] at hstep
      have hnext := ih (cur - 1#64) ml (by rw [hcm1]; omega) ⟨rfl, by rw [hcm1]; omega, by
        rw [hcm1, ← hstep, hinv]⟩
      clear ih; sym => fsteps
  · have hult : (0#64 : BitVec 64).ult cur = false := by simp [BitVec.ult, hgt]
    have hc0 : cur.toNat = 0 := by omega
    rw [hc0] at hinv; dsimp only [findSegStartPure] at hinv
    rw [← hinv] at hQ; clear ih; sym => fsteps

/-- Inductive CPS specification of `lk_sf_nb_ro_name_eq_dotted(nm, s, len)` from `(nm, pos, depth)`.
-/
@[expose] def lkSfNbRoNameEqLoopSpec
    (S_isPtr : Spec [i64] [i32]) (S_tag : Spec [i64] [i32]) (S_get : Spec [i64, i32] [i64])
    (S_findSeg : Spec [i64, i64] [i64]) (S_strEq : Spec [i64, i64, i64] [i32])
    (s : BitVec 64) : Nat → BitVec 64 → BitVec 64 → Mem 64 → Post [i32] → Prop
  | 0, _, _, m, K => K (0#32, ()) m
  | rem + 1, nm, pos, m, K =>
    lkCps S_isPtr (nm, ()) (fun (ip, ()) m1 =>
      if ip = 0#32 then K (0#32, ()) m1
      else lkCps S_tag (nm, ()) (fun (tg, ()) m2 =>
        if tg ≠ 1#32 then K (0#32, ()) m2
        else lkCps S_findSeg (s, pos, ()) (fun (segStart, ()) m3 =>
          let segLen := pos - segStart
          if segLen = 0#64 then K (0#32, ()) m3
          else lkCps S_get (nm, 1#32, ()) (fun (segObj, ()) m4 =>
            lkCps S_strEq (segObj, s + segStart, segLen, ()) (fun (eq, ()) m5 =>
              if eq = 0#32 then K (0#32, ()) m5
              else lkCps S_get (nm, 0#32, ()) (fun (pre, ()) m6 =>
                if segStart = 0#64 then K (if pre = 1#64 then 1#32 else 0#32, ()) m6
                else let pos' := segStart - 1#64
                  if pos' = 0#64 then K (0#32, ()) m6
                  else lkSfNbRoNameEqLoopSpec S_isPtr S_tag S_get S_findSeg S_strEq s
                    rem pre pos' m6 K) m5) m4) m3) m2) m1) m

@[expose] def lkSfNbRoNameEqDottedSpec
    (S_isPtr : Spec [i64] [i32]) (S_tag : Spec [i64] [i32]) (S_get : Spec [i64, i32] [i64])
    (S_findSeg : Spec [i64, i64] [i64]) (S_strEq : Spec [i64, i64, i64] [i32]) :
    Spec [i64, i64, i64] [i32] :=
  fun (nm, s, len, ()) m Q _ =>
    if s = 0#64 ∨ len = 0#64 then Q (0#32, ()) m
    else lkSfNbRoNameEqLoopSpec S_isPtr S_tag S_get S_findSeg S_strEq s 64 nm len m Q

theorem lk_sf_nb_ro_name_eq_dotted_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_isPtr : Spec [i64] [i32]} {S_tag : Spec [i64] [i32]} {S_get : Spec [i64, i32] [i64]}
    {S_findSeg : Spec [i64, i64] [i64]} {S_strEq : Spec [i64, i64, i64] [i32]}
    (hIpM : SpecMono S_isPtr) (hTgM : SpecMono S_tag) (hGtM : SpecMono S_get)
    (hFsM : SpecMono S_findSeg) (hSeM : SpecMono S_strEq)
    (hIp : Γ.Has "lk_ro_is_ptr" S_isPtr) (hTg : Γ.Has "lk_ro_obj_tag" S_tag)
    (hGt : Γ.Has "lk_ro_ctor_get" S_get) (hFs : Γ.Has "lk_sf_nb_find_seg_start" S_findSeg)
    (hSe : Γ.Has "lk_sf_nb_ro_str_eq_slice" S_strEq) :
    ∀ xs m Q X, lkSfNbRoNameEqDottedSpec S_isPtr S_tag S_get S_findSeg S_strEq xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_nb_ro_name_eq_dotted.body xs m Q X := by
  dsimp [lk_sf_nb_ro_name_eq_dotted]; rintro ⟨nm0, s, len, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_sf_nb_ro_name_eq_dotted_body; dsimp only [lkSfNbRoNameEqDottedSpec] at h
  by_cases hbad : s = 0#64 ∨ len = 0#64
  · rw [ite_eq_left hbad] at h
    rcases hbad with rfl | rfl
    · sym => fsteps
    · by_cases hs : s = 0#64; · subst hs; sym => fsteps
      sym => fsteps
  · rw [ite_eq_right hbad] at h; have ⟨hs0, hl0⟩ := not_or.mp hbad
    sym => fsteps_nogrp; ftactic =>
      refine wpRoInd_while_record_mem (ts := [i64, i64, i32])
        (α := BitVec 64 × BitVec 64 × BitVec 32)
        (fun st => (st.1, st.2.1, st.2.2, ())) (fun st => 64 - st.2.2.toNat)
        (fun st ml => st.2.2.toNat ≤ 64 ∧
          lkSfNbRoNameEqLoopSpec S_isPtr S_tag S_get S_findSeg S_strEq s
            (64 - st.2.2.toNat) st.1 st.2.1 ml Q)
        (fun _L hL => by
          dsimp only [wpRoInd, vals, Arg.val]
          exact hL (nm0, len, 0#32) m ⟨Nat.zero_le _, h⟩)
        fun _L ⟨nm, pos, depth⟩ ml ⟨hdle, hcur⟩ ih => ?_
      dsimp only [Blocks.get] at hdle hcur ⊢
      by_cases hdlt : depth.toNat < 64
      · have hult : depth.ult 64#32 = true := by simp [BitVec.ult, hdlt]
        have hrem : 64 - depth.toNat = (64 - (depth.toNat + 1)) + 1 := by omega
        rw [hrem] at hcur; dsimp only [lkSfNbRoNameEqLoopSpec] at hcur
        have hd1 : (depth + 1#32).toNat = depth.toNat + 1 := by
          rw [BitVec.toNat_add, show (1#32 : BitVec 32).toNat = 1 from rfl,
            Nat.mod_eq_of_lt (by omega)]
        sym => fsteps; ftactic =>
          refine wpRoInd_call_m hIp hIpM hcur fun ⟨ip, ⟨⟩⟩ m1 h1 => ?_
          dsimp only at h1 ⊢
          by_cases hip : ip = 0#32
          · rw [ite_eq_left hip] at h1; subst hip; sym => fsteps
          · rw [ite_eq_right hip] at h1; sym => fsteps; ftactic =>
              refine wpRoInd_call_m hTg hTgM h1 fun ⟨tg, ⟨⟩⟩ m2 h2 => ?_
              dsimp only at h2 ⊢
              by_cases htg : tg ≠ 1#32
              · rw [ite_eq_left htg] at h2; sym => fsteps
              · rw [ite_eq_right htg] at h2
                have htg1 : tg = 1#32 := Classical.not_not.mp htg; subst htg1
                sym => fsteps; ftactic =>
                  refine wpRoInd_call_m hFs hFsM h2 fun ⟨segStart, ⟨⟩⟩ m3 h3 => ?_
                  dsimp only at h3 ⊢
                  by_cases hsl0 : pos - segStart = 0#64
                  · rw [ite_eq_left hsl0] at h3; sym => fsteps
                  · rw [ite_eq_right hsl0] at h3; sym => fsteps; ftactic =>
                      refine wpRoInd_call_m hGt hGtM h3 fun ⟨segObj, ⟨⟩⟩ m4 h4 => ?_
                      sym => fsteps; ftactic =>
                        refine wpRoInd_call_m hSe hSeM h4 fun ⟨eq, ⟨⟩⟩ m5 h5 => ?_
                        dsimp only at h5 ⊢
                        by_cases heq0 : eq = 0#32
                        · rw [ite_eq_left heq0] at h5; subst heq0; sym => fsteps
                        · rw [ite_eq_right heq0] at h5; sym => fsteps; ftactic =>
                            refine wpRoInd_call_m hGt hGtM h5 fun ⟨pre, ⟨⟩⟩ m6 h6 => ?_
                            dsimp only at h6 ⊢
                            by_cases hss0 : segStart = 0#64
                            · rw [ite_eq_left hss0] at h6; subst hss0
                              by_cases hpr1 : pre = 1#64
                              · rw [ite_eq_left hpr1] at h6; subst hpr1; sym => fsteps
                              · rw [ite_eq_right hpr1] at h6; sym => fsteps
                            · rw [ite_eq_right hss0] at h6
                              by_cases hp0 : segStart - 1#64 = 0#64
                              · rw [ite_eq_left hp0] at h6; sym => fsteps
                              · rw [ite_eq_right hp0] at h6
                                have hnxt := ih (pre, segStart - 1#64, depth + 1#32) m6
                                  (by dsimp only; rw [hd1]; omega)
                                  ⟨by dsimp only; rw [hd1]; omega,
                                   by dsimp only; rw [hd1]; exact h6⟩
                                clear ih; sym => fsteps
      · have hult : depth.ult 64#32 = false := by simp [BitVec.ult, hdlt]
        have hz : 64 - depth.toNat = 0 := by omega
        rw [hz] at hcur; dsimp only [lkSfNbRoNameEqLoopSpec] at hcur
        sym => fsteps

/-! ### 2.2 `lk_sf_nb_table_find` & `lk_sf_nb_zero_bytes` -/

/-- Inductive CPS specification of `lk_sf_nb_table_find(tbl, num_entries, head_name)` over a
fixed-stride 40-byte `.data.rel.ro` entry list in `roLoadMem ro.mem m`. -/
@[expose] def lkSfNbTableFindLoopSpec (ro : RoState) (S_neq : Spec [i64, i64, i64] [i32])
    (tbl numEntries headName : BitVec 64) :
    Nat → List NativeBinEntryVal → Mem 64 → Post [i64] → Prop
  | _, [], m, K => K (numEntries, ()) m
  | idx, e :: es, m, K =>
    (∃ R, (lkSfNativeBinEntryMem (tbl + BitVec.ofNat 64 (idx * 40)) e ⋆ R)
      (roLoadMem ro.mem m)) ∧
    if e.fnPtr ≠ 0#64 ∧ e.outLen = 0#64 then
      lkCps S_neq (headName, e.trigPtr, e.trigLen, ()) (fun (eq, ()) m' =>
        if eq ≠ 0#32 then K (BitVec.ofNat 64 idx, ()) m'
        else lkSfNbTableFindLoopSpec ro S_neq tbl numEntries headName (idx + 1) es m' K) m
    else
      lkSfNbTableFindLoopSpec ro S_neq tbl numEntries headName (idx + 1) es m K

@[expose] def lkSfNbTableFindSpec (ro : RoState) (S_neq : Spec [i64, i64, i64] [i32]) :
    Spec [i64, i64, i64] [i64] :=
  fun (tbl, numEntries, headName, ()) m Q _ =>
    ∃ (es : List NativeBinEntryVal),
      es.length = numEntries.toNat ∧ numEntries.toNat * 40 < 2 ^ 64 ∧
      lkSfNbTableFindLoopSpec ro S_neq tbl numEntries headName 0 es m Q

theorem lk_sf_nb_table_find_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_neq : Spec [i64, i64, i64] [i32]} (hEqM : SpecMono S_neq)
    (hNeq : Γ.Has "lk_sf_nb_ro_name_eq_dotted" S_neq) :
    ∀ xs m Q X, lkSfNbTableFindSpec ro S_neq xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_nb_table_find.body xs m Q X := by
  dsimp [lk_sf_nb_table_find]; rintro ⟨tbl, numEntries, headName, ⟨⟩⟩ m Q X ⟨es, hlen, hfit, hlp⟩
  unfold Func.wpRoInd lk_sf_nb_table_find_body
  refine wpRoInd_while_record_mem (ts := [i64]) (α := BitVec 64)
    (fun i => (i, ())) (fun i => numEntries.toNat - i.toNat)
    (fun i ml => i.toNat ≤ numEntries.toNat ∧
      lkSfNbTableFindLoopSpec ro S_neq tbl numEntries headName i.toNat (es.drop i.toNat) ml Q)
    (fun _L hL => by
      dsimp only [wpRoInd, vals, Arg.val]
      exact hL 0#64 m ⟨Nat.zero_le _, by simpa using hlp⟩)
    fun _L i ml ⟨hile, hcur⟩ ih => ?_
  dsimp only [Blocks.get] at hile hcur ⊢
  by_cases hilt : i.toNat < numEntries.toNat
  · have hult : i.ult numEntries = true := by simp [BitVec.ult, hilt]
    have hdrop : es.drop i.toNat = (es[i.toNat]'(by omega)) :: es.drop (i.toNat + 1) :=
      List.drop_eq_getElem_cons (by omega)
    rw [hdrop] at hcur; rcases hcur with ⟨⟨R, hent⟩, hstep⟩
    let ent := es[i.toNat]'(by omega)
    have hm40 : i * 40#64 = BitVec.ofNat 64 (i.toNat * 40) :=
      bv64_mul_eq i 40 (by decide) (by omega)
    have hent' : (lkSfNativeBinEntryMem (tbl + i * 40#64) ent ⋆ R) (roLoadMem ro.mem ml) := by
      rw [hm40]; exact hent
    have hfnLoad :
        loadVal (roLoadMem ro.mem ml) i64 (tbl + i * 40#64 + 16#64) = some ent.fnPtr := by
      unfold lkSfNativeBinEntryMem at hent'
      have h1 : (cell64 (tbl + i * 40#64 + 16#64) ent.fnPtr ⋆
          (cell64 (tbl + i * 40#64) ent.trigPtr ⋆ cell64 (tbl + i * 40#64 + 8#64) ent.trigLen ⋆
           cell64 (tbl + i * 40#64 + 24#64) ent.maxWork ⋆
           cell64 (tbl + i * 40#64 + 32#64) ent.outLen ⋆ R)) (roLoadMem ro.mem ml) := by
        generalize roLoadMem ro.mem ml = m0 at hent' ⊢; framecalc using hent'
      exact roLoad_cell64 h1
    have holLoad :
        loadVal (roLoadMem ro.mem ml) i64 (tbl + i * 40#64 + 32#64) = some ent.outLen := by
      unfold lkSfNativeBinEntryMem at hent'
      have h1 : (cell64 (tbl + i * 40#64 + 32#64) ent.outLen ⋆
          (cell64 (tbl + i * 40#64) ent.trigPtr ⋆ cell64 (tbl + i * 40#64 + 8#64) ent.trigLen ⋆
           cell64 (tbl + i * 40#64 + 16#64) ent.fnPtr ⋆
           cell64 (tbl + i * 40#64 + 24#64) ent.maxWork ⋆ R)) (roLoadMem ro.mem ml) := by
        generalize roLoadMem ro.mem ml = m0 at hent' ⊢; framecalc using hent'
      exact roLoad_cell64 h1
    have htpLoad : loadVal (roLoadMem ro.mem ml) i64 (tbl + i * 40#64) = some ent.trigPtr := by
      unfold lkSfNativeBinEntryMem at hent'
      have h1 : (cell64 (tbl + i * 40#64) ent.trigPtr ⋆
          (cell64 (tbl + i * 40#64 + 8#64) ent.trigLen ⋆
           cell64 (tbl + i * 40#64 + 16#64) ent.fnPtr ⋆
           cell64 (tbl + i * 40#64 + 24#64) ent.maxWork ⋆
           cell64 (tbl + i * 40#64 + 32#64) ent.outLen ⋆ R)) (roLoadMem ro.mem ml) := by
        generalize roLoadMem ro.mem ml = m0 at hent' ⊢; framecalc using hent'
      exact roLoad_cell64 h1
    have htlLoad :
        loadVal (roLoadMem ro.mem ml) i64 (tbl + i * 40#64 + 8#64) = some ent.trigLen := by
      unfold lkSfNativeBinEntryMem at hent'
      have h1 : (cell64 (tbl + i * 40#64 + 8#64) ent.trigLen ⋆
          (cell64 (tbl + i * 40#64) ent.trigPtr ⋆
           cell64 (tbl + i * 40#64 + 16#64) ent.fnPtr ⋆
           cell64 (tbl + i * 40#64 + 24#64) ent.maxWork ⋆
           cell64 (tbl + i * 40#64 + 32#64) ent.outLen ⋆ R)) (roLoadMem ro.mem ml) := by
        generalize roLoadMem ro.mem ml = m0 at hent' ⊢; framecalc using hent'
      exact roLoad_cell64 h1
    have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
      rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl, Nat.mod_eq_of_lt (by omega)]
    have hNext : ∀ m', lkSfNbTableFindLoopSpec ro S_neq tbl numEntries headName (i.toNat + 1)
        (es.drop (i.toNat + 1)) m' Q → _L (i + 1#64, ()) m' := fun m' h' =>
      ih (i + 1#64) m' (by rw [hi1]; omega) ⟨by rw [hi1]; omega, by rw [hi1]; exact h'⟩
    clear hent hent' ih
    sym => fsteps_nogrp; ftactic =>
    refine FC.Head.head_wpRoInd_load rfl hfnLoad ?_
    by_cases hfn0 : ent.fnPtr = 0#64
    · rw [ite_eq_right (fun h => h.1 hfn0)] at hstep
      have hgo := hNext ml hstep; clear hNext; sym => fsteps
    · sym => fsteps_nogrp; ftactic =>
      refine FC.Head.head_wpRoInd_load rfl holLoad ?_
      by_cases hol0 : ent.outLen = 0#64
      · rw [ite_eq_left ⟨hfn0, hol0⟩] at hstep
        sym => fsteps_nogrp; ftactic =>
        refine FC.Head.head_wpRoInd_load rfl htpLoad ?_
        sym => fsteps_nogrp; ftactic =>
        refine FC.Head.head_wpRoInd_load rfl htlLoad ?_
        refine wpRoInd_call_m hNeq hEqM hstep fun ⟨eq, ⟨⟩⟩ m' h' => ?_
        dsimp only at h' ⊢
        by_cases heq : eq ≠ 0#32
        · rw [ite_eq_left heq] at h'; rw [BitVec.ofNat_toNat] at h'
          clear hNext; sym => fsteps
        · rw [ite_eq_right heq] at h'
          have heq0 : eq = 0#32 := Classical.not_not.mp heq; subst heq0
          have hgo := hNext m' h'; clear hNext; sym => fsteps
      · rw [ite_eq_right (fun h => hol0 h.2)] at hstep
        have hgo := hNext ml hstep; clear hNext; sym => fsteps
  · have hult : i.ult numEntries = false := by simp [BitVec.ult, hilt]
    have hieq : i.toNat = numEntries.toNat := by omega
    have hnil : es.drop i.toNat = [] := List.drop_eq_nil_of_le (by omega)
    rw [hnil] at hcur; dsimp only [lkSfNbTableFindLoopSpec] at hcur
    sym => fsteps

/-- Exact zero-fill specification for `lk_sf_nb_zero_bytes(dst, len)`: transforms `region dst len`
into `bytes dst (List.replicate len 0)` preserving arbitrary frame `R`. -/
@[expose] def lkSfNbZeroBytesSpec : Spec [i64, i64] [] :=
  fun (dst, len, ()) m Q _ =>
    ∃ (R : Mem 64 → Prop),
      len.toNat < 2 ^ 64 ∧
      (region dst len.toNat ⋆ R) m ∧
      ∀ m', (bytes dst (List.replicate len.toNat 0) ⋆ R) m' → Q () m'

theorem lkSfNbZeroBytesSpec_mono : SpecMono lkSfNbZeroBytesSpec := by
  rintro ⟨dst, len, ⟨⟩⟩ m Q1 Q2 _ _ ⟨R, hlt, hm, hQ⟩ himp
  exact ⟨R, hlt, hm, fun m' hm' => himp _ _ (hQ m' hm')⟩

theorem lk_sf_nb_zero_bytes_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv) :
    ∀ xs m Q X, lkSfNbZeroBytesSpec xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_nb_zero_bytes.body xs m Q X := by
  dsimp [lk_sf_nb_zero_bytes]; rintro ⟨dst, len, ⟨⟩⟩ m Q X ⟨R, hlt, hm, hQ⟩
  unfold Func.wpRoInd lk_sf_nb_zero_bytes_body
  refine wpRoInd_while_record_mem (ts := [i64]) (α := BitVec 64)
    (fun i => (i, ())) (fun i => len.toNat - i.toNat)
    (fun i ml => i.toNat ≤ len.toNat ∧
      (bytes dst (List.replicate i.toNat 0) ⋆ region (dst + i) (len.toNat - i.toNat) ⋆ R) ml)
    (fun _L hL => by
      dsimp only [wpRoInd, vals, Arg.val]
      refine hL 0#64 m ⟨Nat.zero_le _, ?_⟩
      simp only [BitVec.toNat_ofNat, Nat.zero_mod, List.replicate_zero, bytes, ← eq_nil_At,
        BitVec.add_zero, Nat.sub_zero, emp_sep]
      exact hm)
    fun _L i ml ⟨hile, hmL⟩ ih => ?_
  dsimp only [Blocks.get] at hile hmL ⊢
  by_cases hilt : i.toNat < len.toNat
  · have hult : i.ult len = true := by simp [BitVec.ult, hilt]
    have hrem : len.toNat - i.toNat = 1 + (len.toNat - (i.toNat + 1)) := by omega
    rw [hrem, region_split (by omega)] at hmL
    have hmL' : (region (dst + i) 1 ⋆ (bytes dst (List.replicate i.toNat 0) ⋆
        region (dst + i + 1#64) (len.toNat - (i.toNat + 1)) ⋆ R)) ml := by
      have h1 : BitVec.ofNat 64 1 = 1#64 := rfl
      rw [h1] at hmL; framecalc using hmL
    obtain ⟨bs1, hlen1, hmBs⟩ := region_sep_elim hmL'
    rcases bs1 with _ | ⟨b0, _ | _⟩
    · cases hlen1
    · have hcell : (cell (t := i8) (dst + i) b0.toBitVec ⋆
          (bytes dst (List.replicate i.toNat 0) ⋆
           region (dst + i + 1#64) (len.toNat - (i.toNat + 1)) ⋆ R)) ml := by
        rwa [eq_singleton_at_eq_cell8] at hmBs
      have hi1 : (i + 1#64).toNat = i.toNat + 1 := by
        rw [BitVec.toNat_add, show (1#64 : BitVec 64).toNat = 1 from rfl,
          Nat.mod_eq_of_lt (by omega)]
      clear hmL hmL' hmBs
      have hst := store_cell (t := i8) 0#8 (by decide) hcell
      have hmNext : (bytes dst (List.replicate (i + 1#64).toNat 0) ⋆
          region (dst + (i + 1#64)) (len.toNat - (i + 1#64).toNat) ⋆ R)
          (storeMem ml i8 (dst + i) 0#8) := by
        have hrep : List.replicate (i + 1#64).toNat (0 : UInt8) =
            List.replicate i.toNat 0 ++ [0] := by
          rw [hi1, List.replicate_succ']
        have hcat : bytes dst (List.replicate i.toNat 0 ++ [0]) =
            (bytes dst (List.replicate i.toNat 0) ⋆ cell (t := i8) (dst + i) 0#8) := by
          dsimp only [bytes]
          rw [eq_append_At dst (List.replicate i.toNat 0) [0] (by simp; omega),
            List.length_replicate, BitVec.ofNat_toNat, eq_singleton_at_eq_cell8]
          rfl
        have hadd : dst + i + 1#64 = dst + (i + 1#64) := BitVec.add_assoc dst i 1#64
        rw [hrep, hcat, ← hadd, hi1]
        have hst2 := hst.2
        generalize storeMem ml i8 (dst + i) 0#8 = m0 at hst2 ⊢
        framecalc using hst2
      have hnext := ih (i + 1#64) (storeMem ml i8 (dst + i) 0#8) (by rw [hi1]; omega)
        ⟨by rw [hi1]; omega, hmNext⟩
      clear ih hmNext
      sym => fsteps
    · simp at hlen1
  · have hult : i.ult len = false := by simp [BitVec.ult, hilt]
    have hieq : i.toNat = len.toNat := by omega
    rw [hieq, Nat.sub_self, region_zero] at hmL
    have hmDone : (bytes dst (List.replicate len.toNat 0) ⋆ R) ml := by framecalc using hmL
    have hq := hQ ml hmDone; clear ih hmL hmDone
    sym => fsteps; ftactic => exact hq

/-! ### 2.3 `lk_sf_nb_extract_args` & `lk_sf_nb_recognize_trigger` -/

@[expose] def lkSfNbExtractArgsSpec
    (S_extNat : Spec [i64, i64] [i32]) (S_natU64 : Spec [i64, i64] [i32])
    (S_sbLen : Spec [i64, i64] [i32])
    (S_isPtr : Spec [i64] [i32]) (S_gnd : Spec [i64] [i32]) :
    Spec [i64, i64, i64, i64, i64, i64] [i32] :=
  fun (aB0, aB1, aWcap, aHwp, maxWcap, out, ()) m Q _ =>
    lkCps S_extNat (aB0, out + 8#64, ()) (fun (ok0, ()) m1 =>
      if ok0 = 0#32 then Q (0#32, ()) m1
      else lkCps S_extNat (aB1, out + 16#64, ()) (fun (ok1, ()) m2 =>
        if ok1 = 0#32 then Q (0#32, ()) m2
        else lkCps S_extNat (aWcap, out + 40#64, ()) (fun (ok2, ()) m3 =>
          if ok2 = 0#32 then Q (0#32, ()) m3
          else ∃ (wNat : BitVec 64) (Rw : Mem 64 → Prop),
            (cell64 (out + 40#64) wNat ⋆ Rw) m3 ∧
            ∀ m4, (cell64 (out + 40#64) 0#64 ⋆ Rw) m4 →
              lkCps S_natU64 (wNat, out + 40#64, ()) (fun (ok3, ()) m5 =>
                if ok3 = 0#32 then Q (0#32, ()) m5
                else ∃ (wc : BitVec 64) (Rwc : Mem 64 → Prop),
                  (cell64 (out + 40#64) wc ⋆ Rwc) m5 ∧
                  if maxWcap.ult wc = true then Q (0#32, ()) m5
                  else ∃ (b0N : BitVec 64) (Rb0 : Mem 64 → Prop),
                    (cell64 (out + 8#64) b0N ⋆ Rb0) m5 ∧
                    lkCps S_sbLen (b0N, out + 24#64, ()) (fun (ok4, ()) m6 =>
                      if ok4 = 0#32 then Q (0#32, ()) m6
                      else ∃ (b1N : BitVec 64) (Rb1 : Mem 64 → Prop),
                        (cell64 (out + 16#64) b1N ⋆ Rb1) m6 ∧
                        lkCps S_sbLen (b1N, out + 32#64, ()) (fun (ok5, ()) m7 =>
                          if ok5 = 0#32 then Q (0#32, ()) m7
                          else ∃ (l0 l1 wc7 : BitVec 64) (Rl7 : Mem 64 → Prop),
                            (cell64 (out + 24#64) l0 ⋆ cell64 (out + 32#64) l1 ⋆
                             cell64 (out + 40#64) wc7 ⋆ Rl7) m7 ∧
                            let cap64 : BitVec 64 := 0x1000000000#64
                            if cap64.ult l0 = true ∨ (cap64 - l0).ult l1 = true ∨
                                (cap64 - l0 - l1).ult wc7 = true then Q (0#32, ()) m7
                            else lkCps S_isPtr (aHwp, ()) (fun (ip, ()) m8 =>
                              if ip = 0#32 then Q (0#32, ()) m8
                              else lkCps S_gnd (aHwp, ()) (fun (gd, ()) m9 =>
                                if gd = 0#32 then Q (0#32, ()) m9
                                else ∃ (oldP : BitVec 64) (Rp : Mem 64 → Prop),
                                  (cell64 (out + 48#64) oldP ⋆ Rp) m9 ∧
                                  ∀ m10, (cell64 (out + 48#64) aHwp ⋆ Rp) m10 →
                                    Q (1#32, ()) m10) m8) m7) m6) m5) m4) m2) m1) m

theorem lk_sf_nb_extract_args_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_extNat : Spec [i64, i64] [i32]} {S_natU64 : Spec [i64, i64] [i32]}
    {S_sbLen : Spec [i64, i64] [i32]}
    {S_isPtr : Spec [i64] [i32]} {S_gnd : Spec [i64] [i32]}
    (hEnM : SpecMono S_extNat) (hNuM : SpecMono S_natU64) (hSlM : SpecMono S_sbLen)
    (_hIpM : SpecMono S_isPtr) (_hGdM : SpecMono S_gnd)
    (hEn : Γ.Has "lk_ro_extract_nat_lit" S_extNat) (hNu : Γ.Has "lk_ro_nat_to_u64" S_natU64)
    (hSl : Γ.Has "lk_ro_sized_bytes_len" S_sbLen)
    (hIp : Γ.Has "lk_ro_is_ptr" S_isPtr) (hGd : Γ.Has "lk_ro_expr_is_ground" S_gnd) :
    ∀ xs m Q X, lkSfNbExtractArgsSpec S_extNat S_natU64 S_sbLen S_isPtr S_gnd xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_nb_extract_args.body xs m Q X := by
  dsimp [lk_sf_nb_extract_args]; rintro ⟨aB0, aB1, aWcap, aHwp, maxWcap, out, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_sf_nb_extract_args_body; dsimp only [lkSfNbExtractArgsSpec] at h
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hEn hEnM h fun ⟨ok0, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢
  by_cases h0 : ok0 = 0#32; · rw [ite_eq_left h0] at h1; subst h0; sym => fsteps
  rw [ite_eq_right h0] at h1; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hEn hEnM h1 fun ⟨ok1, ⟨⟩⟩ m2 h2 => ?_
  dsimp only at h2 ⊢
  by_cases h1c : ok1 = 0#32; · rw [ite_eq_left h1c] at h2; subst h1c; sym => fsteps
  rw [ite_eq_right h1c] at h2; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hEn hEnM h2 fun ⟨ok2, ⟨⟩⟩ m3 h3 => ?_
  dsimp only at h3 ⊢
  by_cases h2c : ok2 = 0#32; · rw [ite_eq_left h2c] at h3; subst h2c; sym => fsteps
  rw [ite_eq_right h2c] at h3; rcases h3 with ⟨wNat, Rw, hmw, hk4⟩
  sym => fsteps; ftactic =>
    rename_i m4 hm4
    have h4 := hk4 m4 (by framecalc using hm4)
    clear hmw hm4 hk4 hEn hEnM
    refine wpRoInd_call_m hNu hNuM h4 fun ⟨ok3, ⟨⟩⟩ m5 h5 => ?_
    dsimp only at h5 ⊢
    by_cases h3c : ok3 = 0#32; · rw [ite_eq_left h3c] at h5; subst h3c; sym => fsteps
    rw [ite_eq_right h3c] at h5; rcases h5 with ⟨wc, Rwc, hmwc, h5b⟩
    by_cases hgt : maxWcap.ult wc = true
    · rw [ite_eq_left hgt] at h5b; sym => fsteps
    · rw [ite_eq_right hgt] at h5b
      have hgtF : maxWcap.ult wc = false := Bool.eq_false_iff.mpr hgt
      rcases h5b with ⟨b0N, Rb0, hmb0, h6c⟩
      clear hNu hNuM
      sym => fsteps_nogrp; ftactic =>
      clear hmwc
      refine wpRoInd_call_m hSl hSlM h6c fun ⟨ok4, ⟨⟩⟩ m6 h6 => ?_
      clear h6c; dsimp only at h6 ⊢
      by_cases h4c : ok4 = 0#32; · rw [ite_eq_left h4c] at h6; subst h4c; sym => fsteps
      rw [ite_eq_right h4c] at h6; rcases h6 with ⟨b1N, Rb1, hmb1, h7c⟩
      clear hmb0
      sym => fsteps_nogrp; ftactic =>
      refine wpRoInd_call_m hSl hSlM h7c fun ⟨ok5, ⟨⟩⟩ m7 h7 => ?_
      clear h7c hmb1 hSl hSlM; dsimp only at h7 ⊢
      by_cases h5c : ok5 = 0#32; · rw [ite_eq_left h5c] at h7; subst h5c; sym => fsteps
      rw [ite_eq_right h5c] at h7; rcases h7 with ⟨l0, l1, wc7, Rl7, hml7, h7b⟩
      have hl0L : loadVal (roLoadMem ro.mem m7) i64 (out + 24#64) = some l0 :=
        loadVal_roLoadMem_of_mem (loadVal_cell64 (by framecalc using hml7))
      have hl1L : loadVal (roLoadMem ro.mem m7) i64 (out + 32#64) = some l1 :=
        loadVal_roLoadMem_of_mem (loadVal_cell64 (by framecalc using hml7))
      have hwcL : loadVal (roLoadMem ro.mem m7) i64 (out + 40#64) = some wc7 :=
        loadVal_roLoadMem_of_mem (loadVal_cell64 (by framecalc using hml7))
      clear hml7
      dsimp only [wpRoInd, Op.wp, OpCode.wp, vals, Arg.val, lift2, liftCmp,
        CmpOp.evalBits, cast_eq]
      refine ⟨fun ht => absurd (of_decide_eq_true ht) h5c,
        fun _ => ⟨l0, hl0L, l1, hl1L, wc7, hwcL, ?_⟩⟩
      by_cases hov : (0x1000000000#64 : BitVec 64).ult l0 = true ∨
          ((0x1000000000#64 : BitVec 64) - l0).ult l1 = true ∨
          ((0x1000000000#64 : BitVec 64) - l0 - l1).ult wc7 = true
      · rw [ite_eq_left hov] at h7b
        by_cases ho1 : (0x1000000000#64 : BitVec 64).ult l0 = true
        · exact ⟨fun _ => h7b, fun hf => by simp [ho1] at hf⟩
        · have ho1F : (0x1000000000#64 : BitVec 64).ult l0 = false := Bool.eq_false_iff.mpr ho1
          refine ⟨fun ht => by simp [ho1F] at ht, fun _ => ?_⟩
          by_cases ho2 : ((0x1000000000#64 : BitVec 64) - l0).ult l1 = true
          · exact ⟨fun _ => h7b, fun hf => by simp [ho2] at hf⟩
          · have ho2F : ((0x1000000000#64 : BitVec 64) - l0).ult l1 = false :=
              Bool.eq_false_iff.mpr ho2
            have ho3 : ((0x1000000000#64 : BitVec 64) - l0 - l1).ult wc7 = true :=
              (hov.resolve_left ho1).resolve_left ho2
            exact ⟨fun ht => by simp [ho2F] at ht, fun _ =>
              ⟨fun _ => h7b, fun hf => by simp [ho3] at hf⟩⟩
      · rw [ite_eq_right hov] at h7b
        have ⟨ho1, hov2⟩ := not_or.mp hov; have ⟨ho2, ho3⟩ := not_or.mp hov2
        have ho1F : (0x1000000000#64 : BitVec 64).ult l0 = false := Bool.eq_false_iff.mpr ho1
        have ho2F : ((0x1000000000#64 : BitVec 64) - l0).ult l1 = false := Bool.eq_false_iff.mpr ho2
        have ho3F : ((0x1000000000#64 : BitVec 64) - l0 - l1).ult wc7 = false :=
          Bool.eq_false_iff.mpr ho3
        clear hov hov2 ho1 ho2 ho3
        refine ⟨fun ht => by simp [ho1F] at ht, fun _ =>
          ⟨fun ht => by simp [ho2F] at ht, fun _ =>
            ⟨fun ht => by simp [ho3F] at ht, fun _ => ?_⟩⟩⟩
        refine ⟨_, fun _ _ _ _ => False, hIp _ _ _ _ h7b, ?_, fun _ _ _ _ hf => False.elim hf⟩
        rintro ⟨ip, ⟨⟩⟩ m8 h8
        clear h7b hIp _hIpM; dsimp only at h8 ⊢
        by_cases hip : ip = 0#32
        · rw [ite_eq_left hip] at h8; subst hip; exact ⟨fun _ => h8, fun hf => by cases hf⟩
        rw [ite_eq_right hip] at h8
        refine ⟨fun ht => absurd (of_decide_eq_true ht) hip, fun _ =>
          ⟨_, fun _ _ _ _ => False, hGd _ _ _ _ h8, ?_, fun _ _ _ _ hf => False.elim hf⟩⟩
        rintro ⟨gd, ⟨⟩⟩ m9 h9
        clear h8 hGd _hGdM; dsimp only at h9 ⊢
        by_cases hgd : gd = 0#32
        · rw [ite_eq_left hgd] at h9; subst hgd; exact ⟨fun _ => h9, fun hf => by cases hf⟩
        rw [ite_eq_right hgd] at h9; rcases h9 with ⟨oldP, Rp, hmp, hk10⟩
        have hst := store_cell64 aHwp hmp
        exact ⟨fun ht => absurd (of_decide_eq_true ht) hgd, fun _ => ⟨hst.1, hk10 _ hst.2⟩⟩

@[expose] def lkSfNbRecognizeTriggerSpec (ro : RoState)
    (S_isPtr : Spec [i64] [i32]) (S_tag : Spec [i64] [i32]) (S_gnd : Spec [i64] [i32])
    (S_get : Spec [i64, i32] [i64]) (S_tfind : Spec [i64, i64, i64] [i64])
    (S_ext : Spec [i64, i64, i64, i64, i64, i64] [i32]) :
    Spec [i64, i64, i64, i64] [i32] :=
  fun (e, tbl, numEntries, out, ()) m Q _ =>
    lkCps S_isPtr (e, ()) (fun (ip0, ()) m1 =>
      if ip0 = 0#32 then Q (0#32, ()) m1
      else lkCps S_tag (e, ()) (fun (tg0, ()) m2 =>
        if tg0 ≠ 5#32 then Q (0#32, ()) m2
        else lkCps S_gnd (e, ()) (fun (gd0, ()) m3 =>
          if gd0 = 0#32 then Q (0#32, ()) m3
          else lkCps S_get (e, 1#32, ()) (fun (aHwp, ()) m4 =>
            lkCps S_get (e, 0#32, ()) (fun (e1, ()) m5 =>
              lkCps S_isPtr (e1, ()) (fun (ip1, ()) m6 =>
                if ip1 = 0#32 then Q (0#32, ()) m6
                else lkCps S_tag (e1, ()) (fun (tg1, ()) m7 =>
                  if tg1 ≠ 5#32 then Q (0#32, ()) m7
                  else lkCps S_get (e1, 1#32, ()) (fun (aWcap, ()) m8 =>
                    lkCps S_get (e1, 0#32, ()) (fun (e2, ()) m9 =>
                      lkCps S_isPtr (e2, ()) (fun (ip2, ()) m10 =>
                        if ip2 = 0#32 then Q (0#32, ()) m10
                        else lkCps S_tag (e2, ()) (fun (tg2, ()) m11 =>
                          if tg2 ≠ 5#32 then Q (0#32, ()) m11
                          else lkCps S_get (e2, 1#32, ()) (fun (aB1, ()) m12 =>
                            lkCps S_get (e2, 0#32, ()) (fun (e3, ()) m13 =>
                              lkCps S_isPtr (e3, ()) (fun (ip3, ()) m14 =>
                                if ip3 = 0#32 then Q (0#32, ()) m14
                                else lkCps S_tag (e3, ()) (fun (tg3, ()) m15 =>
                                  if tg3 ≠ 5#32 then Q (0#32, ()) m15
                                  else lkCps S_get (e3, 1#32, ()) (fun (aB0, ()) m16 =>
                                    lkCps S_get (e3, 0#32, ()) (fun (hd, ()) m17 =>
                                      lkCps S_isPtr (hd, ()) (fun (ipH, ()) m18 =>
                                        if ipH = 0#32 then Q (0#32, ()) m18
                                        else lkCps S_tag (hd, ()) (fun (tgH, ()) m19 =>
                                          if tgH ≠ 4#32 then Q (0#32, ()) m19
                                          else lkCps S_get (hd, 1#32, ()) (fun (us, ()) m20 =>
                                            if us ≠ 1#64 then Q (0#32, ()) m20
                                            else lkCps S_get (hd, 0#32, ()) (fun (hNm, ()) m21 =>
                                              lkCps S_tfind (tbl, numEntries, hNm, ())
                                                (fun (idx, ()) m22 =>
                                                if idx.ult numEntries = false then Q (0#32, ()) m22
                                                else ∃ (oldI : BitVec 64) (Ro : Mem 64 → Prop),
                                                  (cell64 out oldI ⋆ Ro) m22 ∧
                                                  ∀ m23, (cell64 out idx ⋆ Ro) m23 →
                                                    ∃ (maxW : BitVec 64) (Rt : Mem 64 → Prop),
                                                      (cell64 (tbl + idx * 40#64 + 24#64) maxW ⋆ Rt)
                                                        (roLoadMem ro.mem m23) ∧
                                                      lkCps S_ext
                                                        (aB0, aB1, aWcap, aHwp, maxW, out, ())
                                                        Q m23) m21) m20) m19) m18) m17) m16) m15)
                                m14) m13) m12) m11) m10) m9) m8) m7) m6) m5) m4) m3) m2) m1) m

theorem lk_sf_nb_recognize_trigger_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_isPtr : Spec [i64] [i32]} {S_tag : Spec [i64] [i32]} {S_gnd : Spec [i64] [i32]}
    {S_get : Spec [i64, i32] [i64]} {S_tfind : Spec [i64, i64, i64] [i64]}
    {S_ext : Spec [i64, i64, i64, i64, i64, i64] [i32]}
    (hIpM : SpecMono S_isPtr) (hTgM : SpecMono S_tag) (hGdM : SpecMono S_gnd)
    (hGtM : SpecMono S_get) (hTfM : SpecMono S_tfind) (hExM : SpecMono S_ext)
    (hIp : Γ.Has "lk_ro_is_ptr" S_isPtr) (hTg : Γ.Has "lk_ro_obj_tag" S_tag)
    (hGd : Γ.Has "lk_ro_expr_is_ground" S_gnd) (hGt : Γ.Has "lk_ro_ctor_get" S_get)
    (hTf : Γ.Has "lk_sf_nb_table_find" S_tfind) (hEx : Γ.Has "lk_sf_nb_extract_args" S_ext) :
    ∀ xs m Q X, lkSfNbRecognizeTriggerSpec ro S_isPtr S_tag S_gnd S_get S_tfind S_ext xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_nb_recognize_trigger.body xs m Q X := by
  dsimp [lk_sf_nb_recognize_trigger]; rintro ⟨e, tbl, numEntries, out, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_sf_nb_recognize_trigger_body; dsimp only [lkSfNbRecognizeTriggerSpec] at h
  refine wpRoInd_call_m hIp hIpM h fun ⟨ip0, ⟨⟩⟩ m1 h1 => ?_
  clear h; dsimp only at h1 ⊢
  by_cases hi0 : ip0 = 0#32; · rw [ite_eq_left hi0] at h1; subst hi0; sym => fsteps
  rw [ite_eq_right hi0] at h1; sym => fsteps_nogrp; ftactic =>
  refine wpRoInd_call_m hTg hTgM h1 fun ⟨tg0, ⟨⟩⟩ m2 h2 => ?_
  clear h1; dsimp only at h2 ⊢
  by_cases ht0 : tg0 ≠ 5#32; · rw [ite_eq_left ht0] at h2; sym => fsteps
  rw [ite_eq_right ht0] at h2; have ht0e : tg0 = 5#32 := Classical.not_not.mp ht0; subst ht0e
  sym => fsteps_nogrp; ftactic =>
  refine wpRoInd_call_m hGd hGdM h2 fun ⟨gd0, ⟨⟩⟩ m3 h3 => ?_
  clear h2 hGd hGdM; dsimp only at h3 ⊢
  by_cases hg0 : gd0 = 0#32; · rw [ite_eq_left hg0] at h3; subst hg0; sym => fsteps
  rw [ite_eq_right hg0] at h3; sym => fsteps_nogrp; ftactic =>
  refine wpRoInd_call_m hGt hGtM h3 fun ⟨aHwp, ⟨⟩⟩ m4 h4 => ?_
  clear h3; sym => fsteps_nogrp; ftactic =>
  refine wpRoInd_call_m hGt hGtM h4 fun ⟨e1, ⟨⟩⟩ m5 h5 => ?_
  clear h4; sym => fsteps_nogrp; ftactic =>
  refine wpRoInd_call_m hIp hIpM h5 fun ⟨ip1, ⟨⟩⟩ m6 h6 => ?_
  clear h5; dsimp only at h6 ⊢
  by_cases hi1 : ip1 = 0#32; · rw [ite_eq_left hi1] at h6; subst hi1; sym => fsteps
  rw [ite_eq_right hi1] at h6; sym => fsteps_nogrp; ftactic =>
  refine wpRoInd_call_m hTg hTgM h6 fun ⟨tg1, ⟨⟩⟩ m7 h7 => ?_
  clear h6; dsimp only at h7 ⊢
  by_cases ht1 : tg1 ≠ 5#32; · rw [ite_eq_left ht1] at h7; sym => fsteps
  rw [ite_eq_right ht1] at h7; have ht1e : tg1 = 5#32 := Classical.not_not.mp ht1; subst ht1e
  sym => fsteps_nogrp; ftactic =>
  refine wpRoInd_call_m hGt hGtM h7 fun ⟨aWcap, ⟨⟩⟩ m8 h8 => ?_
  clear h7; sym => fsteps_nogrp; ftactic =>
  refine wpRoInd_call_m hGt hGtM h8 fun ⟨e2, ⟨⟩⟩ m9 h9 => ?_
  clear h8; sym => fsteps_nogrp; ftactic =>
  refine wpRoInd_call_m hIp hIpM h9 fun ⟨ip2, ⟨⟩⟩ m10 h10 => ?_
  clear h9; dsimp only at h10 ⊢
  by_cases hi2 : ip2 = 0#32; · rw [ite_eq_left hi2] at h10; subst hi2; sym => fsteps
  rw [ite_eq_right hi2] at h10; sym => fsteps_nogrp; ftactic =>
  refine wpRoInd_call_m hTg hTgM h10 fun ⟨tg2, ⟨⟩⟩ m11 h11 => ?_
  clear h10; dsimp only at h11 ⊢
  by_cases ht2 : tg2 ≠ 5#32; · rw [ite_eq_left ht2] at h11; sym => fsteps
  rw [ite_eq_right ht2] at h11; have ht2e : tg2 = 5#32 := Classical.not_not.mp ht2; subst ht2e
  sym => fsteps_nogrp; ftactic =>
  refine wpRoInd_call_m hGt hGtM h11 fun ⟨aB1, ⟨⟩⟩ m12 h12 => ?_
  clear h11; sym => fsteps_nogrp; ftactic =>
  refine wpRoInd_call_m hGt hGtM h12 fun ⟨e3, ⟨⟩⟩ m13 h13 => ?_
  clear h12; sym => fsteps_nogrp; ftactic =>
  refine wpRoInd_call_m hIp hIpM h13 fun ⟨ip3, ⟨⟩⟩ m14 h14 => ?_
  clear h13; dsimp only at h14 ⊢
  by_cases hi3 : ip3 = 0#32; · rw [ite_eq_left hi3] at h14; subst hi3; sym => fsteps
  rw [ite_eq_right hi3] at h14; sym => fsteps_nogrp; ftactic =>
  refine wpRoInd_call_m hTg hTgM h14 fun ⟨tg3, ⟨⟩⟩ m15 h15 => ?_
  clear h14; dsimp only at h15 ⊢
  by_cases ht3 : tg3 ≠ 5#32; · rw [ite_eq_left ht3] at h15; sym => fsteps
  rw [ite_eq_right ht3] at h15; have ht3e : tg3 = 5#32 := Classical.not_not.mp ht3; subst ht3e
  sym => fsteps_nogrp; ftactic =>
  refine wpRoInd_call_m hGt hGtM h15 fun ⟨aB0, ⟨⟩⟩ m16 h16 => ?_
  clear h15; sym => fsteps_nogrp; ftactic =>
  refine wpRoInd_call_m hGt hGtM h16 fun ⟨hd, ⟨⟩⟩ m17 h17 => ?_
  clear h16; sym => fsteps_nogrp; ftactic =>
  refine wpRoInd_call_m hIp hIpM h17 fun ⟨ipH, ⟨⟩⟩ m18 h18 => ?_
  clear h17 hIp hIpM; dsimp only at h18 ⊢
  by_cases hiH : ipH = 0#32; · rw [ite_eq_left hiH] at h18; subst hiH; sym => fsteps
  rw [ite_eq_right hiH] at h18; sym => fsteps_nogrp; ftactic =>
  refine wpRoInd_call_m hTg hTgM h18 fun ⟨tgH, ⟨⟩⟩ m19 h19 => ?_
  clear h18 hTg hTgM; dsimp only at h19 ⊢
  by_cases htH : tgH ≠ 4#32; · rw [ite_eq_left htH] at h19; sym => fsteps
  rw [ite_eq_right htH] at h19; have htHe : tgH = 4#32 := Classical.not_not.mp htH; subst htHe
  sym => fsteps_nogrp; ftactic =>
  refine wpRoInd_call_m hGt hGtM h19 fun ⟨us, ⟨⟩⟩ m20 h20 => ?_
  clear h19; dsimp only at h20 ⊢
  by_cases hus : us ≠ 1#64; · rw [ite_eq_left hus] at h20; sym => fsteps
  rw [ite_eq_right hus] at h20; have hus1 : us = 1#64 := Classical.not_not.mp hus; subst hus1
  sym => fsteps_nogrp; ftactic =>
  refine wpRoInd_call_m hGt hGtM h20 fun ⟨hNm, ⟨⟩⟩ m21 h21 => ?_
  clear h20 hGt hGtM; sym => fsteps_nogrp; ftactic =>
  refine wpRoInd_call_m hTf hTfM h21 fun ⟨idx, ⟨⟩⟩ m22 h22 => ?_
  clear h21 hTf hTfM; dsimp only at h22 ⊢
  by_cases hge : idx.ult numEntries = false
  · rw [ite_eq_left hge] at h22
    have hule : numEntries.ule idx = true := by
      simp only [BitVec.ult, decide_eq_false_iff_not] at hge
      simp only [BitVec.ule, decide_eq_true_eq]; omega
    sym => fsteps
  · rw [ite_eq_right hge] at h22
    have hlt : idx.ult numEntries = true := by cases h : idx.ult numEntries <;> simp_all
    have hule : numEntries.ule idx = false := by
      simp only [BitVec.ult, decide_eq_true_eq] at hlt
      simp only [BitVec.ule, decide_eq_false_iff_not]; omega
    rcases h22 with ⟨oldI, Ro, hmO, hk23⟩
    sym => fsteps_nogrp; ftactic =>
      rename_i m23 hm23
      obtain ⟨maxW, Rt, hmT, hExt⟩ := hk23 m23 (by framecalc using hm23)
      have hmaxLoad : loadVal (roLoadMem ro.mem m23) i64 (tbl + idx * 40#64 + 24#64) = some maxW :=
        roLoad_cell64 hmT
      sym => fsteps_nogrp; ftactic =>
      refine FC.Head.head_wpRoInd_load rfl hmaxLoad ?_
      exact wpRoInd_call_m hEx hExM hExt fun _ _ hq => hq

/-! ### 2.4 Expression Builders & Proof Checker WPs -/

@[expose] def lkSfNbMkAppBorrowedNatSpec
    (S_inc : Spec [i64] []) (S_mkLit : Spec [i64, i64] [i64])
    (S_app : Spec [i64, i64, i64] [i64]) : Spec [i64, i64, i64] [i64] :=
  fun (rt, head, natObj, ()) m Q _ =>
    lkCps S_inc (natObj, ()) (fun () m1 =>
    lkCps S_mkLit (rt, natObj, ()) (fun (lit, ()) m2 =>
      if lit = 0#64 then Q (0#64, ()) m2
      else lkCps S_inc (head, ()) (fun () m3 =>
        lkCps S_app (rt, head, lit, ()) Q m3) m2) m1) m

theorem lk_sf_nb_mk_app_borrowed_nat_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_inc : Spec [i64] []} {S_mkLit : Spec [i64, i64] [i64]} {S_app : Spec [i64, i64, i64] [i64]}
    (hInM : SpecMono S_inc) (hMlM : SpecMono S_mkLit) (hApM : SpecMono S_app)
    (hInc : Γ.Has "lk_inc" S_inc) (hMl : Γ.Has "lk_cpp0_mk_nat_lit_expr" S_mkLit)
    (hAp : Γ.Has "lk_expr_mk_app" S_app) :
    ∀ xs m Q X, lkSfNbMkAppBorrowedNatSpec S_inc S_mkLit S_app xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_nb_mk_app_borrowed_nat.body xs m Q X := by
  dsimp [lk_sf_nb_mk_app_borrowed_nat]; rintro ⟨rt, head, natObj, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_sf_nb_mk_app_borrowed_nat_body
  dsimp only [lkSfNbMkAppBorrowedNatSpec] at h
  refine wpRoInd_call_m hInc hInM h fun () m1 h1 => ?_
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hMl hMlM h1 fun ⟨lit, ⟨⟩⟩ m2 h2 => ?_
  dsimp only at h2 ⊢
  by_cases hl0 : lit = 0#64; · rw [ite_eq_left hl0] at h2; subst hl0; sym => fsteps
  rw [ite_eq_right hl0] at h2; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hInc hInM h2 fun () m3 h3 => ?_
  sym => fsteps; ftactic =>
  exact wpRoInd_call_m hAp hApM h3 fun _ _ hq => hq

@[expose] def lkSfNbMkU64ExprSpec
    (S_nat : Spec [i64, i64] [i64]) (S_mkLit : Spec [i64, i64] [i64])
    (S_inc : Spec [i64] []) (S_app : Spec [i64, i64, i64] [i64]) :
    Spec [i64, i64, i64] [i64] :=
  fun (rt, head, rc, ()) m Q _ =>
    lkCps S_nat (rt, rc, ()) (fun (rcNat, ()) m1 =>
      if rcNat = 0#64 then Q (0#64, ()) m1
      else lkCps S_mkLit (rt, rcNat, ()) (fun (rcLit, ()) m2 =>
        if rcLit = 0#64 then Q (0#64, ()) m2
        else lkCps S_inc (head, ()) (fun () m3 =>
          lkCps S_app (rt, head, rcLit, ()) Q m3) m2) m1) m

theorem lk_sf_nb_mk_u64_expr_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_nat : Spec [i64, i64] [i64]} {S_mkLit : Spec [i64, i64] [i64]}
    {S_inc : Spec [i64] []} {S_app : Spec [i64, i64, i64] [i64]}
    (hNaM : SpecMono S_nat) (hMlM : SpecMono S_mkLit)
    (hInM : SpecMono S_inc) (hApM : SpecMono S_app)
    (hNat : Γ.Has "lk_nat_from_u64" S_nat) (hMl : Γ.Has "lk_cpp0_mk_nat_lit_expr" S_mkLit)
    (hInc : Γ.Has "lk_inc" S_inc) (hAp : Γ.Has "lk_expr_mk_app" S_app) :
    ∀ xs m Q X, lkSfNbMkU64ExprSpec S_nat S_mkLit S_inc S_app xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_nb_mk_u64_expr.body xs m Q X := by
  dsimp [lk_sf_nb_mk_u64_expr]; rintro ⟨rt, head, rc, ⟨⟩⟩ m Q X h
  unfold Func.wpRoInd lk_sf_nb_mk_u64_expr_body; dsimp only [lkSfNbMkU64ExprSpec] at h
  refine wpRoInd_call_m hNat hNaM h fun ⟨rcNat, ⟨⟩⟩ m1 h1 => ?_
  dsimp only at h1 ⊢
  by_cases hn0 : rcNat = 0#64; · rw [ite_eq_left hn0] at h1; subst hn0; sym => fsteps
  rw [ite_eq_right hn0] at h1; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hMl hMlM h1 fun ⟨rcLit, ⟨⟩⟩ m2 h2 => ?_
  dsimp only at h2 ⊢
  by_cases hl0 : rcLit = 0#64; · rw [ite_eq_left hl0] at h2; subst hl0; sym => fsteps
  rw [ite_eq_right hl0] at h2; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hInc hInM h2 fun () m3 h3 => ?_
  sym => fsteps; ftactic =>
  exact wpRoInd_call_m hAp hApM h3 fun _ _ hq => hq

@[expose] def lkSfNbMkExpectedTypeSpec
    (S_mkBNat : Spec [i64, i64, i64] [i64]) (S_mkU64 : Spec [i64, i64, i64] [i64])
    (S_inc : Spec [i64] []) (S_dec : Spec [i64, i64] [i32])
    (S_app : Spec [i64, i64, i64] [i64]) : Spec [i64, i64, i64] [i64] :=
  fun (rt, nctx, trig, ()) m Q _ =>
    ∃ (singHeads idx singH : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 (nctx + 48#64) singHeads ⋆ cell64 trig idx ⋆
       cell64 (singHeads + idx * 8#64) singH ⋆ R0) m ∧
      if singH = 0#64 then Q (0#64, ()) m
      else ∃ (sbaH b0N : BitVec 64) (R1 : Mem 64 → Prop),
        (cell64 (nctx + 56#64) sbaH ⋆ cell64 (trig + 8#64) b0N ⋆ R1) m ∧
        lkCps S_mkBNat (rt, sbaH, b0N, ()) (fun (eB0, ()) m1 =>
          if eB0 = 0#64 then Q (0#64, ()) m1
          else ∃ (sbaH1 b1N : BitVec 64) (R2 : Mem 64 → Prop),
            (cell64 (nctx + 56#64) sbaH1 ⋆ cell64 (trig + 16#64) b1N ⋆ R2) m1 ∧
            lkCps S_mkBNat (rt, sbaH1, b1N, ()) (fun (eB1, ()) m2 =>
              if eB1 = 0#64 then lkCps S_dec (rt, eB0, ()) (fun _ m3 => Q (0#64, ()) m3) m2
              else ∃ (zbaH wc : BitVec 64) (R3 : Mem 64 → Prop),
                (cell64 (nctx + 64#64) zbaH ⋆ cell64 (trig + 40#64) wc ⋆ R3) m2 ∧
                lkCps S_mkU64 (rt, zbaH, wc, ()) (fun (eB2, ()) m3 =>
                  if eB2 = 0#64 then
                    lkCps S_dec (rt, eB1, ()) (fun _ m4 =>
                    lkCps S_dec (rt, eB0, ()) (fun _ m5 => Q (0#64, ()) m5) m4) m3
                  else lkCps S_inc (singH, ()) (fun () m4 =>
                    lkCps S_app (rt, singH, eB0, ()) (fun (a1, ()) m5 =>
                      if a1 = 0#64 then
                        lkCps S_dec (rt, eB2, ()) (fun _ m6 =>
                        lkCps S_dec (rt, eB1, ()) (fun _ m7 =>
                        lkCps S_dec (rt, 1#64, ()) (fun _ m8 => Q (0#64, ()) m8) m7) m6) m5
                      else lkCps S_app (rt, a1, eB1, ()) (fun (a2, ()) m6 =>
                        if a2 = 0#64 then
                          lkCps S_dec (rt, eB2, ()) (fun _ m7 =>
                          lkCps S_dec (rt, 1#64, ()) (fun _ m8 =>
                          lkCps S_dec (rt, 1#64, ()) (fun _ m9 => Q (0#64, ()) m9) m8) m7) m6
                        else lkCps S_app (rt, a2, eB2, ()) (fun (a3, ()) m7 =>
                          lkCps S_dec (rt, 1#64, ()) (fun _ m8 =>
                          lkCps S_dec (rt, 1#64, ()) (fun _ m9 =>
                          lkCps S_dec (rt, 1#64, ()) (fun _ m10 => Q (a3, ()) m10) m9) m8) m7)
                          m6) m5) m4) m3) m2) m1) m

theorem lk_sf_nb_mk_expected_type_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_mkBNat : Spec [i64, i64, i64] [i64]} {S_mkU64 : Spec [i64, i64, i64] [i64]}
    {S_inc : Spec [i64] []} {S_dec : Spec [i64, i64] [i32]}
    {S_app : Spec [i64, i64, i64] [i64]}
    (hBnM : SpecMono S_mkBNat) (hU6M : SpecMono S_mkU64)
    (hInM : SpecMono S_inc) (hDeM : SpecMono S_dec) (hApM : SpecMono S_app)
    (hBn : Γ.Has "lk_sf_nb_mk_app_borrowed_nat" S_mkBNat)
    (hU6 : Γ.Has "lk_sf_nb_mk_u64_expr" S_mkU64)
    (hInc : Γ.Has "lk_inc" S_inc) (hDec : Γ.Has "lk_dec" S_dec)
    (hApp : Γ.Has "lk_expr_mk_app" S_app) :
    ∀ xs m Q X, lkSfNbMkExpectedTypeSpec S_mkBNat S_mkU64 S_inc S_dec S_app xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_nb_mk_expected_type.body xs m Q X := by
  dsimp [lk_sf_nb_mk_expected_type]; rintro ⟨rt, nctx, trig, ⟨⟩⟩ m Q X ⟨sHds, idx, sH, R0, hm0, hbr⟩
  unfold Func.wpRoInd lk_sf_nb_mk_expected_type_body
  by_cases hsh : sH = 0#64
  · rw [ite_eq_left hsh] at hbr; subst hsh; sym => fsteps
  · rw [ite_eq_right hsh] at hbr; rcases hbr with ⟨sbaH, b0N, R1, hm1, h0⟩
    sym => fsteps; ftactic =>
      refine wpRoInd_call_m hBn hBnM h0 fun ⟨eB0, ⟨⟩⟩ m1 h1 => ?_
      clear hm0 hm1; dsimp only at h1 ⊢
      by_cases hb0 : eB0 = 0#64; · rw [ite_eq_left hb0] at h1; subst hb0; sym => fsteps
      rw [ite_eq_right hb0] at h1; rcases h1 with ⟨sbaH1, b1N, R2, hm2, h1b⟩
      sym => fsteps; ftactic =>
        refine wpRoInd_call_m hBn hBnM h1b fun ⟨eB1, ⟨⟩⟩ m2 h2 => ?_
        clear hm2; dsimp only at h2 ⊢
        by_cases hb1 : eB1 = 0#64
        · rw [ite_eq_left hb1] at h2; subst hb1; sym => fsteps; ftactic =>
            exact wpRoInd_call_m hDec hDeM h2 fun _ _ hq => by sym => fsteps
        · rw [ite_eq_right hb1] at h2; rcases h2 with ⟨zbaH, wc, R3, hm3, h2b⟩
          sym => fsteps; ftactic =>
            refine wpRoInd_call_m hU6 hU6M h2b fun ⟨eB2, ⟨⟩⟩ m3 h3 => ?_
            clear hm3; dsimp only at h3 ⊢
            by_cases hb2 : eB2 = 0#64
            · rw [ite_eq_left hb2] at h3; subst hb2; sym => fsteps; ftactic =>
                refine wpRoInd_call_m hDec hDeM h3 fun _ m4 h4 => ?_
                sym => fsteps; ftactic =>
                  exact wpRoInd_call_m hDec hDeM h4 fun _ _ hq => by sym => fsteps
            · rw [ite_eq_right hb2] at h3; sym => fsteps; ftactic =>
                refine wpRoInd_call_m hInc hInM h3 fun () m4 h4 => ?_
                sym => fsteps; ftactic =>
                  refine wpRoInd_call_m hApp hApM h4 fun ⟨a1, ⟨⟩⟩ m5 h5 => ?_
                  dsimp only at h5 ⊢
                  by_cases ha1 : a1 = 0#64
                  · rw [ite_eq_left ha1] at h5; subst ha1; sym => fsteps; ftactic =>
                      refine wpRoInd_call_m hDec hDeM h5 fun _ m6 h6 => ?_
                      sym => fsteps; ftactic =>
                        refine wpRoInd_call_m hDec hDeM h6 fun _ m7 h7 => ?_
                        sym => fsteps; ftactic =>
                          exact wpRoInd_call_m hDec hDeM h7 fun _ _ hq => by sym => fsteps
                  · rw [ite_eq_right ha1] at h5; sym => fsteps; ftactic =>
                      refine wpRoInd_call_m hApp hApM h5 fun ⟨a2, ⟨⟩⟩ m6 h6 => ?_
                      dsimp only at h6 ⊢
                      by_cases ha2 : a2 = 0#64
                      · rw [ite_eq_left ha2] at h6; subst ha2; sym => fsteps; ftactic =>
                          refine wpRoInd_call_m hDec hDeM h6 fun _ m7 h7 => ?_
                          sym => fsteps; ftactic =>
                            refine wpRoInd_call_m hDec hDeM h7 fun _ m8 h8 => ?_
                            sym => fsteps; ftactic =>
                              exact wpRoInd_call_m hDec hDeM h8 fun _ _ hq => by sym => fsteps
                      · rw [ite_eq_right ha2] at h6; sym => fsteps; ftactic =>
                          refine wpRoInd_call_m hApp hApM h6 fun ⟨a3, ⟨⟩⟩ m7 h7 => ?_
                          sym => fsteps; ftactic =>
                            refine wpRoInd_call_m hDec hDeM h7 fun _ m8 h8 => ?_
                            sym => fsteps; ftactic =>
                              refine wpRoInd_call_m hDec hDeM h8 fun _ m9 h9 => ?_
                              sym => fsteps; ftactic =>
                                exact wpRoInd_call_m hDec hDeM h9 fun _ _ hq => by sym => fsteps

@[expose] def lkSfNbCheckProofSpec
    (S_mkExp : Spec [i64, i64, i64] [i64]) (S_fp : Spec [i64, i64, i64, i64, i64] [i32])
    (S_sync : Spec [i64, i64] [])
    (S_mal : Spec [i64, i64] [i64]) (S_free : Spec [i64, i64] [])
    (S_tcInit : Spec [i64, i64, i32, i64, i64, i64] []) (S_tcDest : Spec [i64] [])
    (S_chk : Spec [i64, i64, i64] [i64]) (S_deq : Spec [i64, i64, i64] [i32])
    (S_dec : Spec [i64, i64] [i32]) : Spec [i64, i64, i64] [i32] :=
  fun (rt, wctx, nctx, ()) m Q _ =>
    ∃ (env trBuf : BitVec 64) (R0 : Mem 64 → Prop),
      (cell64 wctx env ⋆ cell64 (nctx + 40#64) trBuf ⋆ R0) m ∧
      lkCps S_mkExp (rt, nctx, trBuf, ()) (fun (expTy, ()) m4 =>
        if expTy = 0#64 then sfPropOomToWctx wctx 15#32 m4 fun m5 => Q (0#32, ()) m5
        else ∃ (proofE4 : BitVec 64) (Rp4 : Mem 64 → Prop),
          (cell64 (trBuf + 48#64) proofE4 ⋆ Rp4) m4 ∧
          lkCps S_fp (rt, 0#64, env, proofE4, expTy, ()) (fun (fp, ()) m4b =>
            if fp ≠ 0#32 then
              lkCps S_dec (rt, expTy, ()) (fun _ m4c => Q (1#32, ()) m4c) m4b
            else ∃ (tcSt4 : BitVec 64) (Rs4 : Mem 64 → Prop),
              (cell64 nctx tcSt4 ⋆ Rs4) m4b ∧
              lkCps S_sync (tcSt4, env, ()) (fun () m5 =>
              lkCps S_mal (rt, 120#64, ()) (fun (tcRaw, ()) m6 =>
                if tcRaw = 0#64 then
                  sfPropOomToWctx wctx 15#32 m6 fun m7 =>
                    lkCps S_dec (rt, expTy, ()) (fun _ m8 => Q (0#32, ()) m8) m7
                else ∃ (mrd6 fl6 : BitVec 64) (Rm6 : Mem 64 → Prop),
                  (cell64 (nctx + 80#64) mrd6 ⋆ cell64 (nctx + 88#64) fl6 ⋆ Rm6) m6 ∧
                  lkCps S_tcInit (tcRaw, tcSt4, 1#32, mrd6, fl6, 0#64, ()) (fun () m7 =>
                    ∃ (proofE7 : BitVec 64) (Rp7 : Mem 64 → Prop),
                      (cell64 (trBuf + 48#64) proofE7 ⋆ Rp7) m7 ∧
                    lkCps S_chk (tcRaw, proofE7, 1#64, ()) (fun (infTy, ()) m8 =>
                      ∃ (chkErr : BitVec 32) (Rc8 : Mem 64 → Prop),
                        (cell (t := i32) (tcRaw + 72#64) chkErr ⋆ Rc8) m8 ∧
                        if infTy = 0#64 ∨ chkErr ≠ 0#32 then
                          let kFail (m8b : Mem 64) : Prop :=
                            lkCps S_tcDest (tcRaw, ()) (fun () m9 =>
                            lkCps S_free (rt, tcRaw, ()) (fun () m10 =>
                              sfPropOomToWctx wctx chkErr m10 fun m11 =>
                                lkCps S_dec (rt, expTy, ())
                                  (fun _ m12 => Q (0#32, ()) m12) m11) m9) m8b
                          if infTy ≠ 0#64 then
                            lkCps S_dec (rt, infTy, ()) (fun _ m8b => kFail m8b) m8
                          else kFail m8
                        else lkCps S_deq (tcRaw, infTy, expTy, ()) (fun (deq, ()) m9 =>
                          ∃ (deqErr : BitVec 32) (Rd9 : Mem 64 → Prop),
                            (cell (t := i32) (tcRaw + 72#64) deqErr ⋆ Rd9) m9 ∧
                          lkCps S_dec (rt, infTy, ()) (fun _ m10 =>
                          lkCps S_tcDest (tcRaw, ()) (fun () m11 =>
                          lkCps S_free (rt, tcRaw, ()) (fun () m12 =>
                            if deq ≠ 1#32 ∨ deqErr ≠ 0#32 then
                              sfPropOomToWctx wctx deqErr m12 fun m13 =>
                                lkCps S_dec (rt, expTy, ()) (fun _ m14 => Q (0#32, ()) m14) m13
                            else lkCps S_dec (rt, expTy, ()) (fun _ m13 => Q (1#32, ()) m13) m12)
                            m11) m10) m9) m8) m7) m6) m5) m4b) m4) m

theorem lk_sf_nb_check_proof_wp (ro : RoState) (Γ : Env) (Ψ : CodeSpecEnv)
    {S_mkExp : Spec [i64, i64, i64] [i64]} {S_fp : Spec [i64, i64, i64, i64, i64] [i32]}
    {S_sync : Spec [i64, i64] []}
    {S_mal : Spec [i64, i64] [i64]} {S_free : Spec [i64, i64] []}
    {S_tcInit : Spec [i64, i64, i32, i64, i64, i64] []} {S_tcDest : Spec [i64] []}
    {S_chk : Spec [i64, i64, i64] [i64]} {S_deq : Spec [i64, i64, i64] [i32]}
    {S_dec : Spec [i64, i64] [i32]}
    (hMeM : SpecMono S_mkExp) (hFpM : SpecMono S_fp) (hSyM : SpecMono S_sync)
    (hMaM : SpecMono S_mal) (hFrM : SpecMono S_free) (hTiM : SpecMono S_tcInit)
    (hTdM : SpecMono S_tcDest) (hCkM : SpecMono S_chk) (hDqM : SpecMono S_deq)
    (hDeM : SpecMono S_dec)
    (hMkExp : Γ.Has "lk_sf_nb_mk_expected_type" S_mkExp)
    (hFp : Γ.Has "lk_env_const_proof_fastpath" S_fp)
    (hSync : Γ.Has "lk_sf_sync_ctx_env" S_sync)
    (hMal : Γ.Has "c0_mheap_malloc" S_mal) (hFree : Γ.Has "c0_mheap_free" S_free)
    (hTcInit : Γ.Has "lk_tc_init" S_tcInit) (hTcDest : Γ.Has "lk_tc_destroy" S_tcDest)
    (hNil : Γ.Has "lk_list_nil" lkSfListNilSpec)
    (hChk : Γ.Has "lk_tc_check" S_chk) (hDeq : Γ.Has "lk_tc_is_def_eq" S_deq)
    (hDec : Γ.Has "lk_dec" S_dec) :
    ∀ xs m Q X, lkSfNbCheckProofSpec S_mkExp S_fp S_sync S_mal S_free S_tcInit S_tcDest
        S_chk S_deq S_dec xs m Q X →
      Func.wpRoInd ro Γ Ψ lk_sf_nb_check_proof.body xs m Q X := by
  dsimp [lk_sf_nb_check_proof]; rintro ⟨rt, wctx, nctx, ⟨⟩⟩ m Q X ⟨env, trBuf, R0, hm0, hMk⟩
  unfold Func.wpRoInd lk_sf_nb_check_proof_body
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hMkExp hMeM hMk fun ⟨expTy, ⟨⟩⟩ m4 h4 => ?_
  clear hMk hm0; dsimp only at h4 ⊢
  by_cases hex : expTy = 0#64
  · rw [ite_eq_left hex] at h4; subst hex
    dsimp only [sfPropOomToWctx] at h4; simp only [↓reduceIte] at h4
    rcases h4 with ⟨_, _, _, _⟩; sym => fsteps; ftactic => framecalc
  rw [ite_eq_right hex] at h4; rcases h4 with ⟨proofE4, Rp4, hmp4, hFpCall⟩
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hFp hFpM hFpCall fun ⟨fp, ⟨⟩⟩ m4b h4b => ?_
  clear hFpCall hmp4; dsimp only at h4b ⊢
  by_cases hfp : fp ≠ 0#32
  · rw [ite_eq_left hfp] at h4b; sym => fsteps; ftactic =>
      exact wpRoInd_call_m hDec hDeM h4b fun _ _ hq => by sym => fsteps
  rw [ite_eq_right hfp] at h4b
  have hfp0 : fp = 0#32 := Classical.not_not.mp hfp; subst hfp0
  rcases h4b with ⟨tcSt4, Rs4, hms4, hSy⟩
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hSync hSyM hSy fun _ m5 h5 => ?_
  clear hSy hms4; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hMal hMaM h5 fun ⟨tcRaw, ⟨⟩⟩ m6 h6 => ?_
  clear h5; dsimp only at h6 ⊢
  by_cases htrw : tcRaw = 0#64
  · rw [ite_eq_left htrw] at h6; subst htrw
    dsimp only [sfPropOomToWctx] at h6; simp only [↓reduceIte] at h6
    rcases h6 with ⟨_, _, _, hkw⟩; sym => fsteps; ftactic =>
      rename_i m7 hm7
      exact wpRoInd_call_m hDec hDeM (hkw m7 (by framecalc using hm7))
        fun _ _ hq => by sym => fsteps
  rw [ite_eq_right htrw] at h6; rcases h6 with ⟨mrd6, fl6, Rm6, hmm6, hTi⟩
  sym => fsteps; ftactic =>
  refine wpRoInd_call_m hTcInit hTiM hTi fun _ m7 h7 => ?_
  rcases h7 with ⟨pE7, Rp7, hmp7, hCk⟩
  clear hTi hmm6; sym => fsteps; ftactic =>
  refine ⟨fun r m7' => r = (1#64, ()) ∧ m7' = m7, fun _ _ _ _ => False,
    hNil _ _ _ _ ⟨rfl, rfl⟩, ?_, fun _ _ _ _ h => False.elim h⟩
  rintro ⟨nl, ⟨⟩⟩ m7' ⟨hnl, rfl⟩; injection hnl with hnl; subst hnl
  refine wpRoInd_call_m hChk hCkM hCk fun ⟨infTy, ⟨⟩⟩ m8 ⟨cErr, Rc8, hmc8, hcBr⟩ => ?_
  clear hCk hmp7 hMkExp hFp hSync hMal hTcInit hNil hChk hMeM hFpM hSyM hMaM hTiM hCkM
  dsimp only at hcBr ⊢
  by_cases hcf : infTy = 0#64 ∨ cErr ≠ 0#32
  · rw [ite_eq_left hcf] at hcBr; clear hDeq hDqM
    by_cases hinf0 : infTy = 0#64
    · subst hinf0; simp only [not_true_eq_false, ↓reduceIte] at hcBr
      sym => fsteps; ftactic =>
      refine wpRoInd_call_m hTcDest hTdM hcBr fun _ m9 h9 => ?_
      clear hcBr; sym => fsteps; ftactic =>
      refine wpRoInd_call_m hFree hFrM h9 fun _ m10 h10 => ?_
      clear h9 hTcDest hTdM hFree hFrM
      rintro ⟨_Joom, ⟨⟩⟩ ⟨hJoom, _⟩; dsimp only [Blocks.get] at hJoom
      have hDecRet : ∀ m11, lkCps (as := [i64, i64]) (bs := [i32]) S_dec (rt, expTy, PUnit.unit)
          (fun _ m12 => Q (0#32, PUnit.unit) m12) m11 → _Joom () m11 := fun m11 h11 =>
        hJoom () m11 (wpRoInd_call_m hDec hDeM h11 fun _ _ hq => by sym => fsteps)
      clear hJoom hDec hDeM; dsimp only [sfPropOomToWctx] at h10
      by_cases hce15 : cErr = 15#32
      · rw [ite_eq_left hce15] at h10; subst hce15
        rcases h10 with ⟨_, _, _, hkw⟩; sym => fsteps; ftactic =>
          rename_i m11 hm11; exact hkw m11 (by framecalc using hm11)
      · rw [ite_eq_right hce15] at h10
        have hgo := hDecRet m10 h10; clear hDecRet; sym => fsteps
    · have hce0 : cErr ≠ 0#32 := hcf.resolve_left hinf0
      simp only [hinf0, not_false_eq_true, ↓reduceIte] at hcBr
      sym => fsteps; ftactic =>
      refine wpRoInd_call_m hDec hDeM hcBr fun _ m8b h8b => ?_
      clear hcBr; sym => fsteps; ftactic =>
      refine wpRoInd_call_m hTcDest hTdM h8b fun _ m9 h9 => ?_
      clear h8b; sym => fsteps; ftactic =>
      refine wpRoInd_call_m hFree hFrM h9 fun _ m10 h10 => ?_
      clear h9 hTcDest hTdM hFree hFrM
      rintro ⟨_Joom, ⟨⟩⟩ ⟨hJoom, _⟩; dsimp only [Blocks.get] at hJoom
      have hDecRet : ∀ m11, lkCps (as := [i64, i64]) (bs := [i32]) S_dec (rt, expTy, PUnit.unit)
          (fun _ m12 => Q (0#32, PUnit.unit) m12) m11 → _Joom () m11 := fun m11 h11 =>
        hJoom () m11 (wpRoInd_call_m hDec hDeM h11 fun _ _ hq => by sym => fsteps)
      clear hJoom hDec hDeM; dsimp only [sfPropOomToWctx] at h10
      by_cases hce15 : cErr = 15#32
      · rw [ite_eq_left hce15] at h10; subst hce15
        rcases h10 with ⟨_, _, _, hkw⟩; sym => fsteps; ftactic =>
          rename_i m11 hm11; exact hkw m11 (by framecalc using hm11)
      · rw [ite_eq_right hce15] at h10
        have hgo := hDecRet m10 h10; clear hDecRet; sym => fsteps
  rw [ite_eq_right hcf] at hcBr
  have ⟨hinf0, hcEn⟩ := not_or.mp hcf
  have hcE0 : cErr = 0#32 := Classical.not_not.mp hcEn; subst hcE0
  clear hcf hcEn; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hDeq hDqM hcBr fun ⟨deq, ⟨⟩⟩ m9 ⟨dErr, Rd9, hmd9, hDc9⟩ => ?_
  clear hcBr hmc8 hinf0 hDeq hDqM; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hDec hDeM hDc9 fun _ m10 h10 => ?_
  clear hDc9 hmd9; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hTcDest hTdM h10 fun _ m11 h11 => ?_
  clear h10 hTcDest hTdM; sym => fsteps; ftactic =>
  refine wpRoInd_call_m hFree hFrM h11 fun _ m12 h12 => ?_
  clear h11 hFree hFrM
  by_cases hdf : deq ≠ 1#32 ∨ dErr ≠ 0#32
  · rw [ite_eq_left hdf] at h12; dsimp only [sfPropOomToWctx] at h12
    rintro ⟨_Jdeq, ⟨⟩⟩ ⟨hJdeq, _⟩; dsimp only [Blocks.get] at hJdeq
    have hGo : _Jdeq () m12 := by
      apply hJdeq
      rintro ⟨_Joom, ⟨⟩⟩ ⟨hJoom, _⟩; dsimp only [Blocks.get] at hJoom
      have hDecRet : ∀ m13, lkCps (as := [i64, i64]) (bs := [i32]) S_dec (rt, expTy, PUnit.unit)
          (fun _ m14 => Q (0#32, PUnit.unit) m14) m13 → _Joom () m13 := fun m13 h13 =>
        hJoom () m13 (wpRoInd_call_m hDec hDeM h13 fun _ _ hq => by sym => fsteps)
      clear hJoom hDec hDeM
      by_cases hde15 : dErr = 15#32
      · rw [ite_eq_left hde15] at h12; subst hde15
        rcases h12 with ⟨_, _, _, hkw⟩; sym => fsteps; ftactic =>
          rename_i m13 hm13; exact hkw m13 (by framecalc using hm13)
      · rw [ite_eq_right hde15] at h12
        have hgo := hDecRet m12 h12; clear hDecRet; sym => fsteps
    clear hJdeq h12
    by_cases hd1 : deq = 1#32
    · subst hd1; have hde0 : dErr ≠ 0#32 := hdf.resolve_left (by decide); sym => fsteps
    · sym => fsteps
  rw [ite_eq_right hdf] at h12
  have ⟨hd1n, hdEn⟩ := not_or.mp hdf
  have hd1 : deq = 1#32 := Classical.not_not.mp hd1n
  have hdE0 : dErr = 0#32 := Classical.not_not.mp hdEn
  subst hd1; subst hdE0; sym => fsteps; ftactic =>
    exact wpRoInd_call_m hDec hDeM h12 fun _ _ hq => by sym => fsteps


end

private theorem lkSfNativeBinWpCore_std3_bundle : True := by
  let _ := @NativeBinEntryVal
  let _ := @lkSfNativeBinEntryMem
  let _ := @lkSfNativeBinTableMem
  let _ := @lkSfNativeBinTrigMem
  let _ := @lkSfNativeBinCtxMem
  let _ := @lkSfNativeBinTableMem_split
  let _ := @nativeBinEntryRodataItems
  let _ := @rodataMemAt_extract_nativeBinTable
  let _ := @lkSfNbStrEqSliceSpec
  let _ := @lk_sf_nb_ro_str_eq_slice_wp
  let _ := @findSegStartPure
  let _ := @lkSfNbFindSegStartSpec
  let _ := @lk_sf_nb_find_seg_start_wp
  let _ := @lkSfNbRoNameEqLoopSpec
  let _ := @lkSfNbRoNameEqDottedSpec
  let _ := @lk_sf_nb_ro_name_eq_dotted_wp
  let _ := @lkSfNbTableFindLoopSpec
  let _ := @lkSfNbTableFindSpec
  let _ := @lk_sf_nb_table_find_wp
  let _ := @lkSfNbZeroBytesSpec
  let _ := @lkSfNbZeroBytesSpec_mono
  let _ := @lk_sf_nb_zero_bytes_wp
  let _ := @lkSfNbExtractArgsSpec
  let _ := @lk_sf_nb_extract_args_wp
  let _ := @lkSfNbRecognizeTriggerSpec
  let _ := @lk_sf_nb_recognize_trigger_wp
  let _ := @lkSfNbMkAppBorrowedNatSpec
  let _ := @lk_sf_nb_mk_app_borrowed_nat_wp
  let _ := @lkSfNbMkU64ExprSpec
  let _ := @lk_sf_nb_mk_u64_expr_wp
  let _ := @lkSfNbMkExpectedTypeSpec
  let _ := @lk_sf_nb_mk_expected_type_wp
  let _ := @lkSfNbCheckProofSpec
  let _ := @lk_sf_nb_check_proof_wp
  trivial

#assert_std3 lkSfNativeBinWpCore_std3_bundle

end LeanQbe.T.Examples.LeanKernel.SingleFile.NativeBinWpCore
