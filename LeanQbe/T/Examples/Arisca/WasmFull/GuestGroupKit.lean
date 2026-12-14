/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.MainCertSegApi
public import LeanQbe.T.MainCertScc
import LeanQbe.T.FlatLemmas

/-!
# Hierarchical Group Linking Kit for Large Wasm Guests (`Arisca.WasmFull.GuestGroupKit`)

Arch-neutral (`0` `Amd64`/`Arm64`/`Kraken` imports, `<= std3`) helpers splitting
`checkChunksExt`, `checkChunksCalls`, `fnNameOk`, and `progSmall` size bounds across
independent parallel group modules `G0..Gk`, avoiding single-file `checkChunksCalls` /
`progSmall` kernel memory spikes during multi-hundred-function Wasm guest assembly.
-/

set_option autoImplicit false

public section

namespace LeanQbe.T.Examples.Arisca.WasmFull.GuestGroupKit

open LeanQbe.T

/-- Accumulated `SigEntry` table after `checkChunksCalls` walks `cs`, newest-chunk-first. -/
@[expose] def chunksNextSigs {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat}
    (acc : List SigEntry) : List (Chunk T lt exits nX) → List SigEntry
  | [] => acc
  | c :: cs => chunksNextSigs (c.fns.map Fn.sig ++ acc) cs

theorem checkChunksCalls_append {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat} :
    ∀ (acc : List SigEntry) (cs₁ cs₂ : List (Chunk T lt exits nX)),
      checkChunksCalls exits acc (cs₁ ++ cs₂) =
        (checkChunksCalls exits acc cs₁ && checkChunksCalls exits (chunksNextSigs acc cs₁) cs₂)
  | _, [], _ => rfl
  | acc, c :: cs₁, cs₂ => by
      dsimp only [List.cons_append, checkChunksCalls, chunksNextSigs]
      rw [checkChunksCalls_append (c.fns.map Fn.sig ++ acc) cs₁ cs₂, Bool.and_assoc]

theorem list_all_flatten {α : Type _} (p : α → Bool) :
    ∀ (gs : List (List α)), (∀ g ∈ gs, g.all p = true) → gs.flatten.all p = true
  | [], _ => rfl
  | g :: gs, h => by
      dsimp only [List.flatten_cons]
      rw [List.all_append, Bool.and_eq_true]
      exact ⟨h g (List.mem_cons_self),
        list_all_flatten p gs fun x hx => h x (List.mem_cons_of_mem _ hx)⟩

private theorem sum_map_flatten_lt {D : Type _} (sz : D → Nat) :
    ∀ (gs : List (List D)),
      (∀ g ∈ gs, (g.map sz).sum < 2 ^ 56) →
      (gs.flatten.map sz).sum ≤ gs.length * 2 ^ 56
  | [], _ => by simp
  | g :: gs, h => by
      dsimp only [List.flatten_cons, List.length_cons]
      rw [List.map_append, List.sum_append]
      have hg : (g.map sz).sum < 2 ^ 56 := h g (List.mem_cons_self)
      have hgs := sum_map_flatten_lt sz gs fun x hx => h x (List.mem_cons_of_mem _ hx)
      have hmul : (gs.length + 1) * 2 ^ 56 = gs.length * 2 ^ 56 + 2 ^ 56 :=
        Nat.add_one_mul gs.length (2 ^ 56)
      omega

theorem decide_sum_lt_pow64_of_groups {D : Type _} (sz : D → Nat)
    (gs : List (List D))
    (hgs : ∀ g ∈ gs, (g.map sz).sum < 2 ^ 56)
    (hlen : gs.length ≤ 16) :
    decide ((gs.flatten.map sz).sum < 2 ^ 64) = true := by
  have hsum := sum_map_flatten_lt sz gs hgs
  have hlt : (gs.flatten.map sz).sum < 2 ^ 64 := by
    have hmul : gs.length * 2 ^ 56 ≤ 16 * 2 ^ 56 := Nat.mul_le_mul_right (2 ^ 56) hlen
    omega
  exact decide_eq_true hlt

theorem chunksFns_map_allChunks {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat} :
    ∀ (segs : List (SegChunks T lt exits nX 30720)),
      (chunksFns (SegChunks.allChunks segs)).map Fn.name =
        (segs.map fun s => (chunksFns s.chunks).map Fn.name).flatten
  | [] => rfl
  | s :: rest => by
      dsimp only [SegChunks.allChunks, List.map_cons, List.flatten_cons]
      rw [chunksFns_append, List.map_append, chunksFns_map_allChunks rest]
      rfl

theorem chunksCode_allChunks {T : Target} {lt : LegalTarget} {exits : List Sym} {nX : Nat} :
    ∀ (segs : List (SegChunks T lt exits nX 30720)),
      chunksCode (SegChunks.allChunks segs) = (segs.map fun s => chunksCode s.chunks).flatten
  | [] => rfl
  | s :: rest => by
      dsimp only [SegChunks.allChunks, List.map_cons, List.flatten_cons]
      rw [SegChunks.chunksCode_append, chunksCode_allChunks rest]
      rfl

/-- Independent group certificate bundle for a slice of guest `SegChunks`. -/
structure GuestGroup (T : Target) (lt : LegalTarget) (maxBound : Nat)
    (dirSize : T.Directive → Nat) where
  seg : SegChunks T lt [] 0 maxBound
  extIn : List (SigEntry × Nat)
  extOk : checkChunksExt extIn seg.chunks = true
  sigsIn : List SigEntry
  callsOk : checkChunksCalls [] sigsIn (seg.chunks.map Chunk.acyc) = true
  names : List Sym
  names_eq : (chunksFns seg.chunks).map Fn.name = names
  namesOk : names.all fnNameOk = true
  codeSize_lt : ((chunksCode seg.chunks).map dirSize).sum < 2 ^ 56

@[expose] def chainedExtFrom {T : Target} {lt : LegalTarget} {maxBound : Nat}
    {dirSize : T.Directive → Nat} (acc : List (SigEntry × Nat)) :
    List (GuestGroup T lt maxBound dirSize) → Prop
  | [] => True
  | g :: rest => g.extIn = acc ∧ chainedExtFrom (chunksNextExt acc g.seg.chunks) rest

@[expose] def chainedSigsFrom {T : Target} {lt : LegalTarget} {maxBound : Nat}
    {dirSize : T.Directive → Nat} (acc : List SigEntry) :
    List (GuestGroup T lt maxBound dirSize) → Prop
  | [] => True
  | g :: rest =>
      g.sigsIn = acc ∧
      chainedSigsFrom (chunksNextSigs acc (g.seg.chunks.map Chunk.acyc)) rest

theorem checkChunksExt_groups {T : Target} {lt : LegalTarget} {maxBound : Nat}
    {dirSize : T.Directive → Nat} :
    ∀ (groups : List (GuestGroup T lt maxBound dirSize)) (acc : List (SigEntry × Nat)),
      chainedExtFrom acc groups →
      checkChunksExt acc (SegChunks.allChunks (groups.map (·.seg))) = true
  | [], _, _ => rfl
  | g :: rest, acc, ⟨heq, hrest⟩ => by
      change checkChunksExt acc
        (g.seg.chunks ++ SegChunks.allChunks (rest.map (·.seg))) = true
      rw [checkChunksExt_append]
      simp only [Bool.and_eq_true]
      exact ⟨heq ▸ g.extOk, checkChunksExt_groups rest (chunksNextExt acc g.seg.chunks) hrest⟩

theorem checkChunksCalls_groups {T : Target} {lt : LegalTarget} {maxBound : Nat}
    {dirSize : T.Directive → Nat} :
    ∀ (groups : List (GuestGroup T lt maxBound dirSize)) (acc : List SigEntry),
      chainedSigsFrom acc groups →
      checkChunksCalls [] acc ((SegChunks.allChunks (groups.map (·.seg))).map Chunk.acyc) = true
  | [], _, _ => rfl
  | g :: rest, acc, ⟨heq, hrest⟩ => by
      change checkChunksCalls [] acc
        ((g.seg.chunks ++ SegChunks.allChunks (rest.map (·.seg))).map Chunk.acyc) = true
      rw [List.map_append, checkChunksCalls_append]
      simp only [Bool.and_eq_true]
      exact ⟨heq ▸ g.callsOk,
        checkChunksCalls_groups rest (chunksNextSigs acc (g.seg.chunks.map Chunk.acyc)) hrest⟩

theorem checkLinkList_of_groups {T : Target} (L : TargetLayout T) {lt : LegalTarget}
    (dirSize : T.Directive → Nat)
    (hprogSmall : ∀ p, L.progSmall p = decide ((p.map dirSize).sum < 2 ^ 64))
    (groups : List (GuestGroup T lt 30720 dirSize))
    (hchainExt : chainedExtFrom [] groups)
    (hnodup : stringsNodup (groups.map (·.names)).flatten = true)
    (hlen : groups.length ≤ 16) :
    checkLinkList L [] (SegChunks.allChunks (groups.map (·.seg))) = true := by
  dsimp only [checkLinkList]
  have hext := checkChunksExt_groups groups [] hchainExt
  have hfnNamesEq :
      (chunksFns (SegChunks.allChunks (groups.map (·.seg)))).map Fn.name =
        (groups.map (·.names)).flatten := by
    rw [chunksFns_map_allChunks (groups.map (·.seg)), List.map_map]
    congr 1
    apply List.map_congr_left
    intro g _
    exact g.names_eq
  have hnamesOk :
      ((chunksFns (SegChunks.allChunks (groups.map (·.seg)))).map Fn.name).all
        fnNameOk = true := by
    rw [hfnNamesEq]
    apply list_all_flatten
    intro ns hns
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hns
    exact g.namesOk
  have hnd : stringsNodup
      ((chunksFns (SegChunks.allChunks (groups.map (·.seg)))).map Fn.name ++ []) = true := by
    rw [List.append_nil, hfnNamesEq]
    exact hnodup
  have hps : L.progSmall
      (chunksCode (SegChunks.allChunks (groups.map (·.seg))) ++ [].map T.frame.label) = true := by
    rw [List.map_nil, List.append_nil, hprogSmall, chunksCode_allChunks (groups.map (·.seg)),
      List.map_map]
    apply decide_sum_lt_pow64_of_groups dirSize
    · intro p hp
      obtain ⟨g, _, rfl⟩ := List.mem_map.mp hp
      exact g.codeSize_lt
    · simpa using hlen
  simp only [List.all_nil, Bool.and_true, Bool.and_eq_true]
  exact ⟨⟨⟨hext, hnamesOk⟩, hnd⟩, hps⟩

/-! ## Shared 310-Fn Topological Guest Tables & 8-Group Assemblers -/

@[expose] def guestSigPair : Nat → List Ty × List Ty
  | 0 => ([i64, i64], [i32, i64])
  | 1 => ([i64, i64, i32, i32], [i32, i64])
  | 2 => ([i64, i64, i32], [i32, i64])
  | 3 => ([i64, i64, i32], [i32, i64, i32])
  | 4 => ([i64, i64, i32, i32, i32], [i32, i64, i32])
  | 5 => ([i64, i64, i32, i32, i32, i32], [i32, i64, i32])
  | 6 => ([i64, i64, i32, i32], [i32, i64, i32])
  | 7 => ([i64, i64, i32, i32, i32, i32], [i32, i64])
  | 8 => ([i64, i64, i32, i32, i32], [i32, i64])
  | 9 => ([i64, i64, i32, i32, i64], [i32, i64])
  | 10 => ([i64, i64, i32, i32, i64, i32], [i32, i64])
  | 11 => ([i64, i64, i32, i64, i64, i32], [i32, i64])
  | 12 => ([i64, i64, i32, i32, i64, i64], [i32, i64])
  | 13 => ([i64, i64, i32, i32, i32, i64], [i32, i64])
  | _ => ([i64, i64], [i32, i64, i32])

@[expose] def mkGuestGroupSigs (xs : List (Sym × Nat)) : List SigEntry :=
  xs.map fun (nm, i) => (nm, (guestSigPair i).1, (guestSigPair i).2)

@[expose] def guestGroupSigs0 : List SigEntry := mkGuestGroupSigs
  [("__init_data", 0), ("wasm_fn_292", 1), ("wasm_fn_294", 2), ("wasm_fn_301", 2),
   ("wasm_fn_290", 3), ("wasm_fn_289", 3), ("wasm_fn_293", 3), ("wasm_fn_298", 4),
   ("wasm_fn_299", 4), ("wasm_fn_300", 5), ("wasm_fn_297", 4), ("wasm_fn_302", 6),
   ("wasm_fn_0", 3), ("wasm_fn_2", 5), ("wasm_fn_1", 7), ("wasm_fn_288", 3), ("wasm_fn_291", 2),
   ("wasm_fn_3", 1), ("wasm_fn_5", 8), ("wasm_fn_4", 8), ("wasm_fn_6", 8), ("wasm_fn_7", 7),
   ("wasm_fn_12", 7), ("wasm_fn_22", 7), ("wasm_fn_13", 1), ("wasm_fn_21", 7), ("wasm_fn_11", 7),
   ("wasm_fn_9", 7), ("wasm_fn_10", 5), ("wasm_fn_8", 1), ("wasm_fn_14", 7), ("wasm_fn_16", 6),
   ("wasm_fn_18", 6), ("wasm_fn_61", 7), ("wasm_fn_64", 7), ("wasm_fn_65", 5)]
@[expose] def guestNames0 : List Sym := guestGroupSigs0.map (·.1)
theorem guestNames0_ok : guestNames0.all fnNameOk = true := by decide

@[expose] def guestGroupSigs1 : List SigEntry := mkGuestGroupSigs
  [("wasm_fn_62", 7), ("wasm_fn_63", 8), ("wasm_fn_60", 1), ("wasm_fn_27", 1), ("wasm_fn_43", 8),
   ("wasm_fn_44", 5), ("wasm_fn_42", 5), ("wasm_fn_37", 8), ("wasm_fn_26", 7), ("wasm_fn_20", 8),
   ("wasm_fn_34", 8), ("wasm_fn_35", 8), ("wasm_fn_45", 4), ("wasm_fn_59", 5), ("wasm_fn_49", 7),
   ("wasm_fn_58", 7), ("wasm_fn_57", 8), ("wasm_fn_48", 7), ("wasm_fn_36", 7), ("wasm_fn_33", 1),
   ("wasm_fn_32", 1), ("wasm_fn_51", 7), ("wasm_fn_54", 7), ("wasm_fn_56", 1), ("wasm_fn_53", 1),
   ("wasm_fn_55", 8), ("wasm_fn_52", 1), ("wasm_fn_50", 7), ("wasm_fn_47", 7), ("wasm_fn_31", 7),
   ("wasm_fn_24", 7), ("wasm_fn_25", 1), ("wasm_fn_46", 7), ("wasm_fn_41", 7), ("wasm_fn_30", 7),
   ("wasm_fn_40", 7)]
@[expose] def guestNames1 : List Sym := guestGroupSigs1.map (·.1)
theorem guestNames1_ok : guestNames1.all fnNameOk = true := by decide

@[expose] def guestGroupSigs2 : List SigEntry := mkGuestGroupSigs
  [("wasm_fn_29", 1), ("wasm_fn_39", 1), ("wasm_fn_38", 6), ("wasm_fn_28", 7), ("wasm_fn_23", 7),
   ("wasm_fn_19", 7), ("wasm_fn_17", 8), ("wasm_fn_15", 8), ("wasm_fn_66", 1), ("wasm_fn_67", 7),
   ("wasm_fn_68", 8), ("wasm_fn_69", 5), ("wasm_fn_70", 7), ("wasm_fn_74", 8), ("wasm_fn_78", 1),
   ("wasm_fn_72", 1), ("wasm_fn_73", 1), ("wasm_fn_71", 8), ("wasm_fn_75", 1), ("wasm_fn_77", 1),
   ("wasm_fn_76", 1), ("wasm_fn_79", 2), ("wasm_fn_80", 8), ("wasm_fn_82", 1), ("wasm_fn_91", 1),
   ("wasm_fn_94", 8), ("wasm_fn_101", 1), ("wasm_fn_100", 9), ("wasm_fn_84", 4), ("wasm_fn_99", 1),
   ("wasm_fn_103", 1), ("wasm_fn_93", 1), ("wasm_fn_90", 1), ("wasm_fn_92", 6), ("wasm_fn_102", 7),
   ("wasm_fn_85", 10)]
@[expose] def guestNames2 : List Sym := guestGroupSigs2.map (·.1)
theorem guestNames2_ok : guestNames2.all fnNameOk = true := by decide

@[expose] def guestGroupSigs3 : List SigEntry := mkGuestGroupSigs
  [("wasm_fn_83", 10), ("wasm_fn_81", 8), ("wasm_fn_86", 1), ("wasm_fn_89", 8), ("wasm_fn_88", 8),
   ("wasm_fn_87", 1), ("wasm_fn_96", 1), ("wasm_fn_95", 1), ("wasm_fn_97", 6), ("wasm_fn_98", 6),
   ("wasm_fn_104", 4), ("wasm_fn_107", 1), ("wasm_fn_106", 1), ("wasm_fn_105", 7),
   ("wasm_fn_108", 5), ("wasm_fn_109", 8), ("wasm_fn_110", 6), ("wasm_fn_112", 1),
   ("wasm_fn_113", 1), ("wasm_fn_111", 1), ("wasm_fn_114", 2), ("wasm_fn_115", 7),
   ("wasm_fn_117", 1), ("wasm_fn_118", 1), ("wasm_fn_116", 7), ("wasm_fn_119", 8),
   ("wasm_fn_120", 1), ("wasm_fn_121", 1), ("wasm_fn_123", 1), ("wasm_fn_122", 1),
   ("wasm_fn_124", 1), ("wasm_fn_125", 8), ("wasm_fn_128", 8), ("wasm_fn_127", 8),
   ("wasm_fn_126", 1), ("wasm_fn_129", 8)]
@[expose] def guestNames3 : List Sym := guestGroupSigs3.map (·.1)
theorem guestNames3_ok : guestNames3.all fnNameOk = true := by decide

@[expose] def guestGroupSigs4 : List SigEntry := mkGuestGroupSigs
  [("wasm_fn_148", 6), ("wasm_fn_147", 1), ("wasm_fn_149", 7), ("wasm_fn_133", 7),
   ("wasm_fn_155", 8), ("wasm_fn_158", 1), ("wasm_fn_157", 1), ("wasm_fn_154", 7),
   ("wasm_fn_152", 7), ("wasm_fn_153", 8), ("wasm_fn_151", 8), ("wasm_fn_150", 8),
   ("wasm_fn_135", 8), ("wasm_fn_134", 1), ("wasm_fn_132", 8), ("wasm_fn_131", 8),
   ("wasm_fn_130", 1), ("wasm_fn_136", 2), ("wasm_fn_137", 2), ("wasm_fn_138", 3),
   ("wasm_fn_139", 7), ("wasm_fn_141", 1), ("wasm_fn_140", 5), ("wasm_fn_142", 5),
   ("wasm_fn_159", 1), ("wasm_fn_143", 1), ("wasm_fn_144", 7), ("wasm_fn_145", 7),
   ("wasm_fn_146", 1), ("wasm_fn_156", 1), ("wasm_fn_296", 11), ("wasm_fn_167", 3),
   ("wasm_fn_166", 3), ("wasm_fn_193", 3), ("wasm_fn_217", 3), ("wasm_fn_188", 6)]
@[expose] def guestNames4 : List Sym := guestGroupSigs4.map (·.1)
theorem guestNames4_ok : guestNames4.all fnNameOk = true := by decide

@[expose] def guestGroupSigs5 : List SigEntry := mkGuestGroupSigs
  [("wasm_fn_218", 6), ("wasm_fn_227", 6), ("wasm_fn_262", 7), ("wasm_fn_250", 5),
   ("wasm_fn_240", 1), ("wasm_fn_244", 7), ("wasm_fn_248", 7), ("wasm_fn_276", 8),
   ("wasm_fn_223", 3), ("wasm_fn_233", 6), ("wasm_fn_230", 8), ("wasm_fn_251", 7),
   ("wasm_fn_185", 8), ("wasm_fn_246", 8), ("wasm_fn_249", 8), ("wasm_fn_243", 7),
   ("wasm_fn_247", 6), ("wasm_fn_245", 1), ("wasm_fn_242", 7), ("wasm_fn_238", 7),
   ("wasm_fn_239", 7), ("wasm_fn_235", 7), ("wasm_fn_241", 8), ("wasm_fn_237", 7),
   ("wasm_fn_236", 6), ("wasm_fn_234", 3), ("wasm_fn_232", 7), ("wasm_fn_229", 8),
   ("wasm_fn_231", 1), ("wasm_fn_228", 7), ("wasm_fn_222", 7), ("wasm_fn_220", 7),
   ("wasm_fn_226", 7), ("wasm_fn_258", 7), ("wasm_fn_255", 8), ("wasm_fn_254", 7)]
@[expose] def guestNames5 : List Sym := guestGroupSigs5.map (·.1)
theorem guestNames5_ok : guestNames5.all fnNameOk = true := by decide

@[expose] def guestGroupSigs6 : List SigEntry := mkGuestGroupSigs
  [("wasm_fn_253", 8), ("wasm_fn_225", 7), ("wasm_fn_257", 1), ("wasm_fn_256", 8),
   ("wasm_fn_197", 8), ("wasm_fn_202", 8), ("wasm_fn_252", 7), ("wasm_fn_224", 7),
   ("wasm_fn_221", 7), ("wasm_fn_216", 1), ("wasm_fn_212", 7), ("wasm_fn_275", 4),
   ("wasm_fn_274", 7), ("wasm_fn_273", 8), ("wasm_fn_271", 8), ("wasm_fn_272", 7),
   ("wasm_fn_270", 7), ("wasm_fn_269", 5), ("wasm_fn_265", 7), ("wasm_fn_261", 8),
   ("wasm_fn_268", 1), ("wasm_fn_266", 7), ("wasm_fn_267", 6), ("wasm_fn_264", 7),
   ("wasm_fn_260", 7), ("wasm_fn_172", 6), ("wasm_fn_189", 6), ("wasm_fn_174", 6),
   ("wasm_fn_196", 8), ("wasm_fn_195", 1), ("wasm_fn_187", 7), ("wasm_fn_194", 3),
   ("wasm_fn_181", 6), ("wasm_fn_219", 1), ("wasm_fn_214", 7), ("wasm_fn_213", 7),
   ("wasm_fn_207", 7), ("wasm_fn_203", 7), ("wasm_fn_211", 7), ("wasm_fn_210", 7),
   ("wasm_fn_209", 5), ("wasm_fn_208", 7), ("wasm_fn_206", 7), ("wasm_fn_204", 4),
   ("wasm_fn_205", 1), ("wasm_fn_201", 8), ("wasm_fn_200", 8), ("wasm_fn_192", 8)]
@[expose] def guestNames6 : List Sym := guestGroupSigs6.map (·.1)
theorem guestNames6_ok : guestNames6.all fnNameOk = true := by decide

@[expose] def guestGroupSigs7 : List SigEntry := mkGuestGroupSigs
  [("wasm_fn_191", 5), ("wasm_fn_199", 7), ("wasm_fn_198", 7), ("wasm_fn_190", 8),
   ("wasm_fn_186", 7), ("wasm_fn_173", 8), ("wasm_fn_263", 8), ("wasm_fn_259", 7),
   ("wasm_fn_175", 8), ("wasm_fn_303", 2), ("wasm_fn_165", 7), ("wasm_fn_164", 7),
   ("wasm_fn_177", 8), ("wasm_fn_170", 1), ("wasm_fn_180", 1), ("wasm_fn_183", 7),
   ("wasm_fn_184", 7), ("wasm_fn_182", 12), ("wasm_fn_179", 7), ("wasm_fn_178", 7),
   ("wasm_fn_171", 1), ("wasm_fn_163", 7), ("wasm_fn_176", 13), ("wasm_fn_168", 7),
   ("wasm_fn_169", 7), ("wasm_fn_162", 1), ("wasm_fn_161", 8), ("wasm_fn_160", 7),
   ("wasm_fn_215", 7), ("wasm_fn_279", 3), ("wasm_fn_280", 3), ("wasm_fn_278", 1),
   ("wasm_fn_277", 6), ("wasm_fn_282", 6), ("wasm_fn_286", 8), ("wasm_fn_287", 8),
   ("wasm_fn_284", 7), ("wasm_fn_283", 5), ("wasm_fn_281", 8), ("wasm_fn_285", 8),
   ("wasm_fn_295", 4), ("arisca_wasm_heap_base", 14), ("wasm_fn_306", 1), ("wasm_fn_307", 1),
   ("wasm_fn_308", 3), ("arisca_wasm_solve_aig", 4)]
@[expose] def guestNames7 : List Sym := guestGroupSigs7.map (·.1)
theorem guestNames7_ok : guestNames7.all fnNameOk = true := by decide

theorem guestAllNames_nodup :
    stringsNodup ([guestNames0, guestNames1, guestNames2, guestNames3,
      guestNames4, guestNames5, guestNames6, guestNames7].flatten) = true := by
  t_kernel_rfl

@[expose] def mkGuestDExt (gs : List SigEntry) (revBounds : List Nat) :
    List (SigEntry × Nat) :=
  gs.reverse.zip revBounds

@[expose] def mkGuestDSigs : List SigEntry → List Nat → List SigEntry → List SigEntry
  | _, [], acc => acc
  | gs, n :: ns, acc => mkGuestDSigs (gs.drop n) ns (gs.take n ++ acc)

theorem chainedExtFrom_8 {T : Target} {lt : LegalTarget} {maxB : Nat}
    {dirSize : T.Directive → Nat}
    (g0 g1 g2 g3 g4 g5 g6 g7 : GuestGroup T lt maxB dirSize)
    {e1 e2 e3 e4 e5 e6 e7 : List (SigEntry × Nat)}
    (hi0 : g0.extIn = []) (hi1 : g1.extIn = e1) (hi2 : g2.extIn = e2)
    (hi3 : g3.extIn = e3) (hi4 : g4.extIn = e4) (hi5 : g5.extIn = e5)
    (hi6 : g6.extIn = e6) (hi7 : g7.extIn = e7)
    (hn0 : chunksNextExt [] g0.seg.chunks = e1)
    (hn1 : chunksNextExt e1 g1.seg.chunks = e2)
    (hn2 : chunksNextExt e2 g2.seg.chunks = e3)
    (hn3 : chunksNextExt e3 g3.seg.chunks = e4)
    (hn4 : chunksNextExt e4 g4.seg.chunks = e5)
    (hn5 : chunksNextExt e5 g5.seg.chunks = e6)
    (hn6 : chunksNextExt e6 g6.seg.chunks = e7) :
    chainedExtFrom [] [g0, g1, g2, g3, g4, g5, g6, g7] := by
  refine ⟨hi0, ?_⟩; rw [hn0]
  refine ⟨hi1, ?_⟩; rw [hn1]
  refine ⟨hi2, ?_⟩; rw [hn2]
  refine ⟨hi3, ?_⟩; rw [hn3]
  refine ⟨hi4, ?_⟩; rw [hn4]
  refine ⟨hi5, ?_⟩; rw [hn5]
  refine ⟨hi6, ?_⟩; rw [hn6]
  exact ⟨hi7, trivial⟩

theorem chainedSigsFrom_8 {T : Target} {lt : LegalTarget} {maxB : Nat}
    {dirSize : T.Directive → Nat}
    (g0 g1 g2 g3 g4 g5 g6 g7 : GuestGroup T lt maxB dirSize)
    {s1 s2 s3 s4 s5 s6 s7 : List SigEntry}
    (hi0 : g0.sigsIn = []) (hi1 : g1.sigsIn = s1) (hi2 : g2.sigsIn = s2)
    (hi3 : g3.sigsIn = s3) (hi4 : g4.sigsIn = s4) (hi5 : g5.sigsIn = s5)
    (hi6 : g6.sigsIn = s6) (hi7 : g7.sigsIn = s7)
    (hn0 : chunksNextSigs [] (g0.seg.chunks.map Chunk.acyc) = s1)
    (hn1 : chunksNextSigs s1 (g1.seg.chunks.map Chunk.acyc) = s2)
    (hn2 : chunksNextSigs s2 (g2.seg.chunks.map Chunk.acyc) = s3)
    (hn3 : chunksNextSigs s3 (g3.seg.chunks.map Chunk.acyc) = s4)
    (hn4 : chunksNextSigs s4 (g4.seg.chunks.map Chunk.acyc) = s5)
    (hn5 : chunksNextSigs s5 (g5.seg.chunks.map Chunk.acyc) = s6)
    (hn6 : chunksNextSigs s6 (g6.seg.chunks.map Chunk.acyc) = s7) :
    chainedSigsFrom [] [g0, g1, g2, g3, g4, g5, g6, g7] := by
  refine ⟨hi0, ?_⟩; rw [hn0]
  refine ⟨hi1, ?_⟩; rw [hn1]
  refine ⟨hi2, ?_⟩; rw [hn2]
  refine ⟨hi3, ?_⟩; rw [hn3]
  refine ⟨hi4, ?_⟩; rw [hn4]
  refine ⟨hi5, ?_⟩; rw [hn5]
  refine ⟨hi6, ?_⟩; rw [hn6]
  exact ⟨hi7, trivial⟩

theorem guestCertScc_bound_of_mem_seg {T : Target} {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {mod : Module} {maxB : Nat}
    (cert : LinkedCert T L lt hcl mod [] [] 0 maxB)
    (certScc : LinkedCertScc T L lt hcl mod [] [] 0 maxB [])
    (hscc : certScc.chunks = cert.chunks.map Chunk.acyc)
    {segs : List (SegChunks T lt [] 0 maxB)}
    (hchunks : cert.chunks = SegChunks.allChunks segs)
    {gSeg : SegChunks T lt [] 0 maxB} (hg : gSeg ∈ segs)
    {gSubSegs : List (SegChunks T lt [] 0 maxB)}
    (hgChunks : gSeg.chunks = SegChunks.allChunks gSubSegs)
    {fnSeg : SegChunks T lt [] 0 maxB} (hfn : fnSeg ∈ gSubSegs)
    (hne : fnSeg.chunks ≠ []) {nm : Sym} {b : Nat}
    (hnm : nm ∈ (Chunk.acyc (fnSeg.chunks.head hne)).fns.map Fn.name)
    (hb : (Chunk.acyc (fnSeg.chunks.head hne)).bound nm = b) :
    certScc.bound nm = b := by
  have hcSub : fnSeg.chunks.head hne ∈ gSeg.chunks := by
    rw [hgChunks]
    exact SegChunks.mem_allChunks (List.head_mem hne) hfn
  have hcAll : fnSeg.chunks.head hne ∈ cert.chunks := by
    rw [hchunks]
    exact SegChunks.mem_allChunks hcSub hg
  have hcScc : Chunk.acyc (fnSeg.chunks.head hne) ∈ certScc.chunks := by
    rw [hscc]
    exact List.mem_map_of_mem hcAll
  exact (certScc.bound_eq_chunk hcScc hnm).trans hb

theorem linkedCertScc_acyc_of_map {T : Target} {L : TargetLayout T}
    {lt : LegalTarget} {hcl : Rega.LabelClean T.toIsa} {mod : Module} {maxB : Nat}
    {cs : List (CompiledChunk T lt [] 0)}
    (certScc : LinkedCertScc T L lt hcl mod [] [] 0 maxB [])
    (hscc : certScc.chunks = cs.map Chunk.acyc) :
    ∀ c ∈ certScc.chunks, ∃ cc, c = .acyc cc := by
  intro c hc
  rw [hscc] at hc
  obtain ⟨cc, _, hcc⟩ := List.mem_map.mp hc
  exact ⟨cc, hcc.symm⟩

end LeanQbe.T.Examples.Arisca.WasmFull.GuestGroupKit
