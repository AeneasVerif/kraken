/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Arch.Prelude
meta import LeanQbe.T.Examples.Quartz.Elab.QuartzTermElab
meta import LeanQbe.T.Examples.Quartz.Elab.StructElab

/-!
# Baochip-1x BIO `hclk`-Domain Top-Level Glue
(`LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.HclkGlue`)

Models all top-level `hclk`-domain logic directly in `bio_bdma` (`0` FF, pure combinational;
in the synthesized netlist `dmaclk` is merged into `hclk`, and `bio_bdma` has zero local flops
clocked by `hclk`):

1. **`AhbSizeBodge`** (`bio_bdma.sv:1481-1521`, pure combinational, `0` FF):
   Encodes AXI-Lite write strobe (`peri_cdc_axil.w_strb`) and write address
   (`peri_cdc_axil.aw_addr`) into `(ahb_size_bodge[2:0], axi_aw_bodge[31:0])` feeding the
   black-box `CM7AAB_DW_640` AXI→AHB bridge cut (`AWSIZE = ahb_size_bodge[1:0]`,
   `AWADDR = axi_aw_bodge`, `ARSIZE = 2'b10`):
   - `4'b0001` → `(3'b000, (aw_addr & ~3) + 0)`
   - `4'b0010` → `(3'b000, (aw_addr & ~3) + 1)`
   - `4'b0100` → `(3'b000, (aw_addr & ~3) + 2)`
   - `4'b1000` → `(3'b000, (aw_addr & ~3) + 3)`
   - `4'b0011` → `(3'b001, (aw_addr & ~3) + 0)`
   - `4'b1100` → `(3'b001, (aw_addr & ~3) + 2)`
   - `4'b1111` or any other strobe → `(3'b010, aw_addr)`.

2. **`AximTieOffs` & `AhbmTieOffs`** (`bio_bdma.sv:1345-1378, 1666-1675`, `0` FF):
   Constant AXI4 master and AHB master sideband tie-offs matching the fabricated silicon netlist
   (`bio_netlist_redacted.v`, verified bit-by-bit):
   - Driven constants: `axim_awid[4:0] = axim_arid[4:0] = 5'd7` (`AHBMID4 = 4'h7`; bits `[4:3]`
     driven by `INVD(TIEH) = 0`, bits `[2:0]` by `INVD(TIEL) = 1`; bit `[5]` undriven → `0` under
     0-default lowering, giving `7#6`), `axim_awuser = axim_aruser = 7#8`,
     `axim_awsize = axim_arsize = 2#3`, `axim_wlast = 1#1`, `ahbm_hsel = 1#1`,
     `axim_{awlen,arlen,wuser} = 0#8`, `axim_{awburst,arburst} = 0#2`,
     `axim_{awlock,arlock} = 0#1`, `axim_{awcache,arcache} = 0#4`,
     `ahbm_{hprot,hmaster,hauser,hwuser} = 0#4`, `ahbm_hmasterlock = 0#1`.
   - Synthesis-pruned undriven outputs (modeled as `0` under 0-default netlist lowering so
     Wave 2/3 CEC matches fabricated silicon 1:1): `axim_wid = 0#6` (pruned from RTL `7#6`),
     `axim_awsparse = 0#1` (pruned from RTL `1#1`), and `ahbm_hreadym = 0#1` (combinational
     feedthrough `ahbm.hreadym = ahbm.hready` pruned by synthesis).

Note for Wave 2 composer (`bio_bdma.sv:1478`): in silicon, `peri_filter.disable_filter` is
wired to `disable_filter_mem` (bit 7 of `sfr_config`), leaving `disable_filter_peri` (bit 6)
unconnected.

Provenance: mirrors `github.com/baochip/baochip-1x` @ `86d5293` (`tapeout-a1`, CERN-OHL-W-2.0).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.HclkGlue

open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Elab
open LeanQbe.T.Examples.Quartz.Bao1x.Arch

public section

/-! ## 1. Hardware Struct Schemas (`0` FF, pure combinational) -/

-- Input bundle for `HclkGlue` (peripheral AXI-Lite write channel + AHB `hready`).
quartz_struct! HclkGlueIn where
  peri_cdc_axil_aw_addr : BitVec 32
  peri_cdc_axil_w_strb  : BitVec 4
  ahbm_hready           : BitVec 1

-- Output bundle for `HclkGlue` (bridge cut inputs + AXI/AHB master tie-offs).
quartz_struct! HclkGlueOut where
  ahb_size_bodge   : BitVec 3
  bridge_awsize    : BitVec 2
  axi_aw_bodge     : BitVec 32
  bridge_arsize    : BitVec 2
  axim_awid        : BitVec 6
  axim_awlen       : BitVec 8
  axim_awsize      : BitVec 3
  axim_awburst     : BitVec 2
  axim_awlock      : BitVec 1
  axim_awcache     : BitVec 4
  axim_awsparse    : BitVec 1
  axim_awuser      : BitVec 8
  axim_wlast       : BitVec 1
  axim_wuser       : BitVec 8
  axim_wid         : BitVec 6
  axim_arid        : BitVec 6
  axim_arlen       : BitVec 8
  axim_arsize      : BitVec 3
  axim_arburst     : BitVec 2
  axim_arlock      : BitVec 1
  axim_arcache     : BitVec 4
  axim_aruser      : BitVec 8
  ahbm_hprot       : BitVec 4
  ahbm_hmaster     : BitVec 4
  ahbm_hmasterlock : BitVec 1
  ahbm_hreadym     : BitVec 1
  ahbm_hauser      : BitVec 4
  ahbm_hwuser      : BitVec 4
  ahbm_hsel        : BitVec 1

/-! ## 2. Combinational Logic & `QCombModule` -/

/-- `ahb_size_bodge` & `axi_aw_bodge` (`bio_bdma.sv:1483-1521`). -/
@[expose] def evalAhbSizeBodge {var fn}
    (aw_addr : QExpr var fn (.bits 32)) (w_strb : QExpr var fn (.bits 4)) :
    QEExpr var fn (.pair (.bits 3) (.bits 32)) :=
  (quartz|
    let aw := $aw_addr; let stb := $w_strb
    let aligned := aw &&& 0xfffffffc#32
    let sz : .bits 3 :=
      if stb == 0x1#4 || stb == 0x2#4 || stb == 0x4#4 || stb == 0x8#4 then 0#3
      else if stb == 0x3#4 || stb == 0xc#4 then 1#3
      else 2#3
    let addr : .bits 32 :=
      if stb == 0x1#4 then aligned
      else if stb == 0x2#4 then aligned + 1#32
      else if stb == 0x4#4 then aligned + 2#32
      else if stb == 0x8#4 then aligned + 3#32
      else if stb == 0x3#4 then aligned
      else if stb == 0xc#4 then aligned + 2#32
      else aw
    (sz, addr))

/-- Pure combinational evaluation of `HclkGlue` (`0` FF), matching fabricated silicon tie-offs
(`axim_wid = 0#6`, `axim_awsparse = 0#1`, `ahbm_hreadym = 0#1` pruned/undriven in netlist;
`axim_awid = axim_arid = 7#6` with bits `[4:0] = 5'd7` driven and bit `[5]` undriven). -/
@[expose] def evalHclkGlue {var fn} (inp : QExpr var fn HclkGlueIn.qtype) :
    QEExpr var fn HclkGlueOut.qtype :=
  (quartz|
    let inp := $inp
    let bodge := $(evalAhbSizeBodge (quartz| inp.peri_cdc_axil_aw_addr)
      (quartz| inp.peri_cdc_axil_w_strb))
    let sz := bodge.1
    {
      ahb_size_bodge   := sz,
      bridge_awsize    := sz[1:0],
      axi_aw_bodge     := bodge.2,
      bridge_arsize    := 2#2,
      axim_awid        := 7#6,
      axim_awlen       := 0#8,
      axim_awsize      := 2#3,
      axim_awburst     := 0#2,
      axim_awlock      := 0#1,
      axim_awcache     := 0#4,
      axim_awsparse    := 0#1,
      axim_awuser      := 7#8,
      axim_wlast       := 1#1,
      axim_wuser       := 0#8,
      axim_wid         := 0#6,
      axim_arid        := 7#6,
      axim_arlen       := 0#8,
      axim_arsize      := 2#3,
      axim_arburst     := 0#2,
      axim_arlock      := 0#1,
      axim_arcache     := 0#4,
      axim_aruser      := 7#8,
      ahbm_hprot       := 0#4,
      ahbm_hmaster     := 0#4,
      ahbm_hmasterlock := 0#1,
      ahbm_hreadym     := 0#1,
      ahbm_hauser      := 0#4,
      ahbm_hwuser      := 0#4,
      ahbm_hsel        := 1#1
      : HclkGlueOut
    })

/-- `QCombModule` for `HclkGlue` (`0` FF, pure combinational). -/
@[expose] def qHclkGlue : QCombModule HclkGlueIn.qtype HclkGlueOut.qtype :=
  mkCombE "bio_hclk_glue" fun inp => evalHclkGlue (QExpr.var inp)

/-! ## 3. Layout & Well-Formedness (`<= std3`) -/

theorem hclkGlue_layout_checks :
    HclkGlueIn.qtype.hasNoPadding = true ∧ HclkGlueOut.qtype.hasNoPadding = true := by
  decide

theorem qHclkGlue_wf : qHclkGlue.Wf :=
  QFns.wf_of_roundtrip _ (fun _ _ => rfl)

/-! ## 4. Functional Theorems: `ahb_size_bodge`, `axi_aw_bodge`, & Silicon Tie-Offs (`<= std3`) -/

/-- Exact case table of `ahb_size_bodge`, `bridge_awsize`, `axi_aw_bodge` (`bio_bdma.sv:1483-1521`)
including all 7 active strobe encodings, the default/invalid strobe fallback, and silicon tie-offs
over arbitrary 32-bit `aw_addr`, 4-bit `w_strb`, and 1-bit `ahbm_hready`. -/
theorem hclkGlue_ahb_size_bodge_spec (aw : BitVec 32) (stb : BitVec 4) (hready : BitVec 1) :
    let out := HclkGlueOut.ofQ
      (evalQFns qHclkGlue.body (HclkGlueIn.toQ
        { peri_cdc_axil_aw_addr := aw, peri_cdc_axil_w_strb := stb, ahbm_hready := hready }))
    let aligned := aw &&& 0xfffffffc#32
    out.bridge_awsize = out.ahb_size_bodge.extractLsb' 0 2 ∧
    (stb = 0x1#4 → out.ahb_size_bodge = 0#3 ∧ out.bridge_awsize = 0#2 ∧
      out.axi_aw_bodge = aligned) ∧
    (stb = 0x2#4 → out.ahb_size_bodge = 0#3 ∧ out.bridge_awsize = 0#2 ∧
      out.axi_aw_bodge = aligned + 1#32) ∧
    (stb = 0x4#4 → out.ahb_size_bodge = 0#3 ∧ out.bridge_awsize = 0#2 ∧
      out.axi_aw_bodge = aligned + 2#32) ∧
    (stb = 0x8#4 → out.ahb_size_bodge = 0#3 ∧ out.bridge_awsize = 0#2 ∧
      out.axi_aw_bodge = aligned + 3#32) ∧
    (stb = 0x3#4 → out.ahb_size_bodge = 1#3 ∧ out.bridge_awsize = 1#2 ∧
      out.axi_aw_bodge = aligned) ∧
    (stb = 0xc#4 → out.ahb_size_bodge = 1#3 ∧ out.bridge_awsize = 1#2 ∧
      out.axi_aw_bodge = aligned + 2#32) ∧
    (stb = 0xf#4 → out.ahb_size_bodge = 2#3 ∧ out.bridge_awsize = 2#2 ∧
      out.axi_aw_bodge = aw) ∧
    (stb ≠ 0x1#4 → stb ≠ 0x2#4 → stb ≠ 0x4#4 → stb ≠ 0x8#4 →
      stb ≠ 0x3#4 → stb ≠ 0xc#4 → stb ≠ 0xf#4 →
      out.ahb_size_bodge = 2#3 ∧ out.bridge_awsize = 2#2 ∧ out.axi_aw_bodge = aw) ∧
    out.bridge_arsize = 2#2 ∧ out.axim_awid = 7#6 ∧ out.axim_arid = 7#6 ∧
    out.axim_wid = 0#6 ∧ out.axim_awsparse = 0#1 ∧ out.ahbm_hreadym = 0#1 ∧
    out.axim_awuser = 7#8 ∧ out.axim_aruser = 7#8 ∧ out.axim_wlast = 1#1 ∧
    out.ahbm_hsel = 1#1 := by
  let inp0 := HclkGlueIn.mk aw stb hready
  let szExpr : BitVec 3 :=
    if (((BitVec.ofBool (stb == 0x1#4) ||| (BitVec.ofBool (stb == 0x2#4) |||
         (BitVec.ofBool (stb == 0x4#4) ||| BitVec.ofBool (stb == 0x8#4)))) != 0#1) = true) then 0#3
    else if (((BitVec.ofBool (stb == 0x3#4) ||| BitVec.ofBool (stb == 0xc#4)) != 0#1) = true) then
      1#3
    else 2#3
  let addrExpr : BitVec 32 :=
    if (BitVec.ofBool (stb == 0x1#4) != 0#1) = true then aw &&& 0xfffffffc#32
    else if (BitVec.ofBool (stb == 0x2#4) != 0#1) = true then (aw &&& 0xfffffffc#32) + 1#32
    else if (BitVec.ofBool (stb == 0x4#4) != 0#1) = true then (aw &&& 0xfffffffc#32) + 2#32
    else if (BitVec.ofBool (stb == 0x8#4) != 0#1) = true then (aw &&& 0xfffffffc#32) + 3#32
    else if (BitVec.ofBool (stb == 0x3#4) != 0#1) = true then aw &&& 0xfffffffc#32
    else if (BitVec.ofBool (stb == 0xc#4) != 0#1) = true then (aw &&& 0xfffffffc#32) + 2#32
    else aw
  have hsz :
      (HclkGlueOut.ofQ (evalQFns qHclkGlue.body (HclkGlueIn.toQ inp0))).ahb_size_bodge = szExpr :=
    rfl
  have haw :
      (HclkGlueOut.ofQ (evalQFns qHclkGlue.body (HclkGlueIn.toQ inp0))).axi_aw_bodge = addrExpr :=
    rfl
  have hbw :
      (HclkGlueOut.ofQ (evalQFns qHclkGlue.body (HclkGlueIn.toQ inp0))).bridge_awsize =
      szExpr.extractLsb' 0 2 := rfl
  dsimp only [inp0] at hsz haw hbw
  dsimp only
  refine ⟨by rw [hbw, hsz], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro h; subst h; rw [hsz, hbw, haw]; exact ⟨by decide, by decide, rfl⟩
  · intro h; subst h; rw [hsz, hbw, haw]; exact ⟨by decide, by decide, rfl⟩
  · intro h; subst h; rw [hsz, hbw, haw]; exact ⟨by decide, by decide, rfl⟩
  · intro h; subst h; rw [hsz, hbw, haw]; exact ⟨by decide, by decide, rfl⟩
  · intro h; subst h; rw [hsz, hbw, haw]; exact ⟨by decide, by decide, rfl⟩
  · intro h; subst h; rw [hsz, hbw, haw]; exact ⟨by decide, by decide, rfl⟩
  · intro h; subst h; rw [hsz, hbw, haw]; exact ⟨by decide, by decide, rfl⟩
  · intro h1 h2 h4 h8 h3 hc hf
    rw [hsz, hbw, haw]
    have hdef : ∀ s : BitVec 4,
        ((s != 0x1#4) && (s != 0x2#4) && (s != 0x4#4) && (s != 0x8#4) &&
         (s != 0x3#4) && (s != 0xc#4) && (s != 0xf#4)) = true →
        (if (((BitVec.ofBool (s == 0x1#4) ||| (BitVec.ofBool (s == 0x2#4) |||
             (BitVec.ofBool (s == 0x4#4) ||| BitVec.ofBool (s == 0x8#4)))) != 0#1) = true) then 0#3
         else if (((BitVec.ofBool (s == 0x3#4) ||| BitVec.ofBool (s == 0xc#4)) != 0#1) = true) then
           1#3
         else 2#3) = 2#3 ∧
        ((BitVec.ofBool (s == 0x1#4) != 0#1) = false ∧
         (BitVec.ofBool (s == 0x2#4) != 0#1) = false ∧
         (BitVec.ofBool (s == 0x4#4) != 0#1) = false ∧
         (BitVec.ofBool (s == 0x8#4) != 0#1) = false ∧
         (BitVec.ofBool (s == 0x3#4) != 0#1) = false ∧
         (BitVec.ofBool (s == 0xc#4) != 0#1) = false) := by decide
    have hcond :
        ((stb != 0x1#4) && (stb != 0x2#4) && (stb != 0x4#4) && (stb != 0x8#4) &&
         (stb != 0x3#4) && (stb != 0xc#4) && (stb != 0xf#4)) = true := by
      simp [bne_iff_ne, h1, h2, h4, h8, h3, hc, hf]
    have ⟨hs, hb1, hb2, hb4, hb8, hb3, hbc⟩ := hdef stb hcond
    dsimp only [szExpr, addrExpr]
    refine ⟨hs, ?_, ?_⟩
    · rw [hs]; decide
    · simp only [hb1, hb2, hb4, hb8, hb3, hbc, Bool.false_eq_true, ↓reduceIte]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Bio.Arch.Glue.HclkGlue
