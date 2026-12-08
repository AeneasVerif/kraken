/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Kit
public import LeanQbe.T.Examples.Arisca.Build.GuestFlat
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG00
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG01
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG02
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG03
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG04
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG05
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG06
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG07
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG08
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG09
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG10
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG11
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG12
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG13
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG14
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG15
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG16
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG17
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG18
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG19
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG20
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG21
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG22
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG23
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG24
public import LeanQbe.T.Amd64.Examples.NativeAriscaWasm.CertG25
import LeanQbe.T.FlatLemmas

/-! # Assembled `310`-Fn Amd64 Guest Certificate Chain (`NativeAriscaWasm.GuestAll`) -/

set_option autoImplicit false

public section

namespace LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestAll

open LeanQbe.T LeanQbe.T.Wasm.HostGuestLink LeanQbe.T.Amd64
open LeanQbe.T.Examples.Arisca.Build.GuestFlat
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Core
open LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestO0Kit

@[expose] noncomputable def allCerts : List GuestFnCert :=
  CertG00.certs ++
  CertG01.certs ++
  CertG02.certs ++
  CertG03.certs ++
  CertG04.certs ++
  CertG05.certs ++
  CertG06.certs ++
  CertG07.certs ++
  CertG08.certs ++
  CertG09.certs ++
  CertG10.certs ++
  CertG11.certs ++
  CertG12.certs ++
  CertG13.certs ++
  CertG14.certs ++
  CertG15.certs ++
  CertG16.certs ++
  CertG17.certs ++
  CertG18.certs ++
  CertG19.certs ++
  CertG20.certs ++
  CertG21.certs ++
  CertG22.certs ++
  CertG23.certs ++
  CertG24.certs ++
  CertG25.certs

@[expose] noncomputable def guestX64Code : _root_.Program :=
  (allCerts.map GuestFnCert.code).flatten

private def allExtIdxs : List (List Nat) := [
  [], [], [1], [], [3], [3,4], [5,4], [6,2], [], [8,4,1], [6], [6,2,10,7,9], [11], [11],
  [11,13], [5,4], [1], [15,11,16], [11], [11,18,15,12,14,16], [15,14,11,16], [15], [], [], [23],
  [11], [25], [26,22,24], [11], [11,16,15,27,28], [15,11,21,29,16], [15], [16], [11], [14,11],
  [14], [34,14,35], [], [15,11,37,16], [11,15,38,12,33,36,16], [], [], [41], [16,15,11,42,40],
  [15,30,43,11,16], [15,44,39,16], [11], [], [], [15,48,11,16], [49], [16,15,11], [11],
  [52,51,42,16], [15,53,50,16], [16,15,11], [15], [], [11], [15,16], [59], [11], [61],
  [16,15,11], [63,57,41,62,60,58,16], [15,64,16], [65,56,55,46,47,54,16], [11,15,39,16], [11],
  [48,68], [69], [], [11,71], [15,16], [16,15], [15,43,74,73,16], [75,72,70,16],
  [15,30,17,76,66,67,16], [77,45,31], [31,78,32,16], [15], [], [11], [11], [15,11,16], [],
  [15,16], [16,86], [85,16,87], [16,87,88], [83,81], [86], [82,91,16,86,88], [91,16,88], [],
  [15,16], [], [96,16], [97,16], [], [99,11,98,16], [16,15], [11], [15,16], [16,15], [103,104],
  [105,102,11,16], [95,11,101,16,106], [100,107,16], [11,95,108,16], [16,108], [16,15], [16,15],
  [16,15,112,111], [103], [114,104], [], [], [16,15], [15,16], [119], [84,120,16], [],
  [119,121,118,122,16], [82,16], [15,16], [108,16], [15,125,82,16,126], [16,101,104],
  [84,108,16], [15,16], [130], [130,99,11,98,131,16], [97,115,16,132,129,128], [86,15,91,16,88],
  [], [11], [11,15,136,16], [15], [15], [11], [15,11,140], [138,141,139,16], [11], [135], [],
  [135,145,144], [], [], [148,11], [11], [11,150,149,16], [151,147,11], [151,11,148], [147,11],
  [154,152,153], [146,155,16], [145,144], [157,156,15], [147], [143,159,158,11], [11],
  [160,161], [143,159,158,11], [15,16,162,163], [15,16], [11,165,16], [11,16,15], [11],
  [168,15,166,167,16], [11,16], [11,136], [15,142,164,16,169,11,170,171], [150,149], [], [16],
  [16,175], [16], [16,177], [16], [16], [180,179,16], [181,178,172,16], [11], [11],
  [184,180,177,183], [124,127,11], [183,11], [16,177], [], [189,178], [113,133,11,15,186,16],
  [16,15], [192,92,93], [90,193,123,191,16], [116,194], [16], [90,193,196,16,133,11,186],
  [197,90,116,16], [184,116,198], [195,185,199,16], [199,200], [], [11,117,202,16],
  [116,11,184,16], [204,11,16,15,203], [205,201], [15,94,206,177,16], [15], [208],
  [209,207,190,178], [11,210,188], [210,188], [11,16], [15,11,213,16], [94,113,210,188,177],
  [15,11,16], [216,215,16,214,181,178], [15,16,11], [16,15,11,83,81], [219,218], [11,83],
  [15,57,221,16], [222,220,16], [223,217,212,181,178,16], [], [211,224,225,177,178],
  [113,90,16,193,196,133], [227,11,15,186,16,226,177,180,187], [116,194,228],
  [184,116,198,197,94,180,177,226,183,16], [229,185,230,16], [230,231], [], [205,233,232],
  [15,94,234,177,16], [11], [15,236,11,16], [15], [237,216,214,238], [239,192,109,15,16], [16],
  [], [241,179,16,242,176], [90,11,16,15], [221], [245,244,220], [16], [16], [15,16],
  [221,11,249,134,248,16,180], [248,16,180,94,177,221], [226,177,251,16,250], [192,110,16,252],
  [], [11,254], [11,255,16], [256], [57,11,16,257,15], [11,81], [11], [259,15,260,258],
  [261,11,221,248,16,253], [262], [15], [16,15,11], [15,11,16], [15,266,59,265,16],
  [267,264,94,263,177,247,16], [15,192,268,246,176,16,175], [269,243,176], [270,269,243,176],
  [271,240,235,182,178,176], [3], [273,272], [269,243,176], [15,11,16], [11,276,15,16],
  [86,80,91,16,89], [], [279], [81], [281,279,280], [282,278,248,16], [15,283],
  [277,15,17,284,241,175], [91,16], [174,286], [174,286,80,91,16], [287,288,89,16],
  [174,11,289,137,285,16,275,274,176,175], [290], [211,224], [], [174], [15],
  [174,295,293,294,16], [], [15], [15], [298,299,19,20,79,32,16,291], [273,300,16],
  [297,137,296,301], [298,299], [], [0], [1,11], [1,11], [1], [0,3,306,307,302,304,308]
]

private theorem guest_chain_ok : checkGuestChain #[] allCerts allExtIdxs = true := by
  t_kernel_rfl

theorem guest_flats_eq : allCerts.map GuestFnCert.flat = guestTopoFlatFns := by
  dsimp only [allCerts, guestTopoFlatFns]
  simp only [
    List.map_append, CertG00.flats_eq, CertG01.flats_eq, CertG02.flats_eq, CertG03.flats_eq,
    CertG04.flats_eq, CertG05.flats_eq, CertG06.flats_eq, CertG07.flats_eq, CertG08.flats_eq,
    CertG09.flats_eq, CertG10.flats_eq, CertG11.flats_eq, CertG12.flats_eq, CertG13.flats_eq,
    CertG14.flats_eq, CertG15.flats_eq, CertG16.flats_eq, CertG17.flats_eq, CertG18.flats_eq,
    CertG19.flats_eq, CertG20.flats_eq, CertG21.flats_eq, CertG22.flats_eq, CertG23.flats_eq,
    CertG24.flats_eq, CertG25.flats_eq
  ]

private theorem guest_entry_ok : (guestChainAcc #[] allCerts)[309]? =
    some (("arisca_wasm_solve_aig", [i64, i64, i32, i32, i32], [i32, i64, i32]),
      6288) := by
  t_kernel_rfl

set_option maxRecDepth 2048 in
theorem guestX64_wasm_fnSpec (h : _root_.Host) (k_g : Nat)
    (hc_g : guestX64Code.IsInfixAt h.prog k_g) (hu : x64Target.LabelsUnique h) :
    x64Target.FnSpec h "arisca_wasm_solve_aig" wasmI32x3GuestSpec 30720 0 :=
  guestX64_wasm_fnSpec_of_certs allCerts allExtIdxs 309 6288 (by decide)
    guest_chain_ok guest_flats_eq guest_entry_ok h k_g hc_g hu

end LeanQbe.T.Amd64.Examples.NativeAriscaWasm.GuestAll
