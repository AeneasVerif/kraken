// Canonical TSMC 22ULP composite sequential cell wrappers (Task BQ-1b, Design D2).
// Inlined structurally by LeanQbe.T.Examples.Cec.Netlist.Hier.flattenDesign; NOT in CellLib.
//
// - 6 SDFK* cells: synchronous clear/set are data-path gates ((D | ~SN) & CN) in front of
//   a plain scan flop (SDFQD / SDFD), matching stdcells_rtl.v for all SE in {0, 1}.
// - MB2/MB4SRLSDFQD, MB2/MB4SRLSDFKCNQD: mirror mbdff.v structurally.
// - MB2/MB4SRLSDFCNQD: bank of ASYNC-clear SDFCNQD (.CDN(CDN)). Deliberate, evidenced
//   silicon-canonical deviation D-MB-CDN from mbdff.v (which mistakenly instantiates sync SDFKCNQD).

// ---- K cells: synchronous clear/set are data-path gates in front of a plain scan flop ----
module SDFKCNQD (SI, D, SE, CP, CN, Q);
  input SI; input D; input SE; input CP; input CN; output Q;
  wire dg;
  AN2D g (.A1(D), .A2(CN), .Z(dg));
  SDFQD f (.SI(SI), .D(dg), .SE(SE), .CP(CP), .Q(Q));
endmodule

module SDFKCND (SI, D, SE, CP, CN, Q, QN);
  input SI; input D; input SE; input CP; input CN; output Q; output QN;
  wire dg;
  AN2D g (.A1(D), .A2(CN), .Z(dg));
  SDFD f (.SI(SI), .D(dg), .SE(SE), .CP(CP), .Q(Q), .QN(QN));
endmodule

module SDFKSNQD (SI, D, SE, CP, SN, Q);
  input SI; input D; input SE; input CP; input SN; output Q;
  wire snb; wire dg;
  INVD i (.I(SN), .ZN(snb));
  OR2D g (.A1(D), .A2(snb), .Z(dg));
  SDFQD f (.SI(SI), .D(dg), .SE(SE), .CP(CP), .Q(Q));
endmodule

module SDFKSND (SI, D, SE, CP, SN, Q, QN);
  input SI; input D; input SE; input CP; input SN; output Q; output QN;
  wire snb; wire dg;
  INVD i (.I(SN), .ZN(snb));
  OR2D g (.A1(D), .A2(snb), .Z(dg));
  SDFD f (.SI(SI), .D(dg), .SE(SE), .CP(CP), .Q(Q), .QN(QN));
endmodule

module SDFKCSNQD (SI, D, SE, CP, CN, SN, Q);
  input SI; input D; input SE; input CP; input CN; input SN; output Q;
  wire snb; wire ds; wire dg;
  INVD i (.I(SN), .ZN(snb));
  OR2D s (.A1(D), .A2(snb), .Z(ds));
  AN2D g (.A1(ds), .A2(CN), .Z(dg));
  SDFQD f (.SI(SI), .D(dg), .SE(SE), .CP(CP), .Q(Q));
endmodule

module SDFKCSND (SI, D, SE, CP, CN, SN, Q, QN);
  input SI; input D; input SE; input CP; input CN; input SN; output Q; output QN;
  wire snb; wire ds; wire dg;
  INVD i (.I(SN), .ZN(snb));
  OR2D s (.A1(D), .A2(snb), .Z(ds));
  AN2D g (.A1(ds), .A2(CN), .Z(dg));
  SDFD f (.SI(SI), .D(dg), .SE(SE), .CP(CP), .Q(Q), .QN(QN));
endmodule

// ---- multi-bit banks: internal scan daisy chain SI -> Q1 -> Q2 -> ... ----
module MB2SRLSDFQD (CP, D1, D2, Q1, Q2, SE, SI);
  input CP; input D1; input D2; output Q1; output Q2; input SE; input SI;
  SDFQD u1 (.SI(SI), .D(D1), .SE(SE), .CP(CP), .Q(Q1));
  SDFQD u2 (.SI(Q1), .D(D2), .SE(SE), .CP(CP), .Q(Q2));
endmodule

module MB4SRLSDFQD (CP, D1, D2, D3, D4, Q1, Q2, Q3, Q4, SE, SI);
  input CP; input D1; input D2; input D3; input D4;
  output Q1; output Q2; output Q3; output Q4; input SE; input SI;
  SDFQD u1 (.SI(SI), .D(D1), .SE(SE), .CP(CP), .Q(Q1));
  SDFQD u2 (.SI(Q1), .D(D2), .SE(SE), .CP(CP), .Q(Q2));
  SDFQD u3 (.SI(Q2), .D(D3), .SE(SE), .CP(CP), .Q(Q3));
  SDFQD u4 (.SI(Q3), .D(D4), .SE(SE), .CP(CP), .Q(Q4));
endmodule

module MB2SRLSDFKCNQD (CN, CP, D1, D2, Q1, Q2, SE, SI);
  input CN; input CP; input D1; input D2; output Q1; output Q2; input SE; input SI;
  SDFKCNQD u1 (.SI(SI), .D(D1), .SE(SE), .CP(CP), .CN(CN), .Q(Q1));
  SDFKCNQD u2 (.SI(Q1), .D(D2), .SE(SE), .CP(CP), .CN(CN), .Q(Q2));
endmodule

module MB4SRLSDFKCNQD (SI, D1, D2, D3, D4, SE, CP, CN, Q1, Q2, Q3, Q4);
  input SI; input D1; input D2; input D3; input D4; input SE; input CP; input CN;
  output Q1; output Q2; output Q3; output Q4;
  SDFKCNQD u1 (.SI(SI), .D(D1), .SE(SE), .CP(CP), .CN(CN), .Q(Q1));
  SDFKCNQD u2 (.SI(Q1), .D(D2), .SE(SE), .CP(CP), .CN(CN), .Q(Q2));
  SDFKCNQD u3 (.SI(Q2), .D(D3), .SE(SE), .CP(CP), .CN(CN), .Q(Q3));
  SDFKCNQD u4 (.SI(Q3), .D(D4), .SE(SE), .CP(CP), .CN(CN), .Q(Q4));
endmodule

// Deviation D-MB-CDN vs vendor mbdff.v: CDN is an ASYNCHRONOUS clear (SDFCNQD).
module MB2SRLSDFCNQD (CDN, CP, D1, D2, Q1, Q2, SE, SI);
  input CDN; input CP; input D1; input D2; output Q1; output Q2; input SE; input SI;
  SDFCNQD u1 (.SI(SI), .D(D1), .SE(SE), .CP(CP), .CDN(CDN), .Q(Q1));
  SDFCNQD u2 (.SI(Q1), .D(D2), .SE(SE), .CP(CP), .CDN(CDN), .Q(Q2));
endmodule

module MB4SRLSDFCNQD (CDN, CP, D1, D2, D3, D4, Q1, Q2, Q3, Q4, SE, SI);
  input CDN; input CP; input D1; input D2; input D3; input D4;
  output Q1; output Q2; output Q3; output Q4; input SE; input SI;
  SDFCNQD u1 (.SI(SI), .D(D1), .SE(SE), .CP(CP), .CDN(CDN), .Q(Q1));
  SDFCNQD u2 (.SI(Q1), .D(D2), .SE(SE), .CP(CP), .CDN(CDN), .Q(Q2));
  SDFCNQD u3 (.SI(Q2), .D(D3), .SE(SE), .CP(CP), .CDN(CDN), .Q(Q3));
  SDFCNQD u4 (.SI(Q3), .D(D4), .SE(SE), .CP(CP), .CDN(CDN), .Q(Q4));
endmodule
