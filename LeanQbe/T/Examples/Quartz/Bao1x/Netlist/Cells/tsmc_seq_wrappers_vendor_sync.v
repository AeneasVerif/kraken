// Vendor-sync negative-control composite sequential cell wrappers (Task BQ-1b, Design D3).
// Exists SOLELY for negative controls; differs from tsmc_seq_wrappers.v ONLY in
// MB2SRLSDFCNQD and MB4SRLSDFCNQD (instantiating sync SDFKCNQD with .CN(CDN), as mbdff.v).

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

// Vendor mbdff.v negative-control version: bank of sync SDFKCNQD with .CN(CDN).
module MB2SRLSDFCNQD (CDN, CP, D1, D2, Q1, Q2, SE, SI);
  input CDN; input CP; input D1; input D2; output Q1; output Q2; input SE; input SI;
  SDFKCNQD u1 (.SI(SI), .D(D1), .SE(SE), .CP(CP), .CN(CDN), .Q(Q1));
  SDFKCNQD u2 (.SI(Q1), .D(D2), .SE(SE), .CP(CP), .CN(CDN), .Q(Q2));
endmodule

module MB4SRLSDFCNQD (CDN, CP, D1, D2, D3, D4, Q1, Q2, Q3, Q4, SE, SI);
  input CDN; input CP; input D1; input D2; input D3; input D4;
  output Q1; output Q2; output Q3; output Q4; input SE; input SI;
  SDFKCNQD u1 (.SI(SI), .D(D1), .SE(SE), .CP(CP), .CN(CDN), .Q(Q1));
  SDFKCNQD u2 (.SI(Q1), .D(D2), .SE(SE), .CP(CP), .CN(CDN), .Q(Q2));
  SDFKCNQD u3 (.SI(Q2), .D(D3), .SE(SE), .CP(CP), .CN(CDN), .Q(Q3));
  SDFKCNQD u4 (.SI(Q3), .D(D4), .SE(SE), .CP(CP), .CN(CDN), .Q(Q4));
endmodule
