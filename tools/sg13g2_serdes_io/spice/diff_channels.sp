* High-Bragg (>60 GHz) Causal 100-ohm Differential Lossy PCB Channels (Compact Hierarchical Form)
* Mathematically identical to the flattened RLCG ladder (<0.0001 dB AC S21 delta across 0.1-32 GHz).

.subckt diff_rlcg_sec inp inn outp outn vss la=1e-10 rdc=1e-2 lsk=1e-11 rsk=1 c0=1e-13 cd=1e-14 rd=1e3
LpA inp pmA {la}
RpA pmA pmB {rdc}
Lskp pmB pmC {lsk}
Rskp pmB pmC {rsk}
Cp pmC vss {c0}
Cdp pmC pd {cd}
Rdp pd vss {rd}
LpB pmC outp {la}
LnA inn nmA {la}
RnA nmA nmB {rdc}
Lskn nmB nmC {lsk}
Rskn nmB nmC {rsk}
Cn nmC vss {c0}
Cdn nmC nd {cd}
Rdn nd vss {rd}
LnB nmC outn {la}
.ends diff_rlcg_sec

.subckt diff_rlcg_x8 inp inn outp outn vss la=1e-10 rdc=1e-2 lsk=1e-11 rsk=1 c0=1e-13 cd=1e-14 rd=1e3
X0 inp inn p1 n1 vss diff_rlcg_sec la={la} rdc={rdc} lsk={lsk} rsk={rsk} c0={c0} cd={cd} rd={rd}
X1 p1  n1  p2 n2 vss diff_rlcg_sec la={la} rdc={rdc} lsk={lsk} rsk={rsk} c0={c0} cd={cd} rd={rd}
X2 p2  n2  p3 n3 vss diff_rlcg_sec la={la} rdc={rdc} lsk={lsk} rsk={rsk} c0={c0} cd={cd} rd={rd}
X3 p3  n3  p4 n4 vss diff_rlcg_sec la={la} rdc={rdc} lsk={lsk} rsk={rsk} c0={c0} cd={cd} rd={rd}
X4 p4  n4  p5 n5 vss diff_rlcg_sec la={la} rdc={rdc} lsk={lsk} rsk={rsk} c0={c0} cd={cd} rd={rd}
X5 p5  n5  p6 n6 vss diff_rlcg_sec la={la} rdc={rdc} lsk={lsk} rsk={rsk} c0={c0} cd={cd} rd={rd}
X6 p6  n6  p7 n7 vss diff_rlcg_sec la={la} rdc={rdc} lsk={lsk} rsk={rsk} c0={c0} cd={cd} rd={rd}
X7 p7  n7  outp outn vss diff_rlcg_sec la={la} rdc={rdc} lsk={lsk} rsk={rsk} c0={c0} cd={cd} rd={rd}
.ends diff_rlcg_x8

.subckt ch_vsr_6db inp inn outp outn vss
X0 inp inn p1 n1 vss diff_rlcg_x8 la=1.1607e-10 rdc=3.5714e-02 lsk=1.4286e-11 rsk=2.5893e+00 c0=9.2857e-14 cd=1.3000e-14 rd=3.7333e+03
X1 p1 n1 p2 n2 vss diff_rlcg_x8 la=1.1607e-10 rdc=3.5714e-02 lsk=1.4286e-11 rsk=2.5893e+00 c0=9.2857e-14 cd=1.3000e-14 rd=3.7333e+03
X2 p2 n2 p3 n3 vss diff_rlcg_x8 la=1.1607e-10 rdc=3.5714e-02 lsk=1.4286e-11 rsk=2.5893e+00 c0=9.2857e-14 cd=1.3000e-14 rd=3.7333e+03
X3 p3 n3 p4 n4 vss diff_rlcg_x8 la=1.1607e-10 rdc=3.5714e-02 lsk=1.4286e-11 rsk=2.5893e+00 c0=9.2857e-14 cd=1.3000e-14 rd=3.7333e+03
X4 p4 n4 p5 n5 vss diff_rlcg_x8 la=1.1607e-10 rdc=3.5714e-02 lsk=1.4286e-11 rsk=2.5893e+00 c0=9.2857e-14 cd=1.3000e-14 rd=3.7333e+03
X5 p5 n5 p6 n6 vss diff_rlcg_x8 la=1.1607e-10 rdc=3.5714e-02 lsk=1.4286e-11 rsk=2.5893e+00 c0=9.2857e-14 cd=1.3000e-14 rd=3.7333e+03
X6 p6 n6 outp outn vss diff_rlcg_x8 la=1.1607e-10 rdc=3.5714e-02 lsk=1.4286e-11 rsk=2.5893e+00 c0=9.2857e-14 cd=1.3000e-14 rd=3.7333e+03
.ends ch_vsr_6db

.subckt ch_sr_12db inp inn outp outn vss
X0 inp inn p1 n1 vss diff_rlcg_x8 la=1.2500e-10 rdc=6.2500e-02 lsk=2.5000e-11 rsk=4.5312e+00 c0=1.0000e-13 cd=1.4000e-14 rd=2.0000e+03
X1 p1 n1 p2 n2 vss diff_rlcg_x8 la=1.2500e-10 rdc=6.2500e-02 lsk=2.5000e-11 rsk=4.5312e+00 c0=1.0000e-13 cd=1.4000e-14 rd=2.0000e+03
X2 p2 n2 p3 n3 vss diff_rlcg_x8 la=1.2500e-10 rdc=6.2500e-02 lsk=2.5000e-11 rsk=4.5312e+00 c0=1.0000e-13 cd=1.4000e-14 rd=2.0000e+03
X3 p3 n3 p4 n4 vss diff_rlcg_x8 la=1.2500e-10 rdc=6.2500e-02 lsk=2.5000e-11 rsk=4.5312e+00 c0=1.0000e-13 cd=1.4000e-14 rd=2.0000e+03
X4 p4 n4 p5 n5 vss diff_rlcg_x8 la=1.2500e-10 rdc=6.2500e-02 lsk=2.5000e-11 rsk=4.5312e+00 c0=1.0000e-13 cd=1.4000e-14 rd=2.0000e+03
X5 p5 n5 p6 n6 vss diff_rlcg_x8 la=1.2500e-10 rdc=6.2500e-02 lsk=2.5000e-11 rsk=4.5312e+00 c0=1.0000e-13 cd=1.4000e-14 rd=2.0000e+03
X6 p6 n6 p7 n7 vss diff_rlcg_x8 la=1.2500e-10 rdc=6.2500e-02 lsk=2.5000e-11 rsk=4.5312e+00 c0=1.0000e-13 cd=1.4000e-14 rd=2.0000e+03
X7 p7 n7 outp outn vss diff_rlcg_x8 la=1.2500e-10 rdc=6.2500e-02 lsk=2.5000e-11 rsk=4.5312e+00 c0=1.0000e-13 cd=1.4000e-14 rd=2.0000e+03
.ends ch_sr_12db

.subckt ch_mr_16db inp inn outp outn vss
X0 inp inn p1 n1 vss diff_rlcg_x8 la=1.2500e-10 rdc=9.3750e-02 lsk=3.2813e-11 rsk=6.4062e+00 c0=1.0000e-13 cd=1.4000e-14 rd=1.4545e+03
X1 p1 n1 p2 n2 vss diff_rlcg_x8 la=1.2500e-10 rdc=9.3750e-02 lsk=3.2813e-11 rsk=6.4062e+00 c0=1.0000e-13 cd=1.4000e-14 rd=1.4545e+03
X2 p2 n2 p3 n3 vss diff_rlcg_x8 la=1.2500e-10 rdc=9.3750e-02 lsk=3.2813e-11 rsk=6.4062e+00 c0=1.0000e-13 cd=1.4000e-14 rd=1.4545e+03
X3 p3 n3 p4 n4 vss diff_rlcg_x8 la=1.2500e-10 rdc=9.3750e-02 lsk=3.2813e-11 rsk=6.4062e+00 c0=1.0000e-13 cd=1.4000e-14 rd=1.4545e+03
X4 p4 n4 p5 n5 vss diff_rlcg_x8 la=1.2500e-10 rdc=9.3750e-02 lsk=3.2813e-11 rsk=6.4062e+00 c0=1.0000e-13 cd=1.4000e-14 rd=1.4545e+03
X5 p5 n5 p6 n6 vss diff_rlcg_x8 la=1.2500e-10 rdc=9.3750e-02 lsk=3.2813e-11 rsk=6.4062e+00 c0=1.0000e-13 cd=1.4000e-14 rd=1.4545e+03
X6 p6 n6 p7 n7 vss diff_rlcg_x8 la=1.2500e-10 rdc=9.3750e-02 lsk=3.2813e-11 rsk=6.4062e+00 c0=1.0000e-13 cd=1.4000e-14 rd=1.4545e+03
X7 p7 n7 outp outn vss diff_rlcg_x8 la=1.2500e-10 rdc=9.3750e-02 lsk=3.2813e-11 rsk=6.4062e+00 c0=1.0000e-13 cd=1.4000e-14 rd=1.4545e+03
.ends ch_mr_16db

.subckt ch_lr_22db inp inn outp outn vss
X0 inp inn p1 n1 vss diff_rlcg_x8 la=1.2500e-10 rdc=1.2500e-01 lsk=4.1667e-11 rsk=8.6111e+00 c0=1.0000e-13 cd=1.4000e-14 rd=1.0588e+03
X1 p1 n1 p2 n2 vss diff_rlcg_x8 la=1.2500e-10 rdc=1.2500e-01 lsk=4.1667e-11 rsk=8.6111e+00 c0=1.0000e-13 cd=1.4000e-14 rd=1.0588e+03
X2 p2 n2 p3 n3 vss diff_rlcg_x8 la=1.2500e-10 rdc=1.2500e-01 lsk=4.1667e-11 rsk=8.6111e+00 c0=1.0000e-13 cd=1.4000e-14 rd=1.0588e+03
X3 p3 n3 p4 n4 vss diff_rlcg_x8 la=1.2500e-10 rdc=1.2500e-01 lsk=4.1667e-11 rsk=8.6111e+00 c0=1.0000e-13 cd=1.4000e-14 rd=1.0588e+03
X4 p4 n4 p5 n5 vss diff_rlcg_x8 la=1.2500e-10 rdc=1.2500e-01 lsk=4.1667e-11 rsk=8.6111e+00 c0=1.0000e-13 cd=1.4000e-14 rd=1.0588e+03
X5 p5 n5 p6 n6 vss diff_rlcg_x8 la=1.2500e-10 rdc=1.2500e-01 lsk=4.1667e-11 rsk=8.6111e+00 c0=1.0000e-13 cd=1.4000e-14 rd=1.0588e+03
X6 p6 n6 p7 n7 vss diff_rlcg_x8 la=1.2500e-10 rdc=1.2500e-01 lsk=4.1667e-11 rsk=8.6111e+00 c0=1.0000e-13 cd=1.4000e-14 rd=1.0588e+03
X7 p7 n7 p8 n8 vss diff_rlcg_x8 la=1.2500e-10 rdc=1.2500e-01 lsk=4.1667e-11 rsk=8.6111e+00 c0=1.0000e-13 cd=1.4000e-14 rd=1.0588e+03
X8 p8 n8 outp outn vss diff_rlcg_x8 la=1.2500e-10 rdc=1.2500e-01 lsk=4.1667e-11 rsk=8.6111e+00 c0=1.0000e-13 cd=1.4000e-14 rd=1.0588e+03
.ends ch_lr_22db
