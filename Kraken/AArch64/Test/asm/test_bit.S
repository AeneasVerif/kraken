// Prepare distinct source, destination, and mask vectors from GPRs
dup v0.2d, x0
dup v1.2d, x1
dup v2.2d, x2
dup v3.2d, x3
dup v4.2d, x4

// 128-bit bit insert
bit v0.16b, v1.16b, v2.16b

// 64-bit bit insert (must zero upper 64 bits of v3)
bit v3.8b, v1.8b, v2.8b

// Constant masks: all-zeros keeps dest, all-ones copies src
movi v5.16b, #0
movi v6.16b, #0xff
dup v7.2d, x5
dup v8.2d, x6
bit v7.16b, v4.16b, v5.16b
bit v8.16b, v4.16b, v6.16b
