mov x10, #0
subs xzr, x10, #1

prfm pldl1keep, [sp]
prfm pldl1strm, [sp, #8]
prfm pldl2keep, [sp, #16]
prfm pldl2strm, [sp, #64]
prfm pldl3keep, [sp, #128]
prfm pldl3strm, [sp, #32760]
prfm plil1keep, [x0]
prfm plil1strm, [x1, #8]
prfm plil2keep, [x2, #16]
prfm plil2strm, [x3, #24]
prfm plil3keep, [x4, #32]
prfm plil3strm, [x5, #40]
prfm pstl1keep, [sp]
prfm pstl1strm, [sp, #16]
prfm pstl2keep, [x6, #64]
prfm pstl2strm, [x7, #128]
prfm pstl3keep, [x8, #256]
prfm pstl3strm, [x9, #512]

prfm pldl1keep, [sp, x0]
prfm pldl1strm, [sp, x1, lsl #3]
prfm pstl1keep, [x0, x2, sxtx #3]
prfm pldl2keep, [x0, w3, uxtw #3]
prfm plil1keep, [x0, w4, sxtw #0]

prfm pldl1keep, [x10]

sub sp, sp, #8
prfm pldl1keep, [sp]
add sp, sp, #8
