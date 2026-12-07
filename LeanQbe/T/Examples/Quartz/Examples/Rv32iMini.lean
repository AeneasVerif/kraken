/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Syntax
public import LeanQbe.T.Examples.Quartz.Transform
public import LeanQbe.T.Examples.Quartz.Wf
public import LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
public import LeanQbe.T.Examples.Quartz.Examples.Rv32iAlu
public import LeanQbe.T.Examples.Quartz.Backend.BitsPack
public import LeanQbe.T.Examples.Quartz.Backend.WordNetlist
public import LeanQbe.T.Examples.Quartz.Backend.Bitblast
public import LeanQbe.T.Examples.Quartz.Backend.FastLower
public import LeanQbe.T.Examples.Quartz.Backend.CecBridge
public import LeanQbe.T.Examples.Quartz.Backend.PdrBridge
public import LeanQbe.T.Examples.Quartz.Backend.QuartzCec
public import LeanQbe.T.Examples.Cec.BvFraigVerify
public import LeanQbe.T.Examples.Cec.IndInv.Model
public import LeanQbe.T.Examples.Cec.Netlist.Syntax
public import LeanQbe.T.Examples.Cec.Ref.Miter
public import LeanQbe.T.Examples.Cec.Seq.Aiger
public import LeanQbe.T.Examples.Cec.Seq.Aiger19
public import LeanQbe.T.Examples.Cec.Seq.SelfComp

/-!
# Synthesizable Mini-RV32I Core & Constant-Time ALU Pipeline (`Quartz.Examples.Rv32iMini`)

Proves `<= std3` (`0` behavioral Verilog/SV semantics, `0` unsafe axioms):
1. **Synthesizable Mini-RV32I Core (`rv32iMiniCore` : `QSeqModule`):** 32-bit RV32I decoding,
   EX/WB forwarding bypass, 4×8 register file (`x0 == 0`), 10-op ALU, and 6-op branch execution,
   verified end-to-end against a structural `DFF_ARST` + standard-cell netlist
   (`rv32iMiniCore_traceEquiv_netlist`), unbounded `x0 == 0` safety (`rv32iMiniCore_x0_safe`),
   and writeback control noninterference (`rv32iMiniCore_nonInterference`).
2. **Constant-Time Secret-Operand RV32I ALU Pipeline (`rv32iCtAluPipe`):** verified `x0 == 0`
   inductive safety (`rv32iCtAluPipe_x0_safe`) and 2-copy self-composition constant-time
   noninterference (`rv32iCtAluPipe_nonInterference`).
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Examples.Rv32iCore

open LeanQbe.T.Examples
open LeanQbe.T.Examples.Bitblast.Ref
open LeanQbe.T.Examples.Bitblast.Ref.BVProg (u32Bound)
open LeanQbe.T.Examples.Cec
open LeanQbe.T.Examples.Cec.Ref
open LeanQbe.T.Examples.Cec.Seq
open LeanQbe.T.Examples.Cec.IndInv
open LeanQbe.T.Examples.Cec.Netlist
open LeanQbe.T.Examples.Quartz
open LeanQbe.T.Examples.Quartz.Backend
open LeanQbe.T.Examples.Quartz.Examples.Rv32iSpec
open LeanQbe.T.Examples.Quartz.Examples.Rv32iAlu

section MiniAndCtVerification

set_option maxRecDepth 262144
set_option maxHeartbeats 2000000

@[expose] public section

@[reducible] def mqfst {var fn} {a b : QType} (e : QExpr var fn (.pair a b)) :
    QExpr var fn a :=
  .get (.pairL .hole b) e .tt

@[reducible] def mqsnd {var fn} {a b : QType} (e : QExpr var fn (.pair a b)) :
    QExpr var fn b :=
  .get (.pairR a .hole) e .tt

def mF (y : Nat) : CombNetDriver := ⟨y, .const false⟩
def mT (y : Nat) : CombNetDriver := ⟨y, .const true⟩
def mB (y a : Nat) : CombNetDriver := ⟨y, .net a⟩
def mN (y a : Nat) : CombNetDriver := ⟨y, .not (.net a)⟩
def mA (y a b : Nat) : CombNetDriver := ⟨y, .and (.net a) (.net b)⟩
def mO (y a b : Nat) : CombNetDriver := ⟨y, .or (.net a) (.net b)⟩
def mX (y a b : Nat) : CombNetDriver := ⟨y, .xor (.net a) (.net b)⟩
def mI (y s t f : Nat) : CombNetDriver := ⟨y, .ite (.net s) (.net t) (.net f)⟩

def miniDrvs : List CombNetDriver := [
  mN 161 4, mN 162 5, mN 163 8, mA 164 2 3, mA 165 164 161, mA 166 165 162, mA 167 166 6
  , mA 168 167 7, mA 169 168 163, mN 170 4, mN 171 5, mN 172 7, mN 173 8, mA 174 2 3
  , mA 175 174 170, mA 176 175 171, mA 177 176 6, mA 178 177 172, mA 179 178 173, mN 180 4
  , mN 181 5, mN 182 6, mA 183 2 3, mA 184 183 180, mA 185 184 181, mA 186 185 182, mA 187 186 7
  , mA 188 187 8, mN 189 5, mN 190 8, mA 191 2 3, mA 192 191 4, mA 193 192 189, mA 194 193 6
  , mA 195 194 7, mA 196 195 190, mN 197 5, mN 198 7, mN 199 8, mA 200 2 3, mA 201 200 4
  , mA 202 201 197, mA 203 202 6, mA 204 203 198, mA 205 204 199, mN 206 6, mA 207 2 3
  , mA 208 207 4, mA 209 208 5, mA 210 209 206, mA 211 210 7, mA 212 211 8, mN 213 5, mN 214 6
  , mA 215 2 3, mA 216 215 4, mA 217 216 213, mA 218 217 214, mA 219 218 7, mA 220 219 8
  , mO 221 169 179, mN 222 14, mN 223 15, mN 224 16, mA 225 222 223, mA 226 225 224, mN 227 15
  , mA 228 14 227, mA 229 228 16, mA 230 169 226, mA 231 221 229, mO 232 230 231, mA 233 232 32
  , mF 234, mF 235, mF 236, mF 237, mF 238, mF 239, mF 240, mF 241, mF 242, mF 243, mF 244
  , mF 245, mF 246, mF 247, mF 248, mI 249 221 14 237, mI 250 221 15 238, mI 251 221 16 239
  , mI 252 221 233 240, mI 253 188 14 234, mI 254 188 15 235, mI 255 188 16 236, mO 256 196 205
  , mO 257 212 220, mO 258 221 256, mO 259 258 257, mN 260 9, mN 261 10, mA 262 260 261
  , mN 263 262, mA 264 259 263, mF 265, mF 266, mI 267 188 265 22, mI 268 188 10 23
  , mI 269 188 11 24, mI 270 188 12 25, mI 271 188 13 26, mI 272 188 27 27, mI 273 188 28 28
  , mI 274 188 29 29, mI 275 212 266 267, mI 276 212 23 268, mI 277 212 24 269
  , mI 278 212 25 270, mI 279 212 26 271, mI 280 212 27 272, mI 281 212 28 273
  , mI 282 212 29 274, mI 283 256 241 275, mI 284 256 242 276, mI 285 256 243 277
  , mI 286 256 244 278, mI 287 256 245 279, mI 288 256 246 280, mI 289 256 247 281
  , mI 290 256 248 282, mN 291 35, mN 292 36, mA 293 291 292, mN 294 293, mA 295 34 294
  , mN 296 18, mA 297 17 296, mN 298 17, mA 299 298 18, mI 300 299 61 53, mI 301 299 62 54
  , mI 302 299 63 55, mI 303 299 64 56, mI 304 299 65 57, mI 305 299 66 58, mI 306 299 67 59
  , mI 307 299 68 60, mI 308 297 69 300, mI 309 297 70 301, mI 310 297 71 302, mI 311 297 72 303
  , mI 312 297 73 304, mI 313 297 74 305, mI 314 297 75 306, mI 315 297 76 307, mX 316 17 35
  , mX 317 18 36, mO 318 316 317, mN 319 318, mA 320 295 319, mI 321 320 37 308
  , mI 322 320 38 309, mI 323 320 39 310, mI 324 320 40 311, mI 325 320 41 312
  , mI 326 320 42 313, mI 327 320 43 314, mI 328 320 44 315, mN 329 17, mN 330 18
  , mA 331 329 330, mI 332 331 241 321, mI 333 331 242 322, mI 334 331 243 323
  , mI 335 331 244 324, mI 336 331 245 325, mI 337 331 246 326, mI 338 331 247 327
  , mI 339 331 248 328, mN 340 23, mA 341 22 340, mN 342 22, mA 343 342 23, mI 344 343 61 53
  , mI 345 343 62 54, mI 346 343 63 55, mI 347 343 64 56, mI 348 343 65 57, mI 349 343 66 58
  , mI 350 343 67 59, mI 351 343 68 60, mI 352 341 69 344, mI 353 341 70 345, mI 354 341 71 346
  , mI 355 341 72 347, mI 356 341 73 348, mI 357 341 74 349, mI 358 341 75 350
  , mI 359 341 76 351, mX 360 22 35, mX 361 23 36, mO 362 360 361, mN 363 362, mA 364 295 363
  , mI 365 364 37 352, mI 366 364 38 353, mI 367 364 39 354, mI 368 364 40 355
  , mI 369 364 41 356, mI 370 364 42 357, mI 371 364 43 358, mI 372 364 44 359, mN 373 22
  , mN 374 23, mA 375 373 374, mI 376 375 241 365, mI 377 375 242 366, mI 378 375 243 367
  , mI 379 375 244 368, mI 380 375 245 369, mI 381 375 246 370, mI 382 375 247 371
  , mI 383 375 248 372, mI 384 179 283 376, mI 385 179 284 377, mI 386 179 285 378
  , mI 387 179 286 379, mI 388 179 287 380, mI 389 179 288 381, mI 390 179 289 382
  , mI 391 179 290 383, mF 392, mX 393 332 384, mX 394 393 392, mA 395 332 384, mA 396 392 393
  , mO 397 395 396, mX 398 333 385, mX 399 398 397, mA 400 333 385, mA 401 397 398
  , mO 402 400 401, mX 403 334 386, mX 404 403 402, mA 405 334 386, mA 406 402 403
  , mO 407 405 406, mX 408 335 387, mX 409 408 407, mA 410 335 387, mA 411 407 408
  , mO 412 410 411, mX 413 336 388, mX 414 413 412, mA 415 336 388, mA 416 412 413
  , mO 417 415 416, mX 418 337 389, mX 419 418 417, mA 420 337 389, mA 421 417 418
  , mO 422 420 421, mX 423 338 390, mX 424 423 422, mA 425 338 390, mA 426 422 423
  , mO 427 425 426, mX 428 339 391, mX 429 428 427, mA 430 339 391, mA 431 427 428
  , mO 432 430 431, mN 433 384, mN 434 385, mN 435 386, mN 436 387, mN 437 388, mN 438 389
  , mN 439 390, mN 440 391, mT 441, mX 442 332 433, mX 443 442 441, mA 444 332 433
  , mA 445 441 442, mO 446 444 445, mX 447 333 434, mX 448 447 446, mA 449 333 434
  , mA 450 446 447, mO 451 449 450, mX 452 334 435, mX 453 452 451, mA 454 334 435
  , mA 455 451 452, mO 456 454 455, mX 457 335 436, mX 458 457 456, mA 459 335 436
  , mA 460 456 457, mO 461 459 460, mX 462 336 437, mX 463 462 461, mA 464 336 437
  , mA 465 461 462, mO 466 464 465, mX 467 337 438, mX 468 467 466, mA 469 337 438
  , mA 470 466 467, mO 471 469 470, mX 472 338 439, mX 473 472 471, mA 474 338 439
  , mA 475 471 472, mO 476 474 475, mX 477 339 440, mX 478 477 476, mA 479 339 440
  , mA 480 476 477, mO 481 479 480, mN 482 481, mN 483 339, mN 484 391, mN 485 384, mN 486 385
  , mN 487 386, mN 488 387, mN 489 388, mN 490 389, mN 491 390, mN 492 484, mT 493
  , mX 494 332 485, mX 495 494 493, mA 496 332 485, mA 497 493 494, mO 498 496 497
  , mX 499 333 486, mX 500 499 498, mA 501 333 486, mA 502 498 499, mO 503 501 502
  , mX 504 334 487, mX 505 504 503, mA 506 334 487, mA 507 503 504, mO 508 506 507
  , mX 509 335 488, mX 510 509 508, mA 511 335 488, mA 512 508 509, mO 513 511 512
  , mX 514 336 489, mX 515 514 513, mA 516 336 489, mA 517 513 514, mO 518 516 517
  , mX 519 337 490, mX 520 519 518, mA 521 337 490, mA 522 518 519, mO 523 521 522
  , mX 524 338 491, mX 525 524 523, mA 526 338 491, mA 527 523 524, mO 528 526 527
  , mX 529 483 492, mX 530 529 528, mA 531 483 492, mA 532 528 529, mO 533 531 532, mN 534 533
  , mF 535, mF 536, mF 537, mF 538, mF 539, mF 540, mF 541, mF 542, mF 543, mF 544, mF 545
  , mF 546, mF 547, mF 548, mX 549 332 384, mX 550 333 385, mX 551 334 386, mX 552 335 387
  , mX 553 336 388, mX 554 337 389, mX 555 338 390, mX 556 339 391, mO 557 332 384
  , mO 558 333 385, mO 559 334 386, mO 560 335 387, mO 561 336 388, mO 562 337 389
  , mO 563 338 390, mO 564 339 391, mA 565 332 384, mA 566 333 385, mA 567 334 386
  , mA 568 335 387, mA 569 336 388, mA 570 337 389, mA 571 338 390, mA 572 339 391, mF 573
  , mF 574, mF 575, mF 576, mF 577, mF 578, mF 579, mF 580, mI 581 384 573 332
  , mI 582 384 332 333, mI 583 384 333 334, mI 584 384 334 335, mI 585 384 335 336
  , mI 586 384 336 337, mI 587 384 337 338, mI 588 384 338 339, mI 589 385 573 581
  , mI 590 385 574 582, mI 591 385 581 583, mI 592 385 582 584, mI 593 385 583 585
  , mI 594 385 584 586, mI 595 385 585 587, mI 596 385 586 588, mI 597 386 573 589
  , mI 598 386 574 590, mI 599 386 575 591, mI 600 386 576 592, mI 601 386 589 593
  , mI 602 386 590 594, mI 603 386 591 595, mI 604 386 592 596, mN 605 249, mN 606 250
  , mN 607 251, mA 608 605 606, mA 609 608 607, mA 610 609 252, mN 611 250, mN 612 251
  , mN 613 252, mA 614 249 611, mA 615 614 612, mA 616 615 613, mN 617 249, mN 618 251
  , mN 619 252, mA 620 617 250, mA 621 620 618, mA 622 621 619, mN 623 251, mN 624 252
  , mA 625 249 250, mA 626 625 623, mA 627 626 624, mN 628 249, mN 629 250, mN 630 252
  , mA 631 628 629, mA 632 631 251, mA 633 632 630, mN 634 250, mN 635 252, mA 636 249 634
  , mA 637 636 251, mA 638 637 635, mN 639 250, mA 640 249 639, mA 641 640 251, mA 642 641 252
  , mN 643 249, mN 644 252, mA 645 643 250, mA 646 645 251, mA 647 646 644, mN 648 252
  , mA 649 249 250, mA 650 649 251, mA 651 650 648, mA 652 642 339, mI 653 384 333 332
  , mI 654 384 334 333, mI 655 384 335 334, mI 656 384 336 335, mI 657 384 337 336
  , mI 658 384 338 337, mI 659 384 339 338, mI 660 384 652 339, mI 661 385 655 653
  , mI 662 385 656 654, mI 663 385 657 655, mI 664 385 658 656, mI 665 385 659 657
  , mI 666 385 660 658, mI 667 385 652 659, mI 668 385 652 660, mI 669 386 665 661
  , mI 670 386 666 662, mI 671 386 667 663, mI 672 386 668 664, mI 673 386 652 665
  , mI 674 386 652 666, mI 675 386 652 667, mI 676 386 652 668, mI 677 651 565 394
  , mI 678 651 566 399, mI 679 651 567 404, mI 680 651 568 409, mI 681 651 569 414
  , mI 682 651 570 419, mI 683 651 571 424, mI 684 651 572 429, mI 685 647 557 677
  , mI 686 647 558 678, mI 687 647 559 679, mI 688 647 560 680, mI 689 647 561 681
  , mI 690 647 562 682, mI 691 647 563 683, mI 692 647 564 684, mO 693 638 642
  , mI 694 693 669 685, mI 695 693 670 686, mI 696 693 671 687, mI 697 693 672 688
  , mI 698 693 673 689, mI 699 693 674 690, mI 700 693 675 691, mI 701 693 676 692
  , mI 702 633 549 694, mI 703 633 550 695, mI 704 633 551 696, mI 705 633 552 697
  , mI 706 633 553 698, mI 707 633 554 699, mI 708 633 555 700, mI 709 633 556 701
  , mI 710 627 482 702, mI 711 627 542 703, mI 712 627 543 704, mI 713 627 544 705
  , mI 714 627 545 706, mI 715 627 546 707, mI 716 627 547 708, mI 717 627 548 709
  , mI 718 622 534 710, mI 719 622 535 711, mI 720 622 536 712, mI 721 622 537 713
  , mI 722 622 538 714, mI 723 622 539 715, mI 724 622 540 716, mI 725 622 541 717
  , mI 726 616 597 718, mI 727 616 598 719, mI 728 616 599 720, mI 729 616 600 721
  , mI 730 616 601 722, mI 731 616 602 723, mI 732 616 603 724, mI 733 616 604 725
  , mI 734 610 443 726, mI 735 610 448 727, mI 736 610 453 728, mI 737 610 458 729
  , mI 738 610 463 730, mI 739 610 468 731, mI 740 610 473 732, mI 741 610 478 733
  , mX 742 332 376, mX 743 333 377, mX 744 334 378, mX 745 335 379, mX 746 336 380
  , mX 747 337 381, mX 748 338 382, mX 749 339 383, mO 750 742 743, mO 751 750 744
  , mO 752 751 745, mO 753 752 746, mO 754 753 747, mO 755 754 748, mO 756 755 749, mN 757 756
  , mN 758 376, mN 759 377, mN 760 378, mN 761 379, mN 762 380, mN 763 381, mN 764 382
  , mN 765 383, mT 766, mX 767 332 758, mX 768 767 766, mA 769 332 758, mA 770 766 767
  , mO 771 769 770, mX 772 333 759, mX 773 772 771, mA 774 333 759, mA 775 771 772
  , mO 776 774 775, mX 777 334 760, mX 778 777 776, mA 779 334 760, mA 780 776 777
  , mO 781 779 780, mX 782 335 761, mX 783 782 781, mA 784 335 761, mA 785 781 782
  , mO 786 784 785, mX 787 336 762, mX 788 787 786, mA 789 336 762, mA 790 786 787
  , mO 791 789 790, mX 792 337 763, mX 793 792 791, mA 794 337 763, mA 795 791 792
  , mO 796 794 795, mX 797 338 764, mX 798 797 796, mA 799 338 764, mA 800 796 797
  , mO 801 799 800, mX 802 339 765, mX 803 802 801, mA 804 339 765, mA 805 801 802
  , mO 806 804 805, mN 807 806, mN 808 339, mN 809 383, mN 810 376, mN 811 377, mN 812 378
  , mN 813 379, mN 814 380, mN 815 381, mN 816 382, mN 817 809, mT 818, mX 819 332 810
  , mX 820 819 818, mA 821 332 810, mA 822 818 819, mO 823 821 822, mX 824 333 811
  , mX 825 824 823, mA 826 333 811, mA 827 823 824, mO 828 826 827, mX 829 334 812
  , mX 830 829 828, mA 831 334 812, mA 832 828 829, mO 833 831 832, mX 834 335 813
  , mX 835 834 833, mA 836 335 813, mA 837 833 834, mO 838 836 837, mX 839 336 814
  , mX 840 839 838, mA 841 336 814, mA 842 838 839, mO 843 841 842, mX 844 337 815
  , mX 845 844 843, mA 846 337 815, mA 847 843 844, mO 848 846 847, mX 849 338 816
  , mX 850 849 848, mA 851 338 816, mA 852 848 849, mO 853 851 852, mX 854 808 817
  , mX 855 854 853, mA 856 808 817, mA 857 853 854, mO 858 856 857, mN 859 858
  , mI 860 254 807 859, mN 861 860, mI 862 253 861 860, mN 863 254, mN 864 255, mA 865 253 863
  , mA 866 865 864, mN 867 757, mI 868 866 867 757, mI 869 255 862 868, mA 870 188 869, mF 871
  , mF 872, mT 873, mF 874, mF 875, mF 876, mF 877, mF 878, mF 879, mX 880 45 871
  , mX 881 880 879, mA 882 45 871, mA 883 879 880, mO 884 882 883, mX 885 46 872, mX 886 885 884
  , mA 887 46 872, mA 888 884 885, mO 889 887 888, mX 890 47 873, mX 891 890 889, mA 892 47 873
  , mA 893 889 890, mO 894 892 893, mX 895 48 874, mX 896 895 894, mA 897 48 874, mA 898 894 895
  , mO 899 897 898, mX 900 49 875, mX 901 900 899, mA 902 49 875, mA 903 899 900, mO 904 902 903
  , mX 905 50 876, mX 906 905 904, mA 907 50 876, mA 908 904 905, mO 909 907 908, mX 910 51 877
  , mX 911 910 909, mA 912 51 877, mA 913 909 910, mO 914 912 913, mX 915 52 878, mX 916 915 914
  , mA 917 52 878, mA 918 914 915, mO 919 917 918, mF 920, mX 921 45 283, mX 922 921 920
  , mA 923 45 283, mA 924 920 921, mO 925 923 924, mX 926 46 284, mX 927 926 925, mA 928 46 284
  , mA 929 925 926, mO 930 928 929, mX 931 47 285, mX 932 931 930, mA 933 47 285, mA 934 930 931
  , mO 935 933 934, mX 936 48 286, mX 937 936 935, mA 938 48 286, mA 939 935 936, mO 940 938 939
  , mX 941 49 287, mX 942 941 940, mA 943 49 287, mA 944 940 941, mO 945 943 944, mX 946 50 288
  , mX 947 946 945, mA 948 50 288, mA 949 945 946, mO 950 948 949, mX 951 51 289, mX 952 951 950
  , mA 953 51 289, mA 954 950 951, mO 955 953 954, mX 956 52 290, mX 957 956 955, mA 958 52 290
  , mA 959 955 956, mO 960 958 959, mF 961, mX 962 332 283, mX 963 962 961, mA 964 332 283
  , mA 965 961 962, mO 966 964 965, mX 967 333 284, mX 968 967 966, mA 969 333 284
  , mA 970 966 967, mO 971 969 970, mX 972 334 285, mX 973 972 971, mA 974 334 285
  , mA 975 971 972, mO 976 974 975, mX 977 335 286, mX 978 977 976, mA 979 335 286
  , mA 980 976 977, mO 981 979 980, mX 982 336 287, mX 983 982 981, mA 984 336 287
  , mA 985 981 982, mO 986 984 985, mX 987 337 288, mX 988 987 986, mA 989 337 288
  , mA 990 986 987, mO 991 989 990, mX 992 338 289, mX 993 992 991, mA 994 338 289
  , mA 995 991 992, mO 996 994 995, mX 997 339 290, mX 998 997 996, mA 999 339 290
  , mA 1000 996 997, mO 1001 999 1000, mF 1002, mI 1003 870 922 881, mI 1004 870 927 886
  , mI 1005 870 932 891, mI 1006 870 937 896, mI 1007 870 942 901, mI 1008 870 947 906
  , mI 1009 870 952 911, mI 1010 870 957 916, mI 1011 220 1002 1003, mI 1012 220 968 1004
  , mI 1013 220 973 1005, mI 1014 220 978 1006, mI 1015 220 983 1007, mI 1016 220 988 1008
  , mI 1017 220 993 1009, mI 1018 220 998 1010, mI 1019 212 922 1011, mI 1020 212 927 1012
  , mI 1021 212 932 1013, mI 1022 212 937 1014, mI 1023 212 942 1015, mI 1024 212 947 1016
  , mI 1025 212 952 1017, mI 1026 212 957 1018, mI 1027 257 881 734, mI 1028 257 886 735
  , mI 1029 257 891 736, mI 1030 257 896 737, mI 1031 257 901 738, mI 1032 257 906 739
  , mI 1033 257 911 740, mI 1034 257 916 741, mI 1035 205 922 1027, mI 1036 205 927 1028
  , mI 1037 205 932 1029, mI 1038 205 937 1030, mI 1039 205 942 1031, mI 1040 205 947 1032
  , mI 1041 205 952 1033, mI 1042 205 957 1034, mI 1043 196 283 1035, mI 1044 196 284 1036
  , mI 1045 196 285 1037, mI 1046 196 286 1038, mI 1047 196 287 1039, mI 1048 196 288 1040
  , mI 1049 196 289 1041, mI 1050 196 290 1042, mN 1051 10, mA 1052 9 1051, mA 1053 264 1052
  , mI 1054 1053 1043 69, mI 1055 1053 1044 70, mI 1056 1053 1045 71, mI 1057 1053 1046 72
  , mI 1058 1053 1047 73, mI 1059 1053 1048 74, mI 1060 1053 1049 75, mI 1061 1053 1050 76
  , mN 1062 9, mA 1063 1062 10, mA 1064 264 1063, mI 1065 1064 1043 61, mI 1066 1064 1044 62
  , mI 1067 1064 1045 63, mI 1068 1064 1046 64, mI 1069 1064 1047 65, mI 1070 1064 1048 66
  , mI 1071 1064 1049 67, mI 1072 1064 1050 68, mA 1073 9 10, mA 1074 264 1073
  , mI 1075 1074 1043 53, mI 1076 1074 1044 54, mI 1077 1074 1045 55, mI 1078 1074 1046 56
  , mI 1079 1074 1047 57, mI 1080 1074 1048 58, mI 1081 1074 1049 59, mI 1082 1074 1050 60
  , mB 85 1019, mB 86 1020, mB 87 1021, mB 88 1022, mB 89 1023, mB 90 1024, mB 91 1025
  , mB 92 1026, mB 93 1075, mB 94 1076, mB 95 1077, mB 96 1078, mB 97 1079, mB 98 1080
  , mB 99 1081, mB 100 1082, mB 101 1065, mB 102 1066, mB 103 1067, mB 104 1068, mB 105 1069
  , mB 106 1070, mB 107 1071, mB 108 1072, mB 109 1054, mB 110 1055, mB 111 1056, mB 112 1057
  , mB 113 1058, mB 114 1059, mB 115 1060, mB 116 1061, mB 117 77, mB 118 78, mB 119 79
  , mB 120 80, mB 121 81, mB 122 82, mB 123 83, mB 124 84, mB 125 264, mB 126 9, mB 127 10
  , mB 128 870, mB 129 45, mB 130 46, mB 131 47, mB 132 48, mB 133 49, mB 134 50, mB 135 51
  , mB 136 52, mB 137 1019, mB 138 1020, mB 139 1021, mB 140 1022, mB 141 1023, mB 142 1024
  , mB 143 1025, mB 144 1026, mB 145 1043, mB 146 1044, mB 147 1045, mB 148 1046, mB 149 1047
  , mB 150 1048, mB 151 1049, mB 152 1050, mB 153 734, mB 154 735, mB 155 736, mB 156 737
  , mB 157 738, mB 158 739, mB 159 740, mB 160 741 ]

/-- Structural standard-cell & `DFF_ARST` `ElabNetlist` (`998` gate drivers, `40` async-reset
flip-flops) for the mini-RV32I core `rv32iMiniCore`. -/
def rv32iMiniCoreElab : ElabNetlist :=
  { numNets := 1083, piIds := (List.range 45).toArray
  , poSigs := ((List.range 36).map fun j => NetSig.net (125 + j)).toArray
  , flops := ((List.range 40).map fun i => {
      instName := "u_st", laneIdx := i, qId := 45 + i, dSig := .net (85 + i)
      enConds := []
      rst := { kind := .async, sig? := some (.net 1), active := true, resetVal := false }
      rootClock := .net 0, clkPol := .posedge
    }).toArray
  , drivers := miniDrvs }


def miniLowT : Aig × Array UInt32 × Array UInt32 :=
  match fastLowerElabToAig rv32iMiniCoreElab with
  | .ok t => t
  | .error _ => ({ A := 0, nodes := #[] }, #[], #[])

def rv32iMiniInTy : QType :=
  .struct "MiniIn"
    [ ("fwdData", .bits 8), ("fwdRd", .bits 2), ("fwdWe", .bool)
    , ("instr", .bits 32), ("rst", .bool), ("clk", .bool) ]

def rv32iMiniStateTy : QType :=
  .struct "MiniState"
    [ ("x0", .bits 8), ("x1", .bits 8), ("x2", .bits 8), ("x3", .bits 8), ("pc", .bits 8) ]

def rv32iMiniOutTy : QType :=
  .struct "MiniOut"
    [ ("aluOut", .bits 8), ("wbData", .bits 8), ("nextPc", .bits 8), ("pc", .bits 8)
    , ("branchTaken", .bool), ("wbRd", .bits 2), ("wbWe", .bool) ]

def pMInData : QPath := .struct "MiniIn" [] "fwdData" .hole
  [("fwdRd", .bits 2), ("fwdWe", .bool), ("instr", .bits 32), ("rst", .bool), ("clk", .bool)]
def pMInRd : QPath := .struct "MiniIn" [("fwdData", .bits 8)] "fwdRd" .hole
  [("fwdWe", .bool), ("instr", .bits 32), ("rst", .bool), ("clk", .bool)]
def pMInWe : QPath := .struct "MiniIn" [("fwdData", .bits 8), ("fwdRd", .bits 2)] "fwdWe"
  .hole [("instr", .bits 32), ("rst", .bool), ("clk", .bool)]
def pMInInstr : QPath := .struct "MiniIn"
  [("fwdData", .bits 8), ("fwdRd", .bits 2), ("fwdWe", .bool)] "instr" .hole
  [("rst", .bool), ("clk", .bool)]
def pMInRst : QPath := .struct "MiniIn"
  [("fwdData", .bits 8), ("fwdRd", .bits 2), ("fwdWe", .bool), ("instr", .bits 32)] "rst" .hole
  [("clk", .bool)]
def pMStX0 : QPath := .struct "MiniState" [] "x0" .hole
  [("x1", .bits 8), ("x2", .bits 8), ("x3", .bits 8), ("pc", .bits 8)]
def pMStX1 : QPath := .struct "MiniState" [("x0", .bits 8)] "x1" .hole
  [("x2", .bits 8), ("x3", .bits 8), ("pc", .bits 8)]
def pMStX2 : QPath := .struct "MiniState" [("x0", .bits 8), ("x1", .bits 8)] "x2" .hole
  [("x3", .bits 8), ("pc", .bits 8)]
def pMStX3 : QPath := .struct "MiniState"
  [("x0", .bits 8), ("x1", .bits 8), ("x2", .bits 8)] "x3" .hole [("pc", .bits 8)]
def pMStPc : QPath := .struct "MiniState"
  [("x0", .bits 8), ("x1", .bits 8), ("x2", .bits 8), ("x3", .bits 8)] "pc" .hole []

def miniAlu8 {var fn} (op : QExpr var fn (.bits 4)) (a b : QExpr var fn (.bits 8)) :
    QEExpr var fn (.bits 8) :=
  let isSub := qEqConst op 0x8#4; let isSll := qEqConst op 0x1#4
  let isSlt := qEqConst op 0x2#4; let isSltu := qEqConst op 0x3#4
  let isXor := qEqConst op 0x4#4; let isSrl := qEqConst op 0x5#4
  let isSra := qEqConst op 0xD#4; let isOr := qEqConst op 0x6#4; let isAnd := qEqConst op 0x7#4
  .letE "addR" (.binop .add a b) fun addR => .letE "subR" (.binop .sub a b) fun subR =>
  .letE "sltR" (.unop (.resize false) (.binop (.compare true .lt) a b)) fun sltR =>
  .letE "sltuR" (.unop (.resize false) (.binop (.compare false .lt) a b)) fun sltuR =>
  .letE "xorR" (.binop .xor a b) fun xorR =>
  .letE "orR" (.binop .or a b) fun orR => .letE "andR" (.binop .and a b) fun andR =>
  .letE "sll0" (sllStageExpr 1 7 (qBit 0 b) a) fun l0 =>
  .letE "sll1" (sllStageExpr 2 6 (qBit 1 b) (.var l0)) fun l1 =>
  .letE "sll2" (sllStageExpr 4 4 (qBit 2 b) (.var l1)) fun l2 =>
  .letE "fill" (qAnd isSra (qBit 7 a)) fun fill =>
  .letE "shr0" (shrStageExpr 1 7 (.var fill) (qBit 0 b) a) fun r0 =>
  .letE "shr1" (shrStageExpr 2 6 (.var fill) (qBit 1 b) (.var r0)) fun r1 =>
  .letE "shr2" (shrStageExpr 4 4 (.var fill) (qBit 2 b) (.var r1)) fun r2 =>
    .ret (.ite isSub (.var subR) (.ite isSll (.var l2) (.ite isSlt (.var sltR)
      (.ite isSltu (.var sltuR) (.ite isXor (.var xorR) (.ite (qOr isSrl isSra) (.var r2)
        (.ite isOr (.var orR) (.ite isAnd (.var andR) (.var addR)))))))))

def miniBranch8 {var fn} (op : QExpr var fn (.bits 3)) (a b : QExpr var fn (.bits 8)) :
    QEExpr var fn .bool :=
  .letE "eqW" (.binop .eqBits a b) fun eqW =>
  .letE "sltW" (.binop (.compare true .lt) a b) fun sltW =>
  .letE "ultW" (.binop (.compare false .lt) a b) fun ultW =>
  .letE "ltRaw" (.ite (qBit 1 op) (.var ultW) (.var sltW)) fun ltRaw =>
  .letE "ltPol" (.ite (qBit 0 op) (qNot (.var ltRaw)) (.var ltRaw)) fun ltPol =>
  .letE "eqPol" (.ite (qEqConst op 1#3) (qNot (.var eqW)) (.var eqW)) fun eqPol =>
    .ret (.ite (qBit 2 op) (.var ltPol) (.var eqPol))

def qReadReg4x8 {var fn} (x1 x2 x3 : var (.bits 8)) (idx : var (.bits 2))
    (fwdValid : QExpr var fn .bool) (fwdRd : QExpr var fn (.bits 2))
    (fwdData : QExpr var fn (.bits 8)) : QExpr var fn (.bits 8) :=
  let raw := .ite (qEqConst (.var idx) 1#2) (.var x1)
    (.ite (qEqConst (.var idx) 2#2) (.var x2) (.var x3))
  .ite (qEqConst (.var idx) 0#2) (.const 0#8)
    (.ite (qAnd fwdValid (.binop .eqBits (.var idx) fwdRd)) fwdData raw)

def miniCoreStep (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair rv32iMiniStateTy rv32iMiniInTy) (.pair rv32iMiniStateTy rv32iMiniOutTy) :=
  .retFn "mini_core_step" "si" fun si =>
    .letE "st" (mqfst (.var si)) fun st => .letE "inp" (mqsnd (.var si)) fun inp =>
    .letE "x0" (.get pMStX0 (.var st) .tt) fun x0 =>
    .letE "x1" (.get pMStX1 (.var st) .tt) fun x1 =>
    .letE "x2" (.get pMStX2 (.var st) .tt) fun x2 =>
    .letE "x3" (.get pMStX3 (.var st) .tt) fun x3 =>
    .letE "pc" (.get pMStPc (.var st) .tt) fun pc =>
    .letE "rst" (.get pMInRst (.var inp) .tt) fun rst =>
    .letE "instr" (.get pMInInstr (.var inp) .tt) fun instr =>
    .letE "fwdWe" (.get pMInWe (.var inp) .tt) fun fwdWe =>
    .letE "fwdRd" (.get pMInRd (.var inp) .tt) fun fwdRd =>
    .letE "fwdData" (.get pMInData (.var inp) .tt) fun fwdData =>
    .letE "opc" (qSlice 0 7 (.var instr)) fun opc =>
    .letE "rd" (qSlice 7 2 (.var instr)) fun rd =>
    .letE "f3" (qSlice 12 3 (.var instr)) fun f3 =>
    .letE "rs1" (qSlice 15 2 (.var instr)) fun rs1 =>
    .letE "rs2" (qSlice 20 2 (.var instr)) fun rs2 =>
    .letE "f7b5" (qBit 30 (.var instr)) fun f7b5 =>
    .letE "isOp" (qEqConst (.var opc) opcOp) fun isOp =>
    .letE "isOpImm" (qEqConst (.var opc) opcOpImm) fun isOpImm =>
    .letE "isBr" (qEqConst (.var opc) opcBranch) fun isBr =>
    .letE "isLui" (qEqConst (.var opc) opcLui) fun isLui =>
    .letE "isAuipc" (qEqConst (.var opc) opcAuipc) fun isAuipc =>
    .letE "isJal" (qEqConst (.var opc) opcJal) fun isJal =>
    .letE "isJalr" (qEqConst (.var opc) opcJalr) fun isJalr =>
    let isOpOrImm := qOr (.var isOp) (.var isOpImm)
    let useAlt := qAnd (qOr (qAnd (.var isOp) (qEqConst (.var f3) 0#3))
      (qAnd isOpOrImm (qEqConst (.var f3) 5#3))) (.var f7b5)
    .letE "aluOp" (.ite isOpOrImm (qCat useAlt (.var f3)) (.const 0#4)) fun aluOp =>
    .letE "brOp" (.ite (.var isBr) (.var f3) (.const 0#3)) fun brOp =>
    .letE "regWeRaw" (qAnd (qOr isOpOrImm (qOr (.var isLui)
      (qOr (.var isAuipc) (qOr (.var isJal) (.var isJalr)))))
      (qNot (qEqConst (.var rd) 0#2))) fun regWe =>
    let immI8 := qSlice 20 8 (.var instr)
    let immB8 := qCat (qCat (qSlice 25 3 (.var instr)) (qSlice 8 4 (.var instr))) (.const 0#1)
    let immJ8 := qCat (qSlice 21 7 (.var instr)) (.const 0#1)
    .letE "imm" (.ite (qOr (.var isLui) (.var isAuipc)) (.const 0#8)
      (.ite (.var isJal) immJ8 (.ite (.var isBr) immB8 immI8))) fun imm =>
    .letE "fwdValid" (qAnd (.var fwdWe) (qNot (qEqConst (.var fwdRd) 0#2))) fun fwdValid =>
    .letE "rv1" (qReadReg4x8 x1 x2 x3 rs1 (.var fwdValid) (.var fwdRd) (.var fwdData)) fun rv1 =>
    .letE "rv2" (qReadReg4x8 x1 x2 x3 rs2 (.var fwdValid) (.var fwdRd) (.var fwdData)) fun rv2 =>
    .letE "opB" (.ite (.var isOpImm) (.var imm) (.var rv2)) fun opB =>
    .bind "aluOut" (miniAlu8 (.var aluOp) (.var rv1) (.var opB)) fun aluOut =>
    .bind "brCond" (miniBranch8 (.var brOp) (.var rv1) (.var rv2)) fun brCond =>
    .letE "brTaken" (qAnd (.var isBr) (.var brCond)) fun brTaken =>
    .letE "pc4" (.binop .add (.var pc) (.const 4#8)) fun pc4 =>
    .letE "pcImm" (.binop .add (.var pc) (.var imm)) fun pcImm =>
    .letE "jalrTgt" (.binop .and (.binop .add (.var rv1) (.var imm)) (.const 0xFE#8)) fun jalrTgt =>
    .letE "nextPc" (.ite (.var isJal) (.var pcImm)
      (.ite (.var isJalr) (.var jalrTgt)
        (.ite (.var brTaken) (.var pcImm) (.var pc4)))) fun nextPc =>
    .letE "wbData" (.ite (.var isLui) (.var imm) (.ite (.var isAuipc) (.var pcImm)
      (.ite (qOr (.var isJal) (.var isJalr)) (.var pc4) (.var aluOut)))) fun wbData =>
    .letE "nx0" (.ite (.var rst) (.const 0#8) (.var x0)) fun nx0 =>
    .letE "nx1" (.ite (.var rst) (.const 0#8)
      (.ite (qAnd (.var regWe) (qEqConst (.var rd) 1#2)) (.var wbData) (.var x1))) fun nx1 =>
    .letE "nx2" (.ite (.var rst) (.const 0#8)
      (.ite (qAnd (.var regWe) (qEqConst (.var rd) 2#2)) (.var wbData) (.var x2))) fun nx2 =>
    .letE "nx3" (.ite (.var rst) (.const 0#8)
      (.ite (qAnd (.var regWe) (qEqConst (.var rd) 3#2)) (.var wbData) (.var x3))) fun nx3 =>
    .letE "npc" (.ite (.var rst) (.const 0#8) (.var nextPc)) fun npc =>
    qBindSetField "MiniState" [] "x0"
      [("x1", .bits 8), ("x2", .bits 8), ("x3", .bits 8), ("pc", .bits 8)]
      (.const rv32iMiniStateTy.default) (.var nx0) fun s1 =>
    qBindSetField "MiniState" [("x0", .bits 8)] "x1"
      [("x2", .bits 8), ("x3", .bits 8), ("pc", .bits 8)] (.var s1) (.var nx1) fun s2 =>
    qBindSetField "MiniState" [("x0", .bits 8), ("x1", .bits 8)] "x2"
      [("x3", .bits 8), ("pc", .bits 8)] (.var s2) (.var nx2) fun s3 =>
    qBindSetField "MiniState" [("x0", .bits 8), ("x1", .bits 8), ("x2", .bits 8)] "x3"
      [("pc", .bits 8)] (.var s3) (.var nx3) fun s4 =>
    qBindSetField "MiniState" [("x0", .bits 8), ("x1", .bits 8), ("x2", .bits 8), ("x3", .bits 8)]
      "pc" [] (.var s4) (.var npc) fun s5 =>
    qBindSetField "MiniOut" [] "aluOut"
      [("wbData", .bits 8), ("nextPc", .bits 8), ("pc", .bits 8), ("branchTaken", .bool),
       ("wbRd", .bits 2), ("wbWe", .bool)] (.const rv32iMiniOutTy.default) (.var aluOut) fun o1 =>
    qBindSetField "MiniOut" [("aluOut", .bits 8)] "wbData"
      [("nextPc", .bits 8), ("pc", .bits 8), ("branchTaken", .bool), ("wbRd", .bits 2),
       ("wbWe", .bool)] (.var o1) (.var wbData) fun o2 =>
    qBindSetField "MiniOut" [("aluOut", .bits 8), ("wbData", .bits 8)] "nextPc"
      [("pc", .bits 8), ("branchTaken", .bool), ("wbRd", .bits 2), ("wbWe", .bool)]
      (.var o2) (.var nextPc) fun o3 =>
    qBindSetField "MiniOut" [("aluOut", .bits 8), ("wbData", .bits 8), ("nextPc", .bits 8)] "pc"
      [("branchTaken", .bool), ("wbRd", .bits 2), ("wbWe", .bool)] (.var o3) (.var pc) fun o4 =>
    qBindSetField "MiniOut"
      [("aluOut", .bits 8), ("wbData", .bits 8), ("nextPc", .bits 8), ("pc", .bits 8)]
      "branchTaken" [("wbRd", .bits 2), ("wbWe", .bool)] (.var o4) (.var brTaken) fun o5 =>
    qBindSetField "MiniOut" [("aluOut", .bits 8), ("wbData", .bits 8), ("nextPc", .bits 8),
      ("pc", .bits 8), ("branchTaken", .bool)] "wbRd" [("wbWe", .bool)] (.var o5) (.var rd)
      fun o6 =>
    qBindSetField "MiniOut" [("aluOut", .bits 8), ("wbData", .bits 8), ("nextPc", .bits 8),
      ("pc", .bits 8), ("branchTaken", .bool), ("wbRd", .bits 2)] "wbWe" [] (.var o6) (.var regWe)
      fun o7 =>
    .ret (.binop .mkPair (.var s5) (.var o7))

def miniBadX0 (var : QType → Type) (fn : QType → QType → Type) :
    QFns var fn (.pair rv32iMiniStateTy rv32iMiniInTy) .bool :=
  .retFn "mini_bad_x0" "si" fun si =>
    .letE "st" (mqfst (.var si)) fun st => .letE "x0" (.get pMStX0 (.var st) .tt) fun x0 =>
    .ret (qNot (qEqConst (.var x0) 0#8))

def miniReset : QResetTree rv32iMiniStateTy :=
  .struct "MiniState"
    (.cons (.det (t := .bits 8) 0#8) (.cons (.det (t := .bits 8) 0#8)
      (.cons (.det (t := .bits 8) 0#8) (.cons (.det (t := .bits 8) 0#8)
        (.cons (.det (t := .bits 8) 0#8) .nil)))))

/-- Sequential Quartz mini-RV32I core (`QSeqModule`, full 32-bit RV32I decoding, 4 registers
with `x0 == 0` invariant, forwarding bypass, ALU/branch/LUI/AUIPC/JAL/JALR execution). -/
def rv32iMiniCore : QSeqModule rv32iMiniInTy rv32iMiniStateTy rv32iMiniOutTy where
  name := "Rv32iMiniCore"
  initState := miniReset
  step := miniCoreStep
  bads := [miniBadX0]

def rv32iMiniInv : IndInv where
  prop := 0
  clauses := (List.range 8).map fun j => [UInt32.ofNat (2 * (32 + j) + 1)]

def rv32iMiniQp : QSecPartition rv32iMiniInTy rv32iMiniStateTy rv32iMiniOutTy :=
  { pubPI := fun i => !(i.val ≥ 37), obsPO := fun j => j.val < 3, pubReg := fun k => 32 ≤ k.val }

end

public section

private def gRangeGo (cur : Nat) : Nat → List Nat
  | 0 => [] | k + 1 => cur :: gRangeGo (cur + 1) k
private def z (n : Nat) : List Nat := List.replicate n 0
private def r (lo hi : Nat) : List Nat := if lo ≤ hi then gRangeGo lo (hi - lo + 1) else []
private def fsS (c : Nat) (hs : List Nat) : FraigStep := .strash c hs
private def fsE (t ref : Nat) (cs : List Nat) : FraigStep := .equivSat t (UInt32.ofNat ref) cs
private def fsO (cs : List Nat) : FraigStep := .outputSat cs


private def forceNat {β : Type} (n : Nat) (k : Nat → β) : β :=
  match Nat.add n 0 with
  | 0 => k 0
  | Nat.succ m => k (Nat.succ m)

private theorem forceNat_eq {β : Type} (n : Nat) (k : Nat → β) : forceNat n k = k n := by
  unfold forceNat
  split <;> rename_i h
  · have : n = 0 := by omega
    subst this; rfl
  · rename_i m
    have : n = Nat.succ m := by omega
    rw [← this]

private def fastShiftGates (a0 n0 : Nat) : List (UInt32 × UInt32) → List (UInt32 × UInt32)
  | [] => []
  | (g1, g2) :: gs => (shiftLit a0 n0 g1, shiftLit a0 n0 g2) :: fastShiftGates a0 n0 gs

private theorem fastShiftGates_eq (a0 n0 : Nat) (gs : List (UInt32 × UInt32)) :
    fastShiftGates a0 n0 gs =
      gs.map fun gate => (shiftLit a0 n0 gate.1, shiftLit a0 n0 gate.2) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => cases g; simp only [fastShiftGates, List.map_cons, ih]

private def fastCheckOutsBound (lim : Nat) : List UInt32 → Bool
  | [] => true
  | l :: ls => decide ((l >>> 1).toNat < lim) && fastCheckOutsBound lim ls

private theorem fastCheckOutsBound_eq (lim : Nat) (os : List UInt32) :
    fastCheckOutsBound lim os = os.all (fun l => decide ((l >>> 1).toNat < lim)) := by
  induction os with
  | nil => rfl
  | cons l ls ih => simp only [fastCheckOutsBound, List.all_cons, ih]

private def fastCheckMergePairWf (g0 : Aig) (outs0 : List UInt32)
    (g1 : Aig) (outs1 : List UInt32) : Bool :=
  forceNat g0.A fun a0 =>
  forceNat g1.A fun a1 =>
  let l0 := g0.nodes.toList
  let l1 := g1.nodes.toList
  forceNat l0.length fun n0 =>
  forceNat l1.length fun n1 =>
  forceNat outs0.length fun lo0 =>
  forceNat outs1.length fun lo1 =>
    checkAigWfList a0 0 l0 && checkAigWfList a1 0 l1 &&
    (a0 == a1) &&
    decide (a0 + 1 + n0 + n1 < cecMaxNodes) &&
    decide (1 ≤ lo0) && decide (lo0 ≤ cecMaxOut) &&
    (lo0 == lo1) &&
    fastCheckOutsBound (a0 + 1 + n0) outs0 &&
    fastCheckOutsBound (a1 + 1 + n1) outs1

private theorem fastCheckMergePairWf_eq (g0 : Aig) (o0 : List UInt32)
    (g1 : Aig) (o1 : List UInt32) :
    fastCheckMergePairWf g0 o0 g1 o1 = checkMergePairWf g0 o0 g1 o1 := by
  unfold fastCheckMergePairWf
  rw [forceNat_eq, forceNat_eq]
  dsimp only
  rw [forceNat_eq, forceNat_eq, forceNat_eq, forceNat_eq]
  simp only [fastCheckOutsBound_eq, checkMergePairWf, checkAigWf, Array.size]

private def fastMergeMiter (g0 : Aig) (outs0 : List UInt32)
    (g1 : Aig) (outs1 : List UInt32) : CecProb :=
  forceNat g0.A fun a0 =>
  let l0 := g0.nodes.toList
  let l1 := g1.nodes.toList
  forceNat l0.length fun n0 =>
    { orig := { A := a0, nodes := ⟨l0 ++ fastShiftGates a0 n0 l1⟩ }
    , outs := outs0.zip (outs1.map (shiftLit a0 n0)) }

private theorem fastMergeMiter_eq {a0 : Aig} {o0 : List UInt32} {a1 : Aig} {o1 : List UInt32}
    {lim : Nat} {steps : List FraigStep}
    (h : verifyCecFraig lim (fastMergeMiter a0 o0 a1 o1) steps = true) :
    verifyCecFraig lim (mergeMiterProb a0 o0 a1 o1) steps = true := by
  have heq : fastMergeMiter a0 o0 a1 o1 = mergeMiterProb a0 o0 a1 o1 := by
    rw [← fastMergeMiterProb_eq]
    unfold fastMergeMiter
    rw [forceNat_eq]
    dsimp only
    rw [forceNat_eq, fastShiftGates_eq]
    rfl
  rwa [← heq]

private def runSeqCec (optGold : Option AigerSeq)
    (resLow : Except String (Aig × Array UInt32 × Array UInt32))
    (poSz flSz lim : Nat) (steps : List FraigStep) : Bool :=
  match optGold, resLow with
  | some gold, .ok (aig, nx, outs) =>
    let o0 := gold.outs.toList ++ gold.latchNext.toList
    let o1 := outs.toList ++ nx.toList
    ((outs.size == poSz) && (nx.size == flSz)) &&
    fastCheckMergePairWf gold.toAig o0 aig o1 &&
    verifyCecFraig lim (fastMergeMiter gold.toAig o0 aig o1) steps
  | _, _ => false

private def runIndInvCec {In State Out : QType}
    (m : QSeqModule In State Out) (inv : IndInv)
    (lim : Nat) (steps : List FraigStep) : Bool :=
  match fastCompileQSeqToAig19 m with
  | none => false
  | some g19 =>
    checkIndInvWf g19.base.L inv &&
    match indInvProb g19 inv with
    | none => false
    | some p => verifyCecFraig lim p steps

theorem rv32iMiniCore_wf : rv32iMiniCore.Wf := by quartz_wf

private def miniCecSteps : List FraigStep := [
  fsS 105 (
    z 6 ++ [86,87,88,89] ++ z 2 ++ [86,87,88] ++ z 3 ++ [86] ++ z 5 ++ [86,97,98,99] ++ z 2
    ++ [86,97] ++ z 4 ++ [86,97,98] ++ z 7 ++ [111] ++ z 12 ++ [111] ++ z 45)
  , fsE 190 298 ([106,107] ++ r 147 149 ++ r 169 171), fsS 3 (z 3)
  , fsE 193 304 ([106,107] ++ r 150 152 ++ r 172 174), fsS 3 (z 3)
  , fsE 196 310 ([106,107] ++ r 153 155 ++ r 175 177),
  fsS 286 (
    z 219 ++ [394] ++ z 6 ++ [397,400] ++ z 7 ++ [404,407] ++ z 7 ++ [411,414] ++ z 7
    ++ [418,421] ++ z 7 ++ [425,428] ++ z 7 ++ [432,435] ++ z 7 ++ [439,442] ++ z 4)
  , fsE 482 793 (r 394 396 ++ r 446 448), fsS 2 [446,0], fsE 484 894 (r 394 396 ++ [446,447,449])
  , fsS 3 (z 3), fsE 487 799 (r 397 399 ++ r 450 452), fsS 9 (z 3 ++ [450,453] ++ z 4)
  , fsE 496 813 (r 404 406 ++ r 457 459), fsS 9 (z 3 ++ [457,460] ++ z 4)
  , fsE 505 827 (r 411 413 ++ r 464 466), fsS 9 (z 3 ++ [464,467] ++ z 4)
  , fsE 514 841 (r 418 420 ++ r 471 473), fsS 9 (z 3 ++ [471,474] ++ z 4)
  , fsE 523 855 (r 425 427 ++ r 478 480), fsS 9 (z 3 ++ [478,481] ++ z 4)
  , fsE 532 869 (r 432 434 ++ r 485 487), fsS 9 (z 3 ++ [485,488] ++ z 4)
  , fsE 541 883 (r 439 441 ++ r 492 494), fsS 9 (z 3 ++ [492,495,0,446,447,0])
  , fsE 550 793 (r 394 396 ++ [446,447,499]), fsS 2 [446,0]
  , fsE 552 894 (r 394 396 ++ [446,447,500]), fsS 3 [450,451,0]
  , fsE 555 799 (r 397 399 ++ [450,451,501]), fsS 9 [453,454,455,450,453,456,457,458,0]
  , fsE 564 813 (r 404 406 ++ [457,458,502]), fsS 9 [460,461,462,457,460,463,464,465,0]
  , fsE 573 827 (r 411 413 ++ [464,465,503]), fsS 9 [467,468,469,464,467,470,471,472,0]
  , fsE 582 841 (r 418 420 ++ [471,472,504]), fsS 9 [474,475,476,471,474,477,478,479,0]
  , fsE 591 855 (r 425 427 ++ [478,479,505]), fsS 9 [481,482,483,478,481,484,485,486,0]
  , fsE 600 869 (r 432 434 ++ [485,486,506]), fsS 9 [488,489,490,485,488,491,493,492,0]
  , fsE 609 883 (r 439 441 ++ [492,493,507]), fsS 9 [495,496,497,493,495,0,446,447,0]
  , fsE 618 793 (r 394 396 ++ [446,447,509]), fsS 2 [446,0]
  , fsE 620 894 (r 394 396 ++ [446,447,510]), fsS 3 [450,451,0]
  , fsE 623 799 (r 397 399 ++ [450,451,511]), fsS 9 [453,454,455,450,453,456,457,458,0]
  , fsE 632 813 (r 404 406 ++ [457,458,512]), fsS 9 [460,461,462,457,460,463,464,465,0]
  , fsE 641 827 (r 411 413 ++ [464,465,513]), fsS 9 [467,468,469,464,467,470,471,472,0]
  , fsE 650 841 (r 418 420 ++ [471,472,514]), fsS 9 [474,475,476,471,474,477,478,479,0]
  , fsE 659 855 (r 425 427 ++ [478,479,515]), fsS 9 [481,482,483,478,481,484,485,486,0]
  , fsE 668 869 (r 432 434 ++ [485,486,516]), fsS 9 [488,489,490,485,488,491,492,493,0]
  , fsE 677 883 (r 439 441 ++ [492,493,517]),
  fsS 106 (
    [495,496,497,492,495,498,394,395,396,397,398,399]
    ++ [404,405,406,411,412,413,418,419,420,425,426,427]
    ++ [432,433,434,439,440,441,395,398,405,412,419,426]
    ++ [433,440,394,397,404,411,418,425,432,439,446,394] ++ z 58)
  , fsE 783 234 (r 115 117 ++ r 120 122 ++ [574,575]),
  fsS 91 (
    z 2 ++ [520,446,0,523,518,0,526,521,0,529,524,0] ++ [532,527,0,535,530] ++ z 2 ++ [533]
    ++ z 2 ++ [536] ++ z 22 ++ [606] ++ z 17 ++ [623] ++ z 2 ++ [623] ++ z 2 ++ [623] ++ z 5
    ++ [574] ++ z 8 ++ [632] ++ z 2 ++ [574,0])
  , fsE 874 234 (r 115 117 ++ r 120 122 ++ [574,645]), fsS 3 [0,574,0]
  , fsE 877 234 (r 115 117 ++ r 120 122 ++ [574,647]), fsS 2 [576,0]
  , fsE 879 235 [117,119,123,576,646,648], fsS 204 ([637] ++ z 2 ++ [640] ++ z 200)
  , fsE 1083 1639 (r 817 819 ++ r 848 850), fsS 2 [848,0]
  , fsE 1085 1698 (r 817 819 ++ [848,849,851]), fsS 3 (z 3)
  , fsE 1088 1645 (r 820 822 ++ r 852 854), fsS 9 (z 3 ++ [852,855] ++ z 4)
  , fsE 1097 1653 (r 824 826 ++ r 859 861), fsS 9 (z 3 ++ [859,862] ++ z 4)
  , fsE 1106 1661 (r 828 830 ++ r 866 868), fsS 9 (z 3 ++ [866,869] ++ z 4)
  , fsE 1115 1669 (r 832 834 ++ r 873 875), fsS 9 (z 3 ++ [873,876] ++ z 4)
  , fsE 1124 1677 (r 836 838 ++ r 880 882), fsS 9 (z 3 ++ [880,883] ++ z 4)
  , fsE 1133 1685 (r 840 842 ++ r 887 889), fsS 9 (z 3 ++ [887,890] ++ z 4)
  , fsE 1142 1693 (r 844 846 ++ r 894 896), fsS 9 (z 3 ++ [894,897,0,848,849,0])
  , fsE 1151 1639 (r 817 819 ++ [848,849,901]), fsS 2 [848,0]
  , fsE 1153 1698 (r 817 819 ++ [848,849,902]), fsS 3 [852,853,0]
  , fsE 1156 1645 (r 820 822 ++ [852,853,903]), fsS 9 [855,856,857,852,855,858,859,860,0]
  , fsE 1165 1653 (r 824 826 ++ [859,860,904]), fsS 9 [862,863,864,859,862,865,866,867,0]
  , fsE 1174 1661 (r 828 830 ++ [866,867,905]), fsS 9 [869,870,871,866,869,872,873,874,0]
  , fsE 1183 1669 (r 832 834 ++ [873,874,906]), fsS 9 [876,877,878,873,876,879,880,881,0]
  , fsE 1192 1677 (r 836 838 ++ [880,881,907]), fsS 9 [883,884,885,880,883,886,887,888,0]
  , fsE 1201 1685 (r 840 842 ++ [887,888,908]), fsS 9 [890,891,892,887,890,893,895,894,0]
  , fsE 1210 1693 (r 844 846 ++ [894,895,909]),
  fsS 295 (
    [897,898,899,895,897] ++ z 19 ++ [926] ++ z 3 ++ [929] ++ z 3 ++ [932] ++ z 3 ++ [935]
    ++ z 3 ++ [938] ++ z 3 ++ [941] ++ z 6 ++ [944,947] ++ z 7 ++ [951,954] ++ z 7 ++ [958,961]
    ++ z 7 ++ [965,968] ++ z 7 ++ [972,975] ++ z 7 ++ [979,982] ++ z 7 ++ [986,989] ++ z 4
    ++ [993] ++ z 6 ++ [996,999] ++ z 7 ++ [1003,1006] ++ z 7 ++ [1010,1013] ++ z 7
    ++ [1017,1020] ++ z 7 ++ [1024,1027] ++ z 7 ++ [1031,1034] ++ z 7 ++ [1038,1041] ++ z 71
    ++ [127] ++ z 49)
  , fsE 1505 0 (r 99 101 ++ [103,107,133,134,156,178,1163]), fsS 3 (z 3)
  , fsE 1508 0 (r 99 101 ++ [103,133] ++ r 157 159 ++ [179,1165]), fsS 3 (z 3)
  , fsE 1511 0 (r 99 101 ++ [103,133] ++ r 160 162 ++ [180,1167]), fsS 3 (z 3)
  , fsE 1514 0 (r 99 101 ++ [103,133] ++ r 163 165 ++ [181,1169]), fsS 3 (z 3)
  , fsE 1517 0 (r 99 101 ++ [103,133] ++ r 166 168 ++ [182,1171]), fsS 3 (z 3)
  , fsE 1520 0 (r 99 101 ++ [103,133] ++ r 147 149 ++ [183,1173]), fsS 3 (z 3)
  , fsE 1523 0 (r 99 101 ++ [103,133] ++ r 150 152 ++ [184,1175]), fsS 3 (z 3)
  , fsE 1526 0 (r 99 101 ++ [103,133] ++ r 153 155 ++ [185,1177]),
  fsS 189 (
    z 127 ++ [86,87,88,89,90,91,86,87,88,89,92,93] ++ [86,87,88,94,95,96,86,97,98,99,100,101]
    ++ [86,97,98,99,102,103,86,97,104,105,106,107]
    ++ [86,97,98,108,109,110,111,112,113,115,116,114]
    ++ [117,118,119,120,121,122,123,124,125,126,133,127] ++ z 2)
  , fsE 1715 260 (r 128 130 ++ [133,1304,1305]),
  fsS 40 (
    [131,132,134,135,136,137,138,139,140,141,142,143]
    ++ [144,145,146,147,148,149,150,151,152,153,154,155]
    ++ [156,157,158,159,160,161,162,163,164,165,166,167] ++ [168,169,170,0])
  , fsE 1755 298 ([106,107] ++ r 147 149 ++ [169,170,1306]), fsS 3 [172,173,0]
  , fsE 1758 304 ([106,107] ++ r 150 152 ++ [172,173,1307]), fsS 3 [175,176,0]
  , fsE 1761 310 ([106,107] ++ r 153 155 ++ [175,176,1308]),
  fsS 286 (
    [178,179,180,181,182,183,184,185,186,187,197,198]
    ++ [199,200,201,202,203,204,205,206,207,208,209,210]
    ++ [211,212,213,214,215,216,217,218,219,220,221,222]
    ++ [223,224,225,226,227,228,229,230,231,232,233,234]
    ++ [235,236,237,238,239,240,241,242,243,244,245,246]
    ++ [189,190,191,192,193,194,195,196,247,248,249,250]
    ++ [251,252,253,254,255,256,257,258,259,260,261,262]
    ++ [263,264,265,266,267,268,269,270,188,271,272,273]
    ++ [274,275,276,277,278,288,289,290,291,292,293,294]
    ++ [295,296,297,298,299,300,301,302,303,304,305,306]
    ++ [307,308,309,310,311,312,313,314,315,316,317,318]
    ++ [319,320,321,322,323,324,325,326,327,328,329,330]
    ++ [331,332,333,334,335,336,337,280,281,282,283,284]
    ++ [285,286,287,338,339,340,341,342,343,344,345,346]
    ++ [347,348,349,350,351,352,353,354,355,356,357,358]
    ++ [359,360,361,279,362,363,364,365,366,367,368,369]
    ++ [370,371,372,373,374,375,376,377,378,379,380,381]
    ++ [382,383,384,385,386,387,388,389,390,391,392,393]
    ++ [394,395,396,394,397,398,399,400,401,402,397,400]
    ++ [403,404,405,406,407,408,409,404,407,410,411,412]
    ++ [413,414,415,416,411,414,417,418,419,420,421,422]
    ++ [423,418,421,424,425,426,427,428,429,430,425,428]
    ++ [431,432,433,434,435,436,437,432,435,438,439,440]
    ++ [441,442,443,444,439,442,445,446,447,0])
  , fsE 2047 793 (r 394 396 ++ [446,447,1309]), fsS 2 [446,0]
  , fsE 2049 894 (r 394 396 ++ [446,447,1310]), fsS 3 [450,451,0]
  , fsE 2052 799 (r 397 399 ++ [450,451,1311]), fsS 9 [453,454,455,450,453,456,457,458,0]
  , fsE 2061 813 (r 404 406 ++ [457,458,1312]), fsS 9 [460,461,462,457,460,463,464,465,0]
  , fsE 2070 827 (r 411 413 ++ [464,465,1313]), fsS 9 [467,468,469,464,467,470,471,472,0]
  , fsE 2079 841 (r 418 420 ++ [471,472,1314]), fsS 9 [474,475,476,471,474,477,478,479,0]
  , fsE 2088 855 (r 425 427 ++ [478,479,1315]), fsS 9 [481,482,483,478,481,484,485,486,0]
  , fsE 2097 869 (r 432 434 ++ [485,486,1316]), fsS 9 [488,489,490,485,488,491,492,493,0]
  , fsE 2106 883 (r 439 441 ++ [492,493,1317]), fsS 9 [495,496,497,492,495,498,446,447,0]
  , fsE 2115 793 (r 394 396 ++ [446,447,1318]), fsS 2 [446,0]
  , fsE 2117 894 (r 394 396 ++ [446,447,1319]), fsS 3 [450,451,0]
  , fsE 2120 799 (r 397 399 ++ [450,451,1320]), fsS 9 [453,454,455,450,453,456,457,458,0]
  , fsE 2129 813 (r 404 406 ++ [457,458,1321]), fsS 9 [460,461,462,457,460,463,464,465,0]
  , fsE 2138 827 (r 411 413 ++ [464,465,1322]), fsS 9 [467,468,469,464,467,470,471,472,0]
  , fsE 2147 841 (r 418 420 ++ [471,472,1323]), fsS 9 [474,475,476,471,474,477,478,479,0]
  , fsE 2156 855 (r 425 427 ++ [478,479,1324]), fsS 9 [481,482,483,478,481,484,485,486,0]
  , fsE 2165 869 (r 432 434 ++ [485,486,1325]), fsS 9 [488,489,490,485,488,491,493,492,0]
  , fsE 2174 883 (r 439 441 ++ [492,493,1326]),
  fsS 121 (
    [495,496,497,493,495,508,394,395,396,397,398,399]
    ++ [404,405,406,411,412,413,418,419,420,425,426,427]
    ++ [432,433,434,439,440,441,395,398,405,412,419,426]
    ++ [433,440,394,397,404,411,418,425,432,439,446,394]
    ++ [518,519,520,521,522,523,524,525,526,527,528,529]
    ++ [530,531,532,533,534,535,536,537,538,539,540,541]
    ++ [542,543,544,545,546,547,548,549,550,551,552,553]
    ++ [554,555,556,557,558,559,560,561,562,563,564,565]
    ++ [566,567,568,569,570,571,572,573,632,633,634,574]
    ++ [635,636,637,638,639,640,641,642,632,643,644,574] ++ [0])
  , fsE 2295 234 (r 115 117 ++ r 120 122 ++ [574,1327]), fsS 3 [646,574,0]
  , fsE 2298 234 (r 115 117 ++ r 120 122 ++ [574,1328]),
  fsS 129 (
    [576,637,649,650,640,651,652,577,520,446,578,523]
    ++ [518,579,526,521,580,529,524,581,532,527,582,535]
    ++ [530,583,584,533,585,586,536,587,588,589,590,591]
    ++ [592,593,594,595,596,597,598,599,600,601,602,603]
    ++ [604,605,606,607,608,606,609,610,611,612,613,614]
    ++ [615,616,617,618,619,620,621,622,623,624,625,623]
    ++ [626,627,623,628,629,623,630,631,653,654,655,656]
    ++ [657,658,659,660,661,662,663,664,665,666,667,668]
    ++ [669,670,671,672,673,674,675,676,677,678,679,680]
    ++ [681,682,683,684,685,686,687,688,689,690,691,692] ++ [693,694,695,696,697,698,699,700,0])
  , fsE 2427 235 [117,119,123,576,646,1329],
  fsS 150 (
    [701,702,703,704,705,706,707,708,709,710,711,712]
    ++ [713,714,715,716,717,718,719,720,721,722,723,724]
    ++ [725,726,727,728,729,730,731,732,733,734,735,736]
    ++ [737,738,739,740,741,742,743,744,745,746,747,748]
    ++ [749,750,751,752,753,754,755,756,757,758,759,760]
    ++ [761,762,763,764,765,766,767,768,769,770,771,772]
    ++ [773,774,775,776,777,778,779,780,781,782,783,784]
    ++ [785,786,787,788,789,790,791,792,793,794,795,796]
    ++ [797,798,799,800,801,802,803,804,805,806,807,808]
    ++ [809,810,811,812,813,814,815,816,817,818,819,820]
    ++ [821,822,824,825,826,828,829,830,832,833,834,836]
    ++ [837,838,840,841,842,844,845,846,823,827,831,835] ++ [839,843,847,848,849,0])
  , fsE 2577 1639 (r 817 819 ++ [848,849,1330]), fsS 2 [848,0]
  , fsE 2579 1698 (r 817 819 ++ [848,849,1331]), fsS 3 [852,853,0]
  , fsE 2582 1645 (r 820 822 ++ [852,853,1332]), fsS 9 [855,856,857,852,855,858,859,860,0]
  , fsE 2591 1653 (r 824 826 ++ [859,860,1333]), fsS 9 [862,863,864,859,862,865,866,867,0]
  , fsE 2600 1661 (r 828 830 ++ [866,867,1334]), fsS 9 [869,870,871,866,869,872,873,874,0]
  , fsE 2609 1669 (r 832 834 ++ [873,874,1335]), fsS 9 [876,877,878,873,876,879,880,881,0]
  , fsE 2618 1677 (r 836 838 ++ [880,881,1336]), fsS 9 [883,884,885,880,883,886,887,888,0]
  , fsE 2627 1685 (r 840 842 ++ [887,888,1337]), fsS 9 [890,891,892,887,890,893,895,894,0]
  , fsE 2636 1693 (r 844 846 ++ [894,895,1338]), fsS 9 [897,898,899,895,897,910,848,849,0]
  , fsE 2645 1639 (r 817 819 ++ [848,849,1339]), fsS 2 [848,0]
  , fsE 2647 1698 (r 817 819 ++ [848,849,1340]), fsS 3 [852,853,0]
  , fsE 2650 1645 (r 820 822 ++ [852,853,1341]), fsS 9 [855,856,857,852,855,858,859,860,0]
  , fsE 2659 1653 (r 824 826 ++ [859,860,1342]), fsS 9 [862,863,864,859,862,865,866,867,0]
  , fsE 2668 1661 (r 828 830 ++ [866,867,1343]), fsS 9 [869,870,871,866,869,872,873,874,0]
  , fsE 2677 1669 (r 832 834 ++ [873,874,1344]), fsS 9 [876,877,878,873,876,879,880,881,0]
  , fsE 2686 1677 (r 836 838 ++ [880,881,1345]), fsS 9 [883,884,885,880,883,886,887,888,0]
  , fsE 2695 1685 (r 840 842 ++ [887,888,1346]), fsS 9 [890,891,892,887,890,893,894,895,0]
  , fsE 2704 1693 (r 844 846 ++ [894,895,1347]),
  fsS 294 (
    [897,898,899,894,897,900,911,912,913,914,915,916]
    ++ [917,918,919,920,921,922,923,924,925,926,927,928]
    ++ [926,929,930,931,929,932,933,934,932,935,936,937]
    ++ [935,938,939,940,938,941,942,943,941,944,945,946]
    ++ [947,948,949,944,947,950,951,952,953,954,955,956]
    ++ [951,954,957,958,959,960,961,962,963,958,961,964]
    ++ [965,966,967,968,969,970,965,968,971,972,973,974]
    ++ [975,976,977,972,975,978,979,980,981,982,983,984]
    ++ [979,982,985,986,987,988,989,990,991,986,989,992]
    ++ [993,994,995,993,996,997,998,999,1000,1001,996,999]
    ++ [1002,1003,1004,1005,1006,1007,1008,1003,1006,1009,1010,1011]
    ++ [1012,1013,1014,1015,1010,1013,1016,1017,1018,1019,1020,1021]
    ++ [1022,1017,1020,1023,1024,1025,1026,1027,1028,1029,1024,1027]
    ++ [1030,1031,1032,1033,1034,1035,1036,1031,1034,1037,1038,1039]
    ++ [1040,1041,1042,1043,1038,1041,1044,1045,1046,1047,1048,1049]
    ++ [1050,1051,1052,1053,1054,1055,1056,1057,1058,1059,1060,1061]
    ++ [1062,1063,1064,1065,1066,1067,1068,1069,1070,1071,1072,1073]
    ++ [1074,1075,1076,1077,1078,1079,1080,1081,1082,1083,1084,1085]
    ++ [1086,1087,1088,1089,1090,1091,1092,1093,1094,1095,1096,1097]
    ++ [1098,1099,1100,1101,1102,1103,1104,1105,1106,1107,1108,1109]
    ++ [1110,1111,1112,1113,1114,1115,1116,1117,1118,1119,1120,1121]
    ++ [1122,1123,1124,1125,1126,1127,1128,1129,1130,1131,1132,1133]
    ++ [1134,1135,1136,1137,1138,1139,1140,1141,1142,1143,1144,1145]
    ++ [1146,1147,1148,1149,1150,1151,1152,1153,1154,1155,1156,1157]
    ++ [1158,1159,1160,1161,1162,0])
  , fsE 2998 0 (r 99 101 ++ [103,107,133,134,156,178,1348]), fsS 3 ([1164] ++ z 2)
  , fsE 3001 0 (r 99 101 ++ [103,133] ++ r 157 159 ++ [179,1349]), fsS 3 ([1166] ++ z 2)
  , fsE 3004 0 (r 99 101 ++ [103,133] ++ r 160 162 ++ [180,1350]), fsS 3 ([1168] ++ z 2)
  , fsE 3007 0 (r 99 101 ++ [103,133] ++ r 163 165 ++ [181,1351]), fsS 3 ([1170] ++ z 2)
  , fsE 3010 0 (r 99 101 ++ [103,133] ++ r 166 168 ++ [182,1352]), fsS 3 ([1172] ++ z 2)
  , fsE 3013 0 (r 99 101 ++ [103,133] ++ r 147 149 ++ [183,1353]), fsS 3 ([1174] ++ z 2)
  , fsE 3016 0 (r 99 101 ++ [103,133] ++ r 150 152 ++ [184,1354]), fsS 3 ([1176] ++ z 2)
  , fsE 3019 0 (r 99 101 ++ [103,133] ++ r 153 155 ++ [185,1355]),
  fsS 120 (
    [1178,0,1187,1188,1189,1190,1191,1192,1193,1194,1195,1196]
    ++ [1197,1198,1199,1200,1201,1202,1203,1204,1205,1206,1207,1208]
    ++ [1209,1210,1211,1212,1221,1222,1223,1224,1225,1226,1227,1228]
    ++ [1229,1230,1231,1232,1233,1234,1235,1236,1237,1238,1239,1240]
    ++ [1241,1242,1243,1244,1245,1246,1255,1256,1257,1258,1259,1260]
    ++ [1261,1262,1263,1264,1265,1266,1267,1268,1269,1270,1271,1272]
    ++ [1273,1274,1275,1276,1277,1278,1279,1280,1289,1290,1291,1292]
    ++ [1293,1294,1295,1296,1281,1282,1283,1284,1285,1286,1287,1288]
    ++ [1247,1248,1249,1250,1251,1252,1253,1254,1213,1214,1215,1216]
    ++ [1217,1218,1219,1220,1179,1180,1181,1182,1183,1184,1185,1186])
  , fsO []
]

private def miniInvSteps : List FraigStep := [
  fsS 1593 (
    z 6 ++ [86,87,88,89] ++ z 2 ++ [86,87,88] ++ z 3 ++ [86] ++ z 5 ++ [86,97,98,99] ++ z 2
    ++ [86,97] ++ z 4 ++ [86,97,98] ++ z 7 ++ [111] ++ z 12 ++ [111] ++ z 270 ++ [394] ++ z 6
    ++ [397,400] ++ z 7 ++ [404,407] ++ z 7 ++ [411,414] ++ z 7 ++ [418,421] ++ z 7 ++ [425,428]
    ++ z 7 ++ [432,435] ++ z 7 ++ [439,442] ++ z 4 ++ [446] ++ z 7 ++ [450,453] ++ z 7
    ++ [457,460] ++ z 7 ++ [464,467] ++ z 7 ++ [471,474] ++ z 7 ++ [478,481] ++ z 7 ++ [485,488]
    ++ z 7 ++ [492,495,0,446,447,448,446,449,450,451,452,453]
    ++ [454,455,450,453,456,457,458,459,460,461,462,457]
    ++ [460,463,464,465,466,467,468,469,464,467,470,471]
    ++ [472,473,474,475,476,471,474,477,478,479,480,481]
    ++ [482,483,478,481,484,485,486,487,488,489,490,485]
    ++ [488,491,493,492,494,495,496,497,493,495,0,446]
    ++ [447,448,446,449,450,451,452,453,454,455,450,453]
    ++ [456,457,458,459,460,461,462,457,460,463,464,465]
    ++ [466,467,468,469,464,467,470,471,472,473,474,475]
    ++ [476,471,474,477,478,479,480,481,482,483,478,481]
    ++ [484,485,486,487,488,489,490,485,488,491,492,493]
    ++ [494,495,496,497,492,495,498,394,395,396,397,398]
    ++ [399,404,405,406,411,412,413,418,419,420,425,426]
    ++ [427,432,433,434,439,440,441,395,398,405,412,419]
    ++ [426,433,440,394,397,404,411,418,425,432,439,446] ++ [394] ++ z 60
    ++ [502,446,0,505,500,0,508,503,0,511,506,0] ++ [514,509,0,517,512] ++ z 2 ++ [515] ++ z 2
    ++ [518] ++ z 22 ++ [588] ++ z 17 ++ [605] ++ z 2 ++ [605] ++ z 2 ++ [605] ++ z 5 ++ [556]
    ++ z 8 ++ [614] ++ z 2 ++ [556,557,0,556,557,558,0,619] ++ z 2 ++ [622] ++ z 200 ++ [828]
    ++ z 7 ++ [832,835] ++ z 7 ++ [839,842] ++ z 7 ++ [846,849] ++ z 7 ++ [853,856] ++ z 7
    ++ [860,863] ++ z 7 ++ [867,870] ++ z 7 ++ [874,877,0,828,829,830,828,831,832,833,834,835]
    ++ [836,837,832,835,838,839,840,841,842,843,844,839]
    ++ [842,845,846,847,848,849,850,851,846,849,852,853]
    ++ [854,855,856,857,858,853,856,859,860,861,862,863]
    ++ [864,865,860,863,866,867,868,869,870,871,872,867]
    ++ [870,873,875,874,876,877,878,879,875,877] ++ z 19 ++ [897] ++ z 3 ++ [900] ++ z 3
    ++ [903] ++ z 3 ++ [906] ++ z 3 ++ [909] ++ z 3 ++ [912] ++ z 6 ++ [915,918] ++ z 7
    ++ [922,925] ++ z 7 ++ [929,932] ++ z 7 ++ [936,939] ++ z 7 ++ [943,946] ++ z 7 ++ [950,953]
    ++ z 7 ++ [957,960] ++ z 4 ++ [964] ++ z 6 ++ [967,970] ++ z 7 ++ [974,977] ++ z 7
    ++ [981,984] ++ z 7 ++ [988,991] ++ z 7 ++ [995,998] ++ z 7 ++ [1002,1005] ++ z 7
    ++ [1009,1012] ++ z 71 ++ [127] ++ z 200 ++ [1276,0,1277,0,1278,0,1279,0,1280,0,1281,0]
    ++ [1282] ++ z 9)
  , fsO (r 1158 1165 ++ r 1276 1297)
]


private theorem mini_elab_wf : fastCheckElabWf rv32iMiniCoreElab = true := by decide +kernel
private theorem mini_cec_ok :
    runSeqCec (fastCompileQSeqToAigSeq rv32iMiniCore)
      (fastLowerElabToAig rv32iMiniCoreElab)
      rv32iMiniCoreElab.poSigs.size rv32iMiniCoreElab.flops.size
      32 miniCecSteps = true := by decide +kernel

theorem mini_in_sz : rv32iMiniCoreElab.piIds.size = rv32iMiniInTy.size := rfl
theorem mini_reg_sz : rv32iMiniCoreElab.flops.size = rv32iMiniStateTy.size := rfl
theorem mini_out_sz : rv32iMiniCoreElab.poSigs.size = rv32iMiniOutTy.size := rfl

/-- End-to-end `<= std3` cycle-accurate sequential equivalence (`QuartzCec`) between
`rv32iMiniCore : QSeqModule` and the structural `DFF_ARST` netlist `rv32iMiniCoreElab`. -/
theorem rv32iMiniCore_traceEquiv_netlist :
    let circ := mkElabSeqCircuit rv32iMiniCoreElab miniLowT.1 miniLowT.2.1 miniLowT.2.2
    (∀ (st : rv32iMiniStateTy.interp) (inp : rv32iMiniInTy.interp),
      qtypeOfBits rv32iMiniStateTy (Bits.cast mini_reg_sz (evalNetlistNext true rv32iMiniCoreElab
        (Bits.cast mini_in_sz.symm (qtypeToBits rv32iMiniInTy inp))
        (Bits.cast mini_reg_sz.symm (qtypeToBits rv32iMiniStateTy st)))) =
        (rv32iMiniCore.stepFn st inp).1 ∧
      qtypeOfBits rv32iMiniOutTy (Bits.cast mini_out_sz (evalNetlistOut rv32iMiniCoreElab
        (Bits.cast mini_in_sz.symm (qtypeToBits rv32iMiniInTy inp))
        (Bits.cast mini_reg_sz.symm (qtypeToBits rv32iMiniStateTy st)))) =
        (rv32iMiniCore.stepFn st inp).2) ∧
    TraceEquiv ((flattenQSeq rv32iMiniCore).toSeqCircuit []) circ
      (mini_in_sz.trans (sum_singleton rv32iMiniInTy.size).symm)
      (mini_out_sz.trans (sum_singleton rv32iMiniOutTy.size).symm)
      (fun sG sI => Bits.cast (mini_reg_sz.trans (sum_singleton
        rv32iMiniStateTy.size).symm) sI = sG) ∧
    (∀ (s0 : rv32iMiniStateTy.interp) (inputs : Nat → rv32iMiniInTy.interp) (k : Nat),
      qtypeOfBits rv32iMiniStateTy (Bits.cast mini_reg_sz (Cec.Seq.stateAt circ
        (Bits.cast mini_reg_sz.symm (qtypeToBits rv32iMiniStateTy s0))
        (fun t => Bits.cast mini_in_sz.symm (qtypeToBits rv32iMiniInTy (inputs t))) k)) =
        rv32iMiniCore.stateAt s0 inputs k ∧
      qtypeOfBits rv32iMiniOutTy (Bits.cast mini_out_sz (Cec.Seq.runTrace circ
        (Bits.cast mini_reg_sz.symm (qtypeToBits rv32iMiniStateTy s0))
        (fun t => Bits.cast mini_in_sz.symm (qtypeToBits rv32iMiniInTy (inputs t))) k).2) =
        rv32iMiniCore.outAt s0 inputs k) := by
  have hcec := mini_cec_ok
  unfold runSeqCec at hcec
  cases hgold : fastCompileQSeqToAigSeq rv32iMiniCore with
  | none => simp [hgold] at hcec
  | some gold =>
    cases hlow : fastLowerElabToAig rv32iMiniCoreElab with
    | error _ => simp [hgold, hlow] at hcec
    | ok lowT =>
      have hlowEq : miniLowT = lowT := by simp [miniLowT, hlow]
      rcases lowT with ⟨aig, nx, outs⟩
      simp only [hgold, hlow, Bool.and_eq_true, beq_iff_eq] at hcec
      rcases hcec with ⟨⟨⟨hOutSz, hNxSz⟩, hchkFast⟩, hfraigFast⟩
      have hchk : checkMergePairWf gold.toAig (gold.outs.toList ++ gold.latchNext.toList)
          aig (outs.toList ++ nx.toList) = true := by
        rw [← fastCheckMergePairWf_eq]; exact hchkFast
      rw [hlowEq]
      exact quartzSeq_traceEquiv_netlist rv32iMiniCore rv32iMiniCore_wf
        (fastCompileQSeqToAigSeq_eq _ hgold)
        (fastCheckElabWf_sound mini_elab_wf)
        (fastLowerElabToAig_eq (by decide) hlow)
        mini_in_sz mini_reg_sz mini_out_sz hOutSz hNxSz hchk 32 miniCecSteps
        (fastMergeMiter_eq hfraigFast)

private theorem mini_inv_ok :
    runIndInvCec rv32iMiniCore rv32iMiniInv 64 miniInvSteps = true := by decide +kernel

/-- Unbounded `<= std3` inductive safety (`PdrBridge`) for `rv32iMiniCore`: `x0 == 0` holds at
all reachable cycles along all input traces from any valid reset state. -/
theorem rv32iMiniCore_x0_safe :
    (flattenQSeq rv32iMiniCore).Safe 0 ∧
    (∀ (k : Nat) (s0 : rv32iMiniStateTy.interp) (inputs : Nat → rv32iMiniInTy.interp),
      rv32iMiniCore.initState.matchesState s0 → rv32iMiniCore.badAt s0 inputs k = false) := by
  have h := mini_inv_ok
  unfold runIndInvCec at h
  cases hg : fastCompileQSeqToAig19 rv32iMiniCore with
  | none => simp [hg] at h
  | some g19 =>
    cases hp : indInvProb g19 rv32iMiniInv with
    | none => simp [hg, hp] at h
    | some p =>
      simp only [hg, hp, Bool.and_eq_true] at h
      exact quartzSeq_safe_of_indInv rv32iMiniCore rv32iMiniCore_wf rfl
        (fastCompileQSeqToAig19_eq _ hg) rfl h.1 hp 64 miniInvSteps h.2

private theorem mini_pubPI_instr (a b : rv32iMiniInTy.interp)
    (h : AgreeOn rv32iMiniQp.pubPI (qtypeToBits rv32iMiniInTy a) (qtypeToBits rv32iMiniInTy b)) :
    a.2.2.2.1 = b.2.2.2.1 := by
  rcases a with ⟨da, rda, wea, ia, ra, ca, u⟩
  rcases b with ⟨db, rdb, web, ib, rb, cb, v⟩
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  have hp := h ⟨2 + i, by change 2 + i < 45; omega⟩
    (by dsimp [rv32iMiniQp]; change !(2 + i ≥ 37) = true; simp; omega)
  have hsz : ∀ (v : BitVec 8) (v2 : BitVec 2) (v3 : BitVec 1) (v4 : BitVec 32)
      (v5 v6 : BitVec 1) (w : Unit),
      qtypeToBits rv32iMiniInTy (v, v2, v3, v4, v5, v6, w) ⟨2 + i, by change 2 + i < 45; omega⟩ =
        v4.getLsbD i := by
    intro v v2 v3 v4 v5 v6 w
    change (v ++ (v2 ++ (v3 ++ (v4 ++ (v5 ++ (v6 ++ 0#0)))))).getLsbD (2 + i) = v4.getLsbD i
    rw [BitVec.getLsbD_append]; simp only [show 2 + i < 37 by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]; simp only [show 2 + i < 35 by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]; simp only [show 2 + i < 34 by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]; simp only [show ¬ (2 + i < 2) by omega, ↓reduceIte]
    congr 1; omega
  rw [hsz da rda wea ia ra ca u, hsz db rdb web ib rb cb v] at hp; exact hp

private def miniWbOfInstr (instr : BitVec 32) : BitVec 2 × BitVec 1 × Unit :=
  let opc := instr.extractLsb' 0 7; let rd := instr.extractLsb' 7 2
  let isOp := QBinop.interp .eqBits opc opcOp; let isOpImm := QBinop.interp .eqBits opc opcOpImm
  let isLui := QBinop.interp .eqBits opc opcLui; let isAuipc := QBinop.interp .eqBits opc opcAuipc
  let isJal := QBinop.interp .eqBits opc opcJal; let isJalr := QBinop.interp .eqBits opc opcJalr
  let regWe := QBinop.interp .and (QBinop.interp .or (QBinop.interp .or isOp isOpImm)
    (QBinop.interp .or isLui (QBinop.interp .or isAuipc (QBinop.interp .or isJal isJalr))))
    (QUnop.interp .not (QBinop.interp .eqBits rd 0#2))
  (rd, regWe, ())

private theorem miniCoreStep_wb_eq_fn (st : rv32iMiniStateTy.interp) (inp : rv32iMiniInTy.interp) :
    ((miniCoreStep QType.interp QType.interpFn).interp (st, inp)).2.2.2.2.2.2 =
      miniWbOfInstr inp.2.2.2.1 := by
  rcases st with ⟨a0, a1, a2, a3, apc, u0⟩
  rcases inp with ⟨d0, r0, w0, i0, rs0, c0, v0⟩
  unfold miniCoreStep QFns.interp
  let f : (rv32iMiniStateTy.pair rv32iMiniOutTy).interp → BitVec 2 × BitVec 1 × Unit :=
    fun p => p.2.2.2.2.2.2
  change f _ = _
  dsimp only [qBindSetField, QEExpr.interp, QExpr.interp, QPath.upd, QType.structUpdAt,
    rv32iMiniStateTy, rv32iMiniOutTy, QType.default, QType.defaultStruct,
    QPath.get, QType.structGetAt, mqfst, mqsnd, pMInInstr, qSlice, qAnd, qOr, qNot, qEqConst,
    QUnop.interp, QBinop.interp, f]
  rfl

/-- Unbounded `<= std3` noninterference for `rv32iMiniCore`: secret `fwdData` inputs and
private GPRs (`x1..x3`) never influence observable writeback control (`wbWe`, `wbRd`). -/
theorem rv32iMiniCore_nonInterference :
    QuartzNonInterference rv32iMiniCore rv32iMiniQp := by
  intro s0 s1 _ _ _ tr0 tr1 htr k j hj
  have hwb :
      ((miniCoreStep QType.interp QType.interpFn).interp
        (rv32iMiniCore.stateAt s0 tr0 k, tr0 k)).2.2.2.2.2.2 =
      ((miniCoreStep QType.interp QType.interpFn).interp
        (rv32iMiniCore.stateAt s1 tr1 k, tr1 k)).2.2.2.2.2.2 := by
    rw [miniCoreStep_wb_eq_fn, miniCoreStep_wb_eq_fn]
    exact congrArg miniWbOfInstr (mini_pubPI_instr (tr0 k) (tr1 k) (htr k))
  have hout :
      (rv32iMiniCore.outAt s0 tr0 k).2.2.2.2.2 = (rv32iMiniCore.outAt s1 tr1 k).2.2.2.2.2 := by
    simpa [QSeqModule.outAt, QSeqModule.stateAt, QSeqModule.stepFn, rv32iMiniCore] using hwb
  rcases o0 : rv32iMiniCore.outAt s0 tr0 k with ⟨au0, wd0, np0, pc0, bt0, rd0, we0, u0⟩
  rcases o1 : rv32iMiniCore.outAt s1 tr1 k with ⟨au1, wd1, np1, pc1, bt1, rd1, we1, u1⟩
  rw [o0, o1] at hout
  have hrd : rd0 = rd1 := congrArg Prod.fst hout
  have hwe : we0 = we1 := congrArg (fun p => p.2.1) hout
  subst hrd; subst hwe
  have hjlt : j.val < 3 := by simpa [rv32iMiniQp] using hj
  have hobs : ∀ (au wb npc pc : BitVec 8) (bt : BitVec 1) (rd : BitVec 2) (we : BitVec 1)
      (u : Unit),
      qtypeToBits rv32iMiniOutTy (au, wb, npc, pc, bt, rd, we, u) j =
        if j.val < 1 then we.getLsbD j.val else rd.getLsbD (j.val - 1) := by
    intro au wb npc pc bt rd we u
    change (au ++ (wb ++ (npc ++ (pc ++ (bt ++ (rd ++ (we ++ 0#0))))))).getLsbD j.val = _
    rw [BitVec.getLsbD_append]; simp only [show j.val < 28 by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]; simp only [show j.val < 20 by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]; simp only [show j.val < 12 by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]; simp only [show j.val < 4 by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]; simp only [show j.val < 3 by omega, ↓reduceIte]
    rw [BitVec.getLsbD_append]
    split <;> rename_i hc
    · rw [BitVec.getLsbD_append]; simp only [show ¬ (j.val < 0) by omega, ↓reduceIte]; simp [hc]
    · simp
  rw [hobs au0 wd0 np0 pc0 bt0 rd0 we0 u0, hobs au1 wd1 np1 pc1 bt1 rd0 we0 u1]


end

end MiniAndCtVerification

end LeanQbe.T.Examples.Quartz.Examples.Rv32iCore
