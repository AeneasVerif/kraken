/-
Copyright (c) 2026 LeanQbe Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0ImageData
public import LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0Header

/-!
# Whole-Binary CFG Code/Entry/Vtable Bitmaps & Pure-GMP ROM Readers (`bao1x-boot0.img`)
(`LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0.Boot0CfgBitmaps`)

Pure-GMP (`+`, `*`, `/`, `%`, zero `Nat.bitwise`/`Nat.shiftRight`) radix-tree bitmaps covering
every reachable code address (`25,540` instructions), non-forbidden entry target, and Rust
`core::fmt` vtable `JALR` site across `[0x6000_0000, 0x6001_4004)` in `bao1x-boot0.img`.
-/

set_option autoImplicit false

namespace LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0

@[expose] public section

def cPow256 : Nat :=
  0x10000000000000000000000000000000000000000000000000000000000000000
def pow2_258  : Nat := Nat.mul 4 cPow256
def cPow512  : Nat := Nat.mul cPow256 cPow256
def pow2_768  : Nat := Nat.mul cPow512 cPow256
def cPow1008 : Nat := Nat.mul pow2_768 (Nat.pow 2 240)
def pow2_1024 : Nat := Nat.mul cPow512 cPow512

/-- Assemble a 1024-bit bitmap chunk from four 256-bit words (MSW first) in pure GMP. -/
def cChunk1024 (w3 w2 w1 w0 : Nat) : Nat :=
  Nat.add
    (Nat.mul
      (Nat.add (Nat.mul (Nat.add (Nat.mul w3 cPow256) w2) cPow256) w1)
      cPow256)
    w0

def boot0CodeBank00 : ChunkTree4 :=
  .node4
  (.leaf (cChunk1024
    0xfffdaaabfffffffdaad56ab55aad55aadaaaaaabb7d55fffffd6affeabb7f55f
    0xaeaaaeaaeaad56eaab75bfff5faff5affffeaabbfd5abff5b6aaa556ab6abb75
    0x0000000000000000000000000000000100000000000000000000000000000000
    0x0000000000000000000000000000000000000000000000000000000000000001))
  (.leaf (cChunk1024
    0xbbb6d5b6efdeaffffbf7555dbfef6f76aaaaaab555556aaaaaaaffffb5557fff
    0xffffb55aad56ab55aab55b55555576faaaffffb5557fffffffb55aad56ab55aa
    0xb55b5ff5f5d7daaffafaafebf5f5fafd7ebfafff5557d75fffffbeedfff557b5
    0x55d77dd7afbd7ebfaaebb556d5555aaf6db55bd5b555ab6d555eeefaf6affff7))
  (.leaf (cChunk1024
    0x6edb5ed7b56dbb6dfb7f6fedef6b76bed7edfdbfb5f6addbbdbbed5db5ddaded
    0x6db5f6bf6bf6b7b57dafb7fb77eef6fd6bd6ad5ab6df6df6ddbd5dafb7f6bdbe
    0xb7d6fb6fedf5af6ff6fdb775bb5bedbab6ffafdafb5edfb7f6bb6fb6fed5d6ad
    0x6ad6adb56dab6d5f5fdb7b7bb7bdbaedabb6af6dbb75f6defbdedd7b6adb5bdf))
  (.leaf (cChunk1024
    0xaaaaad556aabaaaeaabaaafeaaab556aafaaabfaaaad55aabeaaff75557faaaa
    0xaaaaaafaaaaaaaaaaaaaaaab56daaab56d5b55aad55aaaaaab6daaaad5b56db6
    0xdb6daaaaddadfabf5f6fad5d6fd6bbb7b5abdbb7deeb575aef6f7bbb6f6fdaf6
    0xfdbf6fedfb7eb7edfadf5beb76dafaddaddadff5d6badfdaff5db7db7f6eedbb))

def boot0CodeBank01 : ChunkTree4 :=
  .node4
  (.leaf (cChunk1024
    0xaabfffffffdaad56ab55aad55aadaad6baad7ff55b5feaabaa22236222362223
    0x806ba01f5a01806ba01f5a01444462223558888d11118888dbaed7ff55adb888
    0x8e8888d5aab6aad6ffdffffffffadbfffffffafd6dfffffffd7fffb77feb7aea
    0xad5ffeffffb5557fffffffb55aad56ab55aab55b55bffaafd5555555d6aaaaaa))
  (.leaf (cChunk1024
    0xffd755ab6aadbd55b55aaaaaaabd544446a22231111a2223c4447ad1111a2223
    0x1111a8888d1111c035d00fad00c02ae807d68044446fd5db77755aeabab6b5d5
    0x6aaaaaaaffffb5557fffffffb55aad56ab55aab55b57fffdaaabfffffffdaad5
    0x6ab55aad55aadabeaaffffb5557fffffffb55aad56ab55aab55b55ad757fffda))
  (.leaf (cChunk1024
    0xa2223511118888dc44475d555eaebb6ab544446a222376b5571111d5aaaaf575
    0xaaab5beaab5556b6ab556eabd755555555b5555daeb6d556faabdd556af5bada
    0xad555556aadb777575aad56d6aaab5beaaffffb5557fffffffb55aad56ab55aa
    0xb55b56faab5000aac00300eb5554002aaab8075555555af6aab6daaaaaaaeaad))
  (.leaf (cChunk1024
    0x6ad6dbefaab5556bdaaaaabf56aaad5aaaaaab575efdea22235fffeb57fffd7b
    0xffd55effeaafbff6afdff557f7faaffbfaaffdfaaffefaafff7aafffbaafffda
    0xabffeaabf55555555555444462223bfffed555fffffffed56ab55aad56aad56d
    0x5beaae2223555557ad55b6baa8888d44446222371111d75557abaedaad575d7e))

def boot0CodeBank02 : ChunkTree4 :=
  .node4
  (.leaf (cChunk1024
    0xfffffffb55aad56ab55aab55b55beaadc44475dbaf5afb5ad5c44475dbaf5afb
    0x5ad55d555a8888d6aaa8888f1111d76ebd6bed6b544447a8888d444462223557
    0x1111d76ebd6bed6b555f1111d76aaf555d6aeaaaad556aad5556b7d57ed55557
    0x5fb55d5556ef6bbfdaaaaaaaabaaaaaaaeaf7affeaaaaaaaaaaaaaaad57d55ab))
  (.leaf (cChunk1024
    0xf5d7ed56a8888dc444622235d571111d76ebebafdab544446b551111dc444622
    0x23aed5c44475dbafaebf6ad51111ad5ad5444475557555aad555556f1111d76e
    0xbebafdaad51111f5556bd1111e2223aeaebebaeed5abf1111aea8888d55555ad
    0x1111eaaaeaab5b555555aaab44446aaaeaab5b555555aaaad544446ffffb5557))
  (.leaf (cChunk1024
    0x01f5a01806ba01f5a01c44475dabaa222375c44475dabaab575e2223aed5d511
    0x11bab8888ebb575575d601ae807d680601ae807d6806ab556daaaaad556aac44
    0x478888ebb75f5d7ed5aaaf5b5555555b555aaabd5555abaaaaaaad5ad56ad888
    0x8f1111d76ebebafdab555eb6aaaab555aaaad5557555aad555556ab8888ebb75))
  (.leaf (cChunk1024
    0xfb5557fffffffb55aad56ab55aab55b55beaaaaab6faab55ffff6aaaffffffff
    0x6ab55aad56ab556ab6a2223555444478888ebb75f5d7ed5aab6d5555aaabaaaf
    0xc44475dbafaebf6ad51111aafabf555aaaaeab5d56abfffed555fffffffed56a
    0xb55aad56aad56d56faad56aaeba22235555abf1111d76aea8888d5556af806ba))

def boot0CodeBank03 : ChunkTree4 :=
  .node4
  (.leaf (cChunk1024
    0xab55b5ae2223aed5d51111e2223aed5d51111aab5e2223aed5d51111aab55c44
    0x475dabaa222371111d76aea8888f1111d76aea8888d55af1111d76aea8888d55
    0xaae2223aed5d51111b57fffdaaabfffffffdaad56ab55aad55aadabfffed555f
    0xffffffed56ab55aad56aad56d5ffff6aaaffffffff6ab55aad56ab556ab6afff))
  (.leaf (cChunk1024
    0xf5affffad7ffffd55fffd6d5dd55555576bb6aeaafaaaaaaaaaaaaaaadaf555a
    0xaaab6df7d55aaab5ed55555aaab6ffffaaabadf5d6d5bd5f57ffdd57af5f5abf
    0xffffebffeab6ebafebffebedfff5556ab555f5f5556d7eb5fd57d55c44478888
    0xebb57555aef1111d76aea8888d5555aab5affffb5557fffffffb55aad56ab55a))
  (.leaf (cChunk1024
    0xebadfeab556dfd56ad6f7eab56edddffeb555fdafef57b5d5abab5efdbedf75f
    0xffef6aaf7d576f6bafefbff55ebfffeaffebed6ad77ff55fafd7f5fafdabffaf
    0xafafaedbfebf5fafafd7ebebfafaafd7ebfad5aab5f5b55daaf57fffffad5faf
    0xf5fd7bfb5afd75ebbaaaff5effffaaaad5fd7575fafaf5d6bafabeafd6d7f5f5))
  (.leaf (cChunk1024
    0x5555b6dbaad55b7d6dffbaaaf5eabffffff7ebadfd7afd7ddb5b7aabebafd6ed
    0x7d7dffff5aff5fd6ddd68888de2223d8888efffff7d6febeb5f5f75f5d6ad56b
    0xebedbab6adf7f6efeebdd57ffff5d7ffdf5eadfff5aaf75f5fbf5afd7eaeeb5a
    0xdbd556daafb7dd7fffff5aaabd6ab55d7b5deaf56bdffb7feaad55556abaaaff))

def boot0CodeBank04 : ChunkTree4 :=
  .node4
  (.leaf (cChunk1024
    0xaed7dbfb5edf5beb7db7f6fad7b7fb7edbbaddadf6dd5b7fd7ed7daf6fdbfb5d
    0xb7db7f6aeb56b56b56dab6d5b6afafedbdbddbdedd76d5db57b6ddbafb6f7def
    0x6ebdb56dadefdddb6adb77ef57fffdfbaaaedff7b7bb5555555aaaaab5555555
    0xaaaaabd5fdfadfaaad55755d5d5d5d5d5d5d5d5d555555555555555555555555))
  (.leaf (cChunk1024
    0xd5556adab6db6db6d5556ed6fd5fafb7d6aeb7eb5ddbdad5eddbef75abad77b7
    0xbdddb7b7ed7b7edfb7f6fdbf5bf6fd6fadf5bb6d7d6ed6ed6ffaeb5d6fed7fae
    0xdbedbfb776ddb76daf6bdab6ddb6fdbfb7f6f7b5bb5f6bf6fedfdafb56eddedd
    0xf6aedaeed6f6b6dafb5fb5fb5bdabed7dbfdbbf77b7eb5eb56ad5b6fb6fb6ede))
  (.leaf (cChunk1024
    0xa8888eb5aeffffbfffed555fffffffed56ab55aad56aad56d555555dbeaaf444
    0x46f58888d576a2223c4446a8888d5aad7defeaabb57ebaafd55fef55755feaaa
    0xaaaaeb555555555556aab555d557555d557f5555aab557d555fd5556aad55f55
    0x7fbaaabfd5555555557d5555555555555555ab6d555ab6adaad56aad555555b6))
  (.leaf (cChunk1024
    0xd55d5afb556aafadb6beaad5ffffffffabd6aaab5eab5557ffffefd55d555bea
    0xad1111aadfaeb8888ebb557abaaafed56aa222351111adfafafff5dfeb7ebad7
    0xaeef5eaeb5fd77baff756ff575edd8888fef5eb7f5f5eeb5f75fbc44475daabd
    0x5d7daaeb5c44475daabd5d77ed56aa2223aada8888f5ae2223aed55eaebed56a))

def boot0CodeBank05 : ChunkTree4 :=
  .node4
  (.leaf (cChunk1024
    0xaab5d6d75aab555aaaeadaafd6fb6d5a8888eb1111f5af8888ebb55756b56d57
    0xdaab544447eb5551111ade2223aed55d5afb557544446aad5555555ffff6aaaf
    0xfffffff6ab55aad56ab556ab6b5556df5556aaab555aaabffffc4446b6b7ff55
    0xd6bc4446feadea2223dd57571111d76aaead7daab55dab5d6ffabeadde2223ae))
  (.leaf (cChunk1024
    0x6ebeaae2223555b5dd5d5b1111e2223aed55eaebed56eb6d55d6fd55ed5756bb
    0xffd57bfaaaaaad5bd5555aaaad6ad5556abe2223aed55eaebed5aa2223b8888e
    0xbb557abafb56a8888d806bc03ebe01806bc03ebb5402b5fbaa8888f1111d76aa
    0xf575f6ad57bb5aad78888ebb6abd5d6aab6aab556ab55f6ab551111bb6aaaaaa))
  (.leaf (cChunk1024
    0x76aaf575f6ab57aaab555c44475daabd5d7daad5c4446aadaaabf1111d76aaea
    0xd555b5557ae2223aed55eaebed5aa22235aabaad8888d55555d555deaeaaabaa
    0xaaaaaab556aabd55fd55fd6aaaad56aadc44475daabd5d6aebed5557daad556a
    0xdb57755ab62223e2223aed55eaebed56d51111b5eab55b6aaab7aeaad56aaaaf))
  (.leaf (cChunk1024
    0xb5dd75f1111d76aaead7daab544447aad7fff8888ebb55756bed55abfff557ff
    0x5eb5b5bff5d7faabebffaeab5555aaaaeaaaaaaaaaaaaaaaaad1111d5aaaab6a
    0x2223d5558888d5555b51111aaaabaf55f5b444477d544446e2223575555d6c44
    0x46aad55ab6abaaab1111e2223aed55eaebed56ab7b6d76d55ed6dbad5af1111d))

def boot0CodeBank06 : ChunkTree4 :=
  .node4
  (.leaf (cChunk1024
    0xffffebfeaffffffffeabafb7afff55d5babfed5fdaaefd7f6ab57af555aaffff
    0xfabfab6b6b56dbfffffffffd6b6eafbf56d6d6dfaaed5af56eaaeb5d5bbbd556
    0xaaafffd7fafebfb57ffafadd7d76dfff5eb5eb6add7ff5eb5eb6add5ffaf5af5
    0xb56eaffd7ad7adab75fab5fd44446b7ffd6ab5bbeabaeb5d757eaaee222355d6))
  (.leaf (cChunk1024
    0xb76d5abb6eb6b57aaead56b56aadb5fffff557ebfffbeafaaaabfb57feb556ab
    0xaad5d75757556b6b5aeabf5f6aaaadb55556f55fd6addefeeb7d756d7af75bf5
    0x57fffaab556aaeaaffffffd55d55ffffed6dfffffeabbfefeabab57fffffbd6b
    0xdb7bdbdfbeadef7bdfb6adbed556aaf5bed6dab6db6aaaed7d55b5b5b56affff))
  (.leaf (cChunk1024
    0x556aaaaaab5556aaaab5aaaaaab555555555577dd5bb5deaaaaabaaadf55ad55
    0xaab57556aaeb55f5f5aaaaab555555f5aaaaab5555f5aaaaab5555f5f5ffeabd
    0x5576ad6ddd6b555555556dbffd555557fffdfd6bfeb5aeb7dffffd7fff5eb5ea
    0xaaaabeffaf6aeebd7ffaafffaaffffab57fffffffd7babb5eeeddb7b55ad75da))
  (.leaf (cChunk1024
    0xffffd6deb6dad6df7ead777ffeb5555ab5ebebd6bd5b5bb5ffebb5fadf6aad55
    0x57d6aadabeaaaaaaaffeaabaaebeeaf6b75576ddd56ab7f5b55fad7dbbabdaf6
    0xbdd7baf75bbaad557f7fafd6dbdaebed5ad6d5557eb5ab7aaaead57ffd7dd557
    0xffdd6eead7ad6b5f6b5555fad6aabaaaed57fafeafff5fdb6fbfaafaaaadfd55))

def boot0CodeBank07 : ChunkTree4 :=
  .node4
  (.leaf (cChunk1024
    0x75ed7555dd56ad7deab5ad5eaf6dfeaafdfdf6dead76aebb5d5abeefbaf7bb5d
    0x7df7b5ebaeebaf5f7bef76d7fd7ffb5b5555b6b6aaadaaaab5556adad55ab6b5
    0x56db555aab6dd5b6db5bb6adb5adb6dad6ad5adaadb6ab55ab75ab5b5baddddd
    0x6aaaab5db5556aaaaaafff5aaaaaaaaaaaaaaaaaaad5555555555aaaaaaaaaab))
  (.leaf (cChunk1024
    0xd775d5f757dd5edaedbddd6eddaab6daad76ed6db6d5ab755b6d5bb755b6db56
    0xdeb5b56adf76aad5b6d5ad75adb6adf7555b6ad55b575adb6adf7556db6d55af
    0x5ab6dab76b55b6dbb76bb6b6d57556bab76b5ad6daadababab6bd55aadeedb55
    0xaabad6f5b6dadd6dadd5abbaab5abaaedf77abdbd555aaaaf56eb6eb6fef5757))
  (.leaf (cChunk1024
    0x56d55b6d556d555555555555555555555556b5555aaaad555ad5555555fadaff
    0xfffeaaf7d57f57ffd555ffff6b56fabab56b57b55db6aaaaaf556daadaab5575
    0x55fb7555eedb5557dad5556adfffaeab5d55dad55b6b56b6eab55b5d55dad55b
    0x6b56b6eb7ffffbffd7fffffaaffd7f5eabdab5eafff55555555aabd56fb5f6be))
  (.leaf (cChunk1024
    0x6b75adad6d6badd6b6b6ed75b76b6b6ed75aeb6d6eb5d6b6bf5aebbd6bafd7eb
    0xbd7f7eb5ef5ebd7ef7bdef7bdef7bdebdebafefdffffbbfefb556d55556db6da
    0xab5ad6d555556dad6db6aad6d555555555555aaab6aadb6aadaab6daaaaaaaaa
    0xaaaaaaaaaadadaab6aaaaaaaaaaaab55aaaaaaaaaaaaaaaaad555b556aadaab5))

def boot0CodeBank08 : ChunkTree4 :=
  .node4
  (.leaf (cChunk1024
    0x7ab7baf7b757b7577edfb757776dd76eaaaaadaabd75d77776babad55aaaf555
    0x7ffd57f5bd75ebaffaaab57abaf575eaebd7af5ebd7af5ebd75d7af5d75d75d7
    0xaad55555555aaaaaaaaaadb6db6adb6db76edfb6b6dadd6b6d6dadb5b6b5d6ba
    0xd75adad5ad6d6b6b5b5aeb5b5badd6dad6d6eb5d6b6b5b5b6b5d6dadd76d6baf))
  (.leaf (cChunk1024
    0x7ed55f5ffababaab7ffaaaad56ab56d75d77fd6ebaeff5daefef5abaf575eaad
    0x7fab556ffd5555aad56adaeffaddfebd6eff5baeab55d5ebadbfebb7aaafffaa
    0xb6f6aebeb5f7df7efdefeff56feaaffbafbfbfbfbfbff7afdfefdfbd5bebbdf5
    0xdef7df5ebb5b76db6b6b55b6db55aeddaaf75f6bdaf55eebdd76bd5bdd75b7dd))
  (.leaf (cChunk1024
    0xb77faf5bbfab75d56abd7575b7fd76f555d555555ead556aebd5d756af56b6ae
    0xb75b5b5555d5abd6aebaaabebaf55d75abd75ebaebd7af575d7af5ebaebd75df
    0xebd575575d75ffffff5b6b6dbd55ff5555feaaabfd5555555556aaaaabfd5ab6
    0xaaaaaaeb6ffaedfffffeafd5555755f55555d555555555ffff5b5fffffdaad55))
  (.leaf (cChunk1024
    0xad5555b6db6d5aab6db55b5b6db776edb6d56b5b6adb5b555555b6d55756ad55
    0x55d6aaaaaad55aaaaaaaaaaaaaaaaaaaabddbdf5ad555756aaaaaaab555556ba
    0xf5f5d7d7adaeabaaadaebaebaebadab55b555aaaadab5555556ad55556aaaaaa
    0xab56aeaabaaaaab6d5ad5b75f5ad5eaadb5eb5aab5f55557aaaab55aad5b7f5e))

def boot0CodeBank09 : ChunkTree4 :=
  .node4
  (.leaf (cChunk1024
    0xdab6db6d6eaab6dadbb775ab6dab6ed75b6d56b76b5b5ad56eaededad756add6
    0xaaaeadded56ad6eb6d7afdbadb7777aebbd776ddfbfbd6b7fb557aadeb75b757
    0x7d7575aeebedaedf6baeeaeabdd6d575ffdfabfdebb6f5755adaaabafeadfb6d
    0xfbefdf6b56bad6f5beadabaaaaeaeebd5f7555dfbefdebf6bffedb6b6aad5b56))
  (.leaf (cChunk1024
    0x5aaad6dbefaab5556bdaaaaab5556d6d6aab557afef55fd5affaad7d6af5d5aa
    0xdadaab55aaebad6ad5556aeaeafebfffd5555555ab56d6d6ab557aaf6ad75eaa
    0xf55bed7dafb5bd757dd5f757b6bb6eddd6eddaab5b6ab5db75b6db6db75ab6aa
    0xddbb6db6d5b6eb6adab76ed6adb6adaf5adab56eddaaaab6daab5bad56dab7dd))
  (.leaf (cChunk1024
    0xfffaadbab5555d7aad5555aeaaaaaad6ab5d6aab55eab55eaaaaaaebd5556aaa
    0xeaaaaadaaaaabaf5555aaabaaaaab6aaaabaaeaaeaaad5555556d5dd5d7d55aa
    0xd5555ababaaab55ab57def5b56aaabaababaaaaaaaaaad555555556dd6b6aaaa
    0xd55555555555555555557bb7bb5aaaad55d76eabaabd555555555555555aaf55))
  (.leaf (cChunk1024
    0xaadabaafadafd6f55b5b5bd6aaaaaeaabff6aeaaeed55edeaafafd5baab5eeaa
    0xd6feaedbfffb5faad55edd6dffffedfbd55557d7d5555afffeabaeabf5faebfd
    0xf6fedd7eeaffefdd5fddb55baf5b75d5fbbbdf5bd6fff5ff7af5aad75d7775d6
    0xdd757ff5aff5efbaf55555ddedfed7db755d7feabaffaaead6afaeadabf55ad7))

def boot0CodeBank10 : ChunkTree4 :=
  .node4
  (.leaf 0x2)
  .zero
  .zero
  .zero

def boot0EntryBank00 : ChunkTree4 :=
  .node4
  (.leaf (cChunk1024
    0xfffdaaabfffffffdaad56ab55aad55aada8aaaabb7d55fffffc6affeabb7f15f
    0x8eaaaeaaeaad56eaab75bfff1f8ff58ffffeaabbfd5abff5b6aaa416ab6abb75
    0x0000000000000000000000000000000100000000000000000000000000000000
    0x0000000000000000000000000000000000000000000000000000000000000001))
  (.leaf (cChunk1024
    0xbbb6d5b6efdeaffffbf7555dbfef6f76aaaaaab555556aaaaaaaffffb5557fff
    0xffffb55aad56ab55aab55b51555576faaaffffb5557fffffffb55aad56ab55aa
    0xb55b5ff1f1d7daaff8faafebf5f5fafd7ebfafff5547d75fffffbeedfff557b5
    0x55d77dd7afbd7ebfaaebb556d5555a8f6db55bd5b555ab6d555eeefaf6affff7))
  (.leaf (cChunk1024
    0x6edb5ed7b56dbb6dfb7f6fedef6b76bed7edfdbfb5f6addbbdbbed5db5ddaded
    0x6db5f6bf6bf6b7b57dafb7fb77eef6fd6bd6ad5ab6df6df6ddbd5dafb7f6bdbe
    0xb7d6fb6fedf5af6ff6fdb775bb5bedbab6ffafdafb5edfb7f6bb6fb6fed5d6ad
    0x6ad6adb56dab6d5f5fdb7b7bb7bdbaedabb6af6dbb75f6defbdedd7b6adb5bdf))
  (.leaf (cChunk1024
    0xaaaaad556aabaaaeaabaaafeaaab556aafaaabfaaaad55aabeaaff75557faaaa
    0xaaaaaafaaaaaaaaaaaaaaaab56daaab56d5b55aad55aaaaaab6daaaad5b56db6
    0xdb6daaaaddadfabf5f6fad5d6fd6bbb7b5abdbb7deeb575aef6f7bbb6f6fdaf6
    0xfdbf6fedfb7eb7edfadf5beb76dafaddaddadff5d6badfdaff5db7db7f6eedbb))

def boot0EntryBank01 : ChunkTree4 :=
  .node4
  (.leaf (cChunk1024
    0xaabfffffffdaad56ab55aad55aada8d63a8d7ff55b5fea2baa22236222362223
    0x806ba01f5a01806ba01f5a01444462223458888d11118888dbaed7ff55adb888
    0x8e8888d5aab6a2d6ffdffffffffadbfffffffafd6dfffffffd7fffb77feb78ea
    0xad5ffeffffb5557fffffffb55aad56ab55aab55b51bffaafd5555555d6aaaaaa))
  (.leaf (cChunk1024
    0xffd755ab6aadbd55b55aaaaaaabd544446a22231111a2223c44478d1111a2223
    0x1111a8888d1111c035d00fad00c02ae807d68044446fd1db77755ae8bab6b1d5
    0x6aaaaaaaffffb5557fffffffb55aad56ab55aab55b57fffdaaabfffffffdaad5
    0x6ab55aad55aadabeaaffffb5557fffffffb55aad56ab55aab55b51ac757fffda))
  (.leaf (cChunk1024
    0xa2223511118888dc44475d551e8ebb6ab544446222237630571111d5aaa8f475
    0xaaab5beaa35556b6ab546e2bc755555551b5555d8eb6c556fa8bdc546af5bada
    0xac555516a2db777575a2d56c6aaab5beaaffffb5557fffffffb55aad56ab55aa
    0xb55b56faab5000aac00300eb5554002aaab8075555555af6aab6daaaaaaaeaad))
  (.leaf (cChunk1024
    0x6ad6dbefaab5556bdaaaaabf46a8ad1aaaaaab475efdea22235fffeb57fffd7b
    0xffd55effeaafbff6afdff557f7faaffbfaaffdfaaffefaafff7aafffbaafffda
    0xabffeaabf55555555555444462223bfffed555fffffffed56ab55aad56aad56d
    0x5beaae2223555557ad55b6baa8888d44446222371111d75547a3aedaad571c7e))

def boot0EntryBank02 : ChunkTree4 :=
  .node4
  (.leaf (cChunk1024
    0xfffffffb55aad56ab55aab55b55beaadc44475db8f1afb5ad5c44475db8f1afb
    0x5ad51d555a8888d6aaa8888f1111d76e3c6bed6b544447a8888d444462223557
    0x1111d76e3c6bed6b545f1111d76a8f555d68ea2a8d556a8d5556b7d57ed55547
    0x5fb55d5516ef6bbfd8aa8aa2abaaaaaaaeaf78ffeaaaaaaaaaaaaaa8d47d51ab))
  (.leaf (cChunk1024
    0xf1d7ed56a8888dc444622235d571111d76e3e3afdab544446b551111dc444622
    0x238ed5c44475db8f8ebf6ad51111ad5ad5444471547555aad555516f1111d76e
    0x3e3afdaad51111f55563d1111e2223aeae3e3aeed5abf1111aea8888d55555ad
    0x1111e2a8eaab5b555545a8ab444462a8eaab5b555545aa8ad144446ffffb5557))
  (.leaf (cChunk1024
    0x01f5a01806ba01f5a01c44475da3aa222375c44475da3aa3475e2223aed1d511
    0x11bab8888ebb475471d601ae807d680601ae807d680623546daaaaad546aac44
    0x478888ebb71f1d7ed5aa8f5b5555555b551aaabd1551a38aaaaaad58d568d888
    0x8f1111d76e3e3afdab551eb6aaaab551aaaad1547555aad555516ab8888ebb71))
  (.leaf (cChunk1024
    0xfb5557fffffffb55aad56ab55aab55b55beaaaaab6faab55ffff6aaaffffffff
    0x6ab55aad56ab556ab6a2223545444478888ebb71f1d7ed5aa36d5555aaa3aa8f
    0xc44475db8f8ebf6ad51111aafabf555aaaae2b1d46abfffed555fffffffed56a
    0xb55aad56aad56d56faad46aaeba22231551a3f1111d768ea8888c55468f806ba))

def boot0EntryBank03 : ChunkTree4 :=
  .node4
  (.leaf (cChunk1024
    0xab55b5ae2223aed1d51111e2223aed1d51111aa35e2223aed1d51111aa355c44
    0x475da3aa222371111d768ea8888f1111d768ea8888d51af1111d768ea8888d51
    0xaae2223aed1d51111b57fffdaaabfffffffdaad56ab55aad55aadabfffed555f
    0xffffffed56ab55aad56aad56d5ffff6aaaffffffff6ab55aad56ab556ab6afff))
  (.leaf (cChunk1024
    0xf5affffad7ffffd55fffc6c5dd55555576bb68eaafaaaaaaaaaaaaaa8d8f551a
    0xaaab6df7d55aaab5ed55555aaa36ffffaa8b8df1c6c5bd1f57ffdd478f1f1abf
    0xffffe3ffe2b6ebafe3ffe3edfff1556ab555f1f1556d7e31fc57d55c44478888
    0xebb475458ef1111d768ea8888c5545aab1affffb5557fffffffb55aad56ab55a))
  (.leaf (cChunk1024
    0xebadfeab546dfd56ac6f7eab56edddffe3515fdafef57b1d5abab5efdbedf71f
    0xffef68af7d576f6bafefbff55e3fffe8ffebec6ad77ff15f8fc7f1f8fdabffaf
    0x8f8f8edbfebf5fafafd7ebebf8faafd7ebfad188b5f1b55daaf57fffffad5faf
    0xf1fd7bfb58fd75ebbaaaff5effff88a2d5fd7575faf8f1d63afabeafd6c7f5f5))
  (.leaf (cChunk1024
    0x5555b6dbaad55b7d6dffbaaaf1eabffffff7eb8dfd7afc7ddb1b7aabeb8fd6ed
    0x7d7dffff1aff5fd6ddd68888de2223d8888efffff7c6febeb5f1f71f1d62d56b
    0xe3edba368df7f6efeebdd57ffff1d7ffdf1e8dfff5aaf75f1fbf5afc7eaeeb5a
    0xdbd556daafb7dc7fffff1aaabc6a351d7b5deaf56bdffb7feaad45456a3a8aff))

def boot0EntryBank04 : ChunkTree4 :=
  .node4
  (.leaf (cChunk1024
    0xaed7dbfb5edf5beb7db7f6fad7b7fb7edbbaddadf6dd5b7fd7ed7daf6fdbfb5d
    0xb7db7f6aeb56b56b56dab6d5b6afafedbdbddbdedd76d5db57b6ddbafb6f7def
    0x6ebdb56dadefdddb6adb77ef57fffdfbaaaedff7b7bb5555555aaaaab5555555
    0xaaaaabd5fdfadfaaad51755c5c5c5c5c5c5c5c5d555555555555555555555555))
  (.leaf (cChunk1024
    0xd5556adab6db6db6d5556ed6fd5fafb7d6aeb7eb5ddbdad5eddbef75abad77b7
    0xbdddb7b7ed7b7edfb7f6fdbf5bf6fd6fadf5bb6d7d6ed6ed6ffaeb5d6fed7fae
    0xdbedbfb776ddb76daf6bdab6ddb6fdbfb7f6f7b5bb5f6bf6fedfdafb56eddedd
    0xf6aedaeed6f6b6dafb5fb5fb5bdabed7dbfdbbf77b7eb5eb56ad5b6fb6fb6ede))
  (.leaf (cChunk1024
    0xa8888eb18effffbfffed555fffffffed56ab55aad56aad56d455555dbeaaf444
    0x46f58888d576a2223c4446a8888d1a8d7defeaabb57e3a8fc55fef54755feaaa
    0xaaaaeb555555555556aab555d557555d557f5555aab557d555fd5556aad55f55
    0x7fbaaabfd5555555557d5555555555555555ab6d555ab6adaad56aad555555b6))
  (.leaf (cChunk1024
    0xd51d1afb556aaf8db63eaad5ffffffff8bc6aaab1ea35557ffffefc55c555bea
    0xad11118adf8eb8888ebb547a3a8afed56aa2223511118dfafafff5dfe37ebad7
    0xaeef1e8e35fc77baff746ff575edd8888fef1e37f5f5ee35f71fbc44475daa3d
    0x1d7daaeb5c44475daa3d1d77ed56aa2223aada8888f1ae2223aed51e8ebed56a))

def boot0EntryBank05 : ChunkTree4 :=
  .node4
  (.leaf (cChunk1024
    0xaab1d6c71aab555aaaead8afd6fb6d5a8888eb1111f5af8888ebb54746b56c57
    0xdaab544447eb55511118de2223aed51d1afb557544446aad5555555ffff6aaaf
    0xfffffff6ab55aad56ab556ab6b5556df5546aaab151aaabffffc44463637ff55
    0xd63c4446feadea2223dd57571111d76a8e8d7daab55dab1d6ffabeadde2223ae))
  (.leaf (cChunk1024
    0x6e3eaae2223555b1dd1d1b1111e2223aed51e8ebed56eb6d51c6fd51ec57463b
    0xffd57bfaaaa8ad5bd5151aaa8d6ad5556abe2223aed51e8ebed5aa2223b8888e
    0xbb547a3afb56a8888d806bc03ebe01806bc03ebb5402b5fbaa8888f1111d76a8
    0xf475f6ad57bb5aad78888ebb6a3d1d68ab62a3556ab55f6ab551111bb6aaaaaa))
  (.leaf (cChunk1024
    0x76a8f475f6ab57a8ab455c44475daa3d1d7daad5c4446aadaaa3f1111d76a8e8
    0xd155b5547ae2223aed51e8ebed5aa22231a8baad8888c55155d555deaea2abaa
    0xaaaaaa3516aa3d55fd55fd6aaa8d46a2dc44475daa3d1d68ebed5557daad546a
    0xdb477458b62223e2223aed51e8ebed56d51111b1ea355b6aaab78eaad56aaa2f))
  (.leaf (cChunk1024
    0xb5dc75f1111d76a8e8d7daab544447aac7fff8888ebb54746bed55abfff547ff
    0x1e35b1bff1d7faa3e3ff8ea314518a28eaaa8aaa2aa8aaa2aad1111d1a2aab6a
    0x2223c5518888d1555b511118aaabaf55f5b444477d544446e2223571555c6c44
    0x46aad51a36a38aab1111e2223aed51e8ebed56ab7b6d76d55ed6dbad5af1111d))

def boot0EntryBank06 : ChunkTree4 :=
  .node4
  (.leaf (cChunk1024
    0xffffebfeaffffffffeabafb78fff55d5babfed5fdaaefc7f6ab57af555aaffff
    0xfa3fab6b6b56dbfffffffffd6b6eafbf56d6d6dfaaed5af56eaaeb5d5bbbd556
    0xaaafffc7f8fe3fb57ffaf8dc7c76dfff1eb5eb6add7ff1eb5eb6add5ff8f5af5
    0xb56eaffc7ad7adab75f8b5fd4444637ffd6ab5bbe2b8e35d717e2aee222315c6))
  (.leaf (cChunk1024
    0xb76d5abb6eb6b57aaead56b56aadb5fffff157e3fffbeafaa8abfb57feb556ab
    0xaad5d75757556b6b58e8bf1f6aaaadb55556f55fd6addefeeb7c746c7af75bf5
    0x57fff8a3546a8eaaffffffc51d55ffffed6dfffffeabbfefeabab57fffffbd6b
    0xdb7bdbdfbeadef7bdfb6adbed556aaf5bed6dab6db6aaaed7d55b5b5b56affff))
  (.leaf (cChunk1024
    0x556aaaaaab5556aaaab1aaaaaab555555555577dd5bb5deaaaaabaa8df55ad55
    0xaab57556aaeb55f1f1aaaaab555555f1aaaaab5555f1aaaaab5555f1f1ffea3d
    0x5576ad6ddd6b555555556dbffd555557fffdfd6bfeb5aeb7dffffd7fff5eb5ea
    0xaaaabeffaf6aeebd7ff8afffaaffffab57fffffffd7babb5eeeddb7b55ad75da))
  (.leaf (cChunk1024
    0xffffc6deb6d8d6df7eac777ffeb1145ab1ebe3d6bd5b5bb1ffe3b5f8df6aad55
    0x57c6aadabe2aaaaaaffe2a3a8ebeeaf6b75576ddd56ab7f5b55fad7dbbabdaf6
    0xbdd7baf75bbaac557f7f8fd6dbdaebed5ad6d5557eb5ab7aaaead57ffc7dc557
    0xffdd6eead7ad6b5f6b5555fad6aabaaaed57f8fe2fff1fdb6fbfaafaaaadfd55))

def boot0EntryBank07 : ChunkTree4 :=
  .node4
  (.leaf (cChunk1024
    0x75ed7555dd56ad7deab5ad5eaf6dfeaafdfdf6dead76aebb5d5abeefbaf7bb5d
    0x7df7b5ebaeebaf5f7bef76d7fd7ffb5b5555b6b6aaadaaaab5556adad55ab6b5
    0x56db555aab6dd5b6db5bb6adb5adb6dad6ad5adaadb6ab55ab75ab5b5baddddd
    0x6aaaab5db5556aaaaaafff5aaaaaaaaaaaaaaaaaaad5555555555aaaaaaaaaab))
  (.leaf (cChunk1024
    0xd775d5f757dd5edaedbddd6eddaab6daad76ed6db6d5ab755b6d5bb755b6db56
    0xdeb5b56adf76aad5b6d5ad75adb6adf7555b6ad55b575adb6adf7556db6d55af
    0x5ab6dab76b55b6dbb76bb6b6d57556bab76b5ad6daadababab6bd55aadeedb55
    0xaabad6f5b6dadd6dadd5abbaab5abaaedf77abdbd555aaaaf56eb6eb6fef5757))
  (.leaf (cChunk1024
    0x56d55b6d556d555555555555555555555556b5555aaaad555ad5555555f8d8ff
    0xfffeaaf7d57f57ffd555ffff6b56fabab56b57b55db6aaaaaf556daadaab5575
    0x55fb7555eedb5557dad5556adfffaeab5d55dad55b6b56b6eab55b5d55dad55b
    0x6b56b6eb7ffffbffc7fffffaaffc7f5e2bdab1e2fff55555545aabd56fb5f6be))
  (.leaf (cChunk1024
    0x6b75adad6d6badd6b6b6ed75b76b6b6ed75aeb6d6eb5d6b6bf5aebbd6bafd7eb
    0xbd7f7eb5ef5ebd7ef7bdef7bdef7bdebdebafefdffffbbfefb556d55556db6da
    0xab5ad6d555556dad6db6aad6d555555555555aaab6aadb6aadaab6daaaaaaaaa
    0xaaaaaaaaaadadaab6aaaaaaaaaaaab55aaaaaaaaaaaaaaaaad555b556aadaab5))

def boot0EntryBank08 : ChunkTree4 :=
  .node4
  (.leaf (cChunk1024
    0x7ab7baf7b757b7577edfb757776dd76eaaaaadaabd75d77776babad55aaaf555
    0x7ffd57f1bc71e38ffaa8b478b8f171e2e3c78f1e3c78f1e3c71c78f1c71c71c7
    0xaad55555545aaaaaaaaaadb6db6adb6db76edfb6b6dadd6b6d6dadb5b6b5d6ba
    0xd75adad5ad6d6b6b5b5aeb5b5badd6dad6d6eb5d6b6b5b5b6b5d6dadd76d6baf))
  (.leaf (cChunk1024
    0x7ed55f1ffa3a3aa37ffaaa2d168b46c71c77fc6e38eff1d8efef1a38f471eaac
    0x7fa3546ffd5545a2d168d8eff8ddfe3c6eff1b8ea351d1e38dbfe3b7aaafffaa
    0xb6f6aebeb5f7df7efdefeff56feaaffbafbfbfbfbfbff7afdfefdfbd5bebbdf5
    0xdef7df5ebb5b76db6b6b55b6db55aeddaaf75f6bdaf55eebdd76bd5bdd75b7dd))
  (.leaf (cChunk1024
    0x377f8f1bbfa371d46a3c7471b7fc76f555d555555e2d1562e3c5c7462f16362e
    0x371b1b5151d18bc68e3a2a3e38f51c718bc71e38e3c78f171c78f1e38e3c71df
    0xe3d475171c71ffffff5b6b6dbd55ff5555feaaabfd5555555556aaaaabfc5a36
    0x2aa2a8e36ff8edfffffeafd5555755f55555d555555555ffff1b1fffffdaad55))
  (.leaf (cChunk1024
    0xad5555b6db6d5aab6db55b5b6db776edb6d56b5b6adb5b555555b6d55756ad55
    0x55d6aaaaaad55aaaaaaaaaaaaaaaaaaaabddbdf1ad154756aaaaaaab55551638
    0xf1f1c7c78d8ea3aa8d8e38e38e38d8b45b555aaa8da35454546ac54546a2a8aa
    0xa3562eaabaaaaa36d5ad5b75f5ad5eaadb5e35aa35f55557aaa8b45a2d1b7f1e))

def boot0EntryBank09 : ChunkTree4 :=
  .node4
  (.leaf (cChunk1024
    0xdab6db6d6eaab6dadbb775ab6dab6ed75b6d56b76b5b5ad56eaededad756add6
    0xaaaeadded56ad6eb6d7afdbadb7777aebbd776ddfbfbd6b7fb557aadeb75b757
    0x7d7575aeebedaedf6baeeaeabdd6d575ffdfabfdebb6f5755adaaabafeadfb6d
    0xfbefdf6b56bad6f5beadabaaaaeaeebd5f7555dfbefdebf6bffedb6b6aad5b56))
  (.leaf (cChunk1024
    0x1aaad6dbefaab5556bdaaaaab5546c6c6a8b5478fef55fd58ffaad7c6af1d5a8
    0xd8d8ab51a8ebac6ad55568eaeafebfffd55555558b46c6d68b4578af6ac71eaa
    0xf55bed7dafb5bd757dd5f757b6bb6eddd6eddaab5b6ab5db75b6db6db75ab6aa
    0xddbb6db6d5b6eb6adab76ed6adb6adaf5adab56eddaaaab6daab5bad56dab7dd))
  (.leaf (cChunk1024
    0xfffa8dba34551c7a8d54558ea2aa2ac6a35c6aa351ea355e2aa2aaebd45562aa
    0xea8aaadaa8aabaf51558aabaa2aab6aa2aba8ea8eaa8d5155516d5dd1c7c558a
    0xc54558b8b8a2b158b57def1b16a2aba8b8baaaaaaaaaad555555556dd6b6aaaa
    0xd55555555555555555557bb7bb1aa2ad45c76ea3aabd555555555555551a8f55))
  (.leaf (cChunk1024
    0xaadabaafadafd6f55b5b5bd6aaaaaeaabff6aeaaeed55edeaafafd5baab5eeaa
    0xc6feaedbfffb5faad51edd6dffffedfbd55157c7c5551afffeabaeabf5faebfd
    0xf6fedd7eeaffefdd5fddb55b8f5b75d5fbbbdf5bd6fff5ff7af5a8d71d7771d6
    0xdd757ff1aff5efbaf15555ddedfec7db755d7fe8b8ffaae2c62f8e2da3f558d7))

def boot0EntryBank10 : ChunkTree4 :=
  .node4
  (.leaf 0x2)
  .zero
  .zero
  .zero

def boot0VtableBank00 : ChunkTree4 :=
  .node4
  (.leaf (cChunk1024
    0x0000000000000000000000000000000000000000000000000000000000000000
    0x0000000000000000000000000000400000000000100000000000000000000000
    0x0000000000000000000000000000000000000000000000000000000000000000
    0x0000000000000000000000000000000000000000000000000000000000000000))
  (.leaf (cChunk1024
    0x0000000000000000000000000000000000000000000000000000000000000000
    0x0000000000000000000000000000000000000000000000000000000000000000
    0x0000000000000000000000402000100804000100000000000001080000000000
    0x0000000000001004004000000000000000000000000000000000000020000000))
  .zero
  .zero

def boot0VtableBank01 : ChunkTree4 := .node4 .zero .zero .zero .zero

def boot0VtableBank02 : ChunkTree4 := .node4 .zero .zero .zero .zero

def boot0VtableBank03 : ChunkTree4 :=
  .node4
  .zero
  (.leaf (cChunk1024
    0x4000002000004000000000000000000000000000000000000000000000000000
    0x0000000000000000000000000000000000000000000000000000000000000000
    0x0000000000000000000000000000000000000000000000000000000000000000
    0x0000000000000000000000000000000000000000000000000000000000000000))
  (.leaf (cChunk1024
    0x0000000000000000000000000000000000000000000000000000000000000000
    0x0000000000000000000010000000000000000000000000000000000000000100
    0x0000000004020100008040000000000040000000000000000000000001000080
    0x0000008000040000000008000000000000080000100000000000000100004040))
  (.leaf 0x200000000000000000)

def boot0VtableBank04 : ChunkTree4 := .node4 .zero .zero .zero .zero

def boot0VtableBank05 : ChunkTree4 := .node4 .zero .zero .zero .zero

def boot0VtableBank06 : ChunkTree4 :=
  .node4
  (.leaf (cChunk1024
    0x0040000800000000100001000008000000010000800000000000000000002000
    0x0000000000000000000000080000008200000000800000000000000800000000
    0x0000000000000000001000000000000000000000000000000000000000000000
    0x0000000000000000000000000000000000000000000000000000000000000000))
  (.leaf (cChunk1024
    0x0000000000000000020000000000000000000000001080100000100000000000
    0x0000000000000000000000000000000000000000000000000000000000000000
    0x0000000000000000400000000000800200000000100001010000001000000000
    0x0000000000000000000000000000000000000000000000000000000000000000))
  (.leaf (cChunk1024
    0x0000000000000000000000000000000000000000000000000000000000000000
    0x0000000000000000000000000000000000000000000000000000000000000000
    0x0000000000000000000000000000000000002000200000000000000410040040
    0x0000000200000000000000800000080000000000000080000000000000000000))
  .zero

def boot0VtableBank07 : ChunkTree4 := .node4 .zero .zero .zero .zero

def boot0VtableBank08 : ChunkTree4 := .node4 .zero .zero .zero .zero

def boot0VtableBank09 : ChunkTree4 :=
  .node4
  .zero
  .zero
  .zero
  (.leaf 0x10000000000000000000000000000000000000000000000000)

def boot0VtableBank10 : ChunkTree4 := .node4 .zero .zero .zero .zero

def getLeaf1 (t : ChunkTree4) (q : Nat) : Nat :=
  match t with
  | .node4 c0 c1 c2 c3 =>
    match (match q with | 0 => c0 | 1 => c1 | 2 => c2 | _ => c3) with
    | .leaf v => v
    | _ => 0
  | .leaf v => v
  | .zero => 0

def getCodeLeaf (leafIdx : Nat) : Nat :=
  let b := match Nat.div leafIdx 4 with
    | 0 => boot0CodeBank00 | 1 => boot0CodeBank01 | 2 => boot0CodeBank02
    | 3 => boot0CodeBank03 | 4 => boot0CodeBank04 | 5 => boot0CodeBank05
    | 6 => boot0CodeBank06 | 7 => boot0CodeBank07 | 8 => boot0CodeBank08
    | 9 => boot0CodeBank09 | 10 => boot0CodeBank10 | _ => .zero
  getLeaf1 b (Nat.mod leafIdx 4)

def getEntryLeaf (leafIdx : Nat) : Nat :=
  let b := match Nat.div leafIdx 4 with
    | 0 => boot0EntryBank00 | 1 => boot0EntryBank01 | 2 => boot0EntryBank02
    | 3 => boot0EntryBank03 | 4 => boot0EntryBank04 | 5 => boot0EntryBank05
    | 6 => boot0EntryBank06 | 7 => boot0EntryBank07 | 8 => boot0EntryBank08
    | 9 => boot0EntryBank09 | 10 => boot0EntryBank10 | _ => .zero
  getLeaf1 b (Nat.mod leafIdx 4)

def getVtableLeaf (leafIdx : Nat) : Nat :=
  let b := match Nat.div leafIdx 4 with
    | 0 => boot0VtableBank00 | 1 => boot0VtableBank01 | 2 => boot0VtableBank02
    | 3 => boot0VtableBank03 | 4 => boot0VtableBank04 | 5 => boot0VtableBank05
    | 6 => boot0VtableBank06 | 7 => boot0VtableBank07 | 8 => boot0VtableBank08
    | 9 => boot0VtableBank09 | 10 => boot0VtableBank10 | _ => .zero
  getLeaf1 b (Nat.mod leafIdx 4)

def shr1024 (x e : Nat) : Nat :=
  let x' :=
    match Nat.div e 256 with
    | 0 => x
    | 1 => Nat.div x cPow256
    | 2 => Nat.div x cPow512
    | _ => Nat.div x pow2_768
  Nat.div x' (Nat.pow 2 (Nat.mod e 256))

def inBoot0CodeOff (off : Nat) : Bool :=
  match Nat.ble off 0x14003 with
  | false => false
  | true => match Nat.beq (Nat.mod off 2) 0 with
    | false => false
    | true =>
      let leaf := getCodeLeaf (Nat.div off 2048)
      Nat.beq (Nat.mod (shr1024 leaf (Nat.mod (Nat.div off 2) 1024)) 2) 1

def inBoot0EntryOff (off : Nat) : Bool :=
  match Nat.ble off 0x14003 with
  | false => false
  | true => match Nat.beq (Nat.mod off 2) 0 with
    | false => false
    | true =>
      let leaf := getEntryLeaf (Nat.div off 2048)
      Nat.beq (Nat.mod (shr1024 leaf (Nat.mod (Nat.div off 2) 1024)) 2) 1

def isVtableJalrOff (off : Nat) : Bool :=
  match Nat.ble off 0x14003 with
  | false => false
  | true => match Nat.beq (Nat.mod off 2) 0 with
    | false => false
    | true =>
      let leaf := getVtableLeaf (Nat.div off 2048)
      Nat.beq (Nat.mod (shr1024 leaf (Nat.mod (Nat.div off 2) 1024)) 2) 1

def isJumpTableOff (off : Nat) : Bool :=
  match Nat.beq off 0x0ae2 with
  | true => true
  | false => match Nat.beq off 0x72ea with
    | true => true
    | false => match Nat.beq off 0xb856 with
      | true => true
      | false => Nat.beq off 0xcc0c

/-- Code-set and valid-entry-set predicates over 32-bit architectural PCs. -/
def inBoot0CodePc (pc : BitVec 32) : Bool :=
  Nat.ble BOOT0_START.toNat pc.toNat && inBoot0CodeOff (pc.toNat - BOOT0_START.toNat)

def inBoot0EntryPc (pc : BitVec 32) : Bool :=
  Nat.ble BOOT0_START.toNat pc.toNat && inBoot0EntryOff (pc.toNat - BOOT0_START.toNat)

def treeGet3 (t : ChunkTree4) (idx : Nat) : Nat :=
  match t with
  | .zero => 0
  | .leaf v => v
  | .node4 a0 a1 a2 a3 =>
    let t1 := match Nat.mod (Nat.div idx 16) 4 with
      | 0 => a0 | 1 => a1 | 2 => a2 | _ => a3
    match t1 with
    | .zero => 0
    | .leaf v => v
    | .node4 b0 b1 b2 b3 =>
      let t2 := match Nat.mod (Nat.div idx 4) 4 with
        | 0 => b0 | 1 => b1 | 2 => b2 | _ => b3
      match t2 with
      | .zero => 0
      | .leaf v => v
      | .node4 c0 c1 c2 c3 =>
        match (match Nat.mod idx 4 with
          | 0 => c0 | 1 => c1 | 2 => c2 | _ => c3) with
        | .leaf v => v
        | _ => 0

def getRomChunk (cIdx : Nat) : Nat :=
  let b := match Nat.div cIdx 64 with
    | 0 => boot0Bank00 | 1 => boot0Bank01 | 2 => boot0Bank02
    | 3 => boot0Bank03 | 4 => boot0Bank04 | 5 => boot0Bank05
    | 6 => boot0Bank06 | 7 => boot0Bank07 | 8 => boot0Bank08
    | 9 => boot0Bank09 | 10 => boot0Bank10 | _ => .zero
  treeGet3 b (Nat.mod cIdx 64)

def rawU32Fast (off : Nat) : Nat :=
  let cIdx := Nat.div off 128
  let bOff := Nat.mod off 128
  match Nat.ble bOff 124 with
  | true => Nat.mod (shr1024 (getRomChunk cIdx) (Nat.mul bOff 8)) 0x100000000
  | false =>
    let lo := Nat.mod (Nat.div (getRomChunk cIdx) cPow1008) 0x10000
    let hi := Nat.mod (getRomChunk (Nat.add cIdx 1)) 0x10000
    Nat.add lo (Nat.mul hi 0x10000)

/-- Pure-GMP 32-bit word reader covering `.rodata` (`boot0Bank10..11`). -/
def rodataU32Fast (off : Nat) : Nat :=
  let cIdx := Nat.div off 128
  let bOff := Nat.mod off 128
  let bank := match Nat.div cIdx 64 with
    | 10 => boot0Bank10 | 11 => boot0Bank11 | _ => .zero
  Nat.mod (shr1024 (treeGet3 bank (Nat.mod cIdx 64)) (Nat.mul bOff 8)) 0x100000000

/-- Exact `.rodata` offsets of all `15` aligned Rust `core::fmt` vtable pointers. -/
def boot0RodataVtablePtrOffs : List Nat :=
  [ 0x14114, 0x14124, 0x14134, 0x14138, 0x1413c
  , 0x14f0c, 0x14f1c, 0x14f2c
  , 0x15338, 0x1533c, 0x15340
  , 0x15d1c, 0x15d20, 0x15d24
  , 0x169f4 ]

end

end LeanQbe.T.Examples.Quartz.Bao1x.Verify.Boot0
