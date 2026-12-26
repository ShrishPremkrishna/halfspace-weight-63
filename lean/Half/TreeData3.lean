import Half.DistanceData
import Half.Tree

/-! # Checked subtrees, part 3 of seven -/

namespace Halfspace.G.Cert
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

def leaf630_133 : Tree := (.test 1 66125632)

theorem leaf630_133_ok : verify (rule630 table630) leaf630_133 [(453121,490000),(432376,441596),(422607,441596),(409875,441596),(214998,297889)] 297889 = true := by decide +kernel

def leaf630_134 : Tree := (.cut 5 281311
    (.test 1 66125632) (.test 1 62979136))

theorem leaf630_134_ok : verify (rule630 table630) leaf630_134 [(453121,490000),(441596,478475),(422607,430756),(409875,430756),(214998,297889)] 297889 = true := by decide +kernel

def leaf630_135 : Tree := (.test 1 67108800)

theorem leaf630_135_ok : verify (rule630 table630) leaf630_135 [(453121,490000),(441596,478475),(430756,463350),(409875,452023),(214998,297889)] 148944 = true := by decide +kernel

def leaf630_136 : Tree := (.test 0 33160960)

theorem leaf630_136_ok : verify (rule630 table630) leaf630_136 [(453121,460497),(441596,460497),(430756,460497),(409875,452023),(214998,297889),(148944,244269)] 244269 = true := by decide +kernel

def leaf630_137 : Tree := (.test 1 66977728)

theorem leaf630_137_ok : verify (rule630 table630) leaf630_137 [(460497,490000),(441596,448972),(430756,448972),(409875,448972),(214998,297889),(148944,244269)] 244269 = true := by decide +kernel

def leaf630_138 : Tree := (.cut 5 281311
    (.test 0 33095424) (.test 1 66125120))

theorem leaf630_138_ok : verify (rule630 table630) leaf630_138 [(460497,490000),(448972,478475),(430756,437275),(409875,437275),(214998,297889),(148944,244269)] 244269 = true := by decide +kernel

def leaf630_139 : Tree := (.cut 5 264733
    (.test 1 66649856) (.cut 6 215672
    (.test 1 66125056) (.test 1 66124864)))

theorem leaf630_139_ok : verify (rule630 table630) leaf630_139 [(460497,490000),(448972,478475),(437275,463350),(409875,426734),(214998,297889),(148944,244269)] 244269 = true := by decide +kernel

def leaf630_140 : Tree := (.test 1 62979968)

theorem leaf630_140_ok : verify (rule630 table630) leaf630_140 [(460497,490000),(448972,478475),(437275,463350),(426734,452023),(214998,297889),(148944,168009)] 168009 = true := by decide +kernel

def leaf630_141 : Tree := (.cut 6 218863
    (.test 0 33093504) (.test 1 66642688))

theorem leaf630_141_ok : verify (rule630 table630) leaf630_141 [(460497,490000),(448972,478475),(437275,463350),(426734,452023),(214998,231576),(168009,231576)] 231576 = true := by decide +kernel

def leaf630_142 : Tree := (.cut 1 466398
    (.test 1 134086464) (.cut 2 454873
    (.test 1 66125568) (.cut 5 244839
    (.cut 6 216815
    (.test 1 66649984) (.test 2 66910016)) (.cut 3 447705
    (.cut 5 271364
    (.test 1 66649920) (.test 1 66124800)) (.cut 5 255449
    (.cut 6 204614
    (.test 1 66715584) (.test 2 66908992)) (.cut 6 186311
    (.test 1 65043712) (.cut 5 268181
    (.test 3 66648320) (.test 1 66649344))))))))

theorem leaf630_142_ok : verify (rule630 table630) leaf630_142 [(460497,490000),(448972,478475),(437275,463350),(426734,452023),(231576,297889),(168009,229017)] 229017 = true := by decide +kernel

def leaf630_143 : Tree := (.cut 5 271364
    (.test 3 66648320) (.test 1 66649152))

theorem leaf630_143_ok : verify (rule630 table630) leaf630_143 [(460497,490000),(448972,478475),(437275,463350),(426734,452023),(231576,297889),(229017,244269)] 244269 = true := by decide +kernel

def leaf630_144 : Tree := (.cut 4 426734
    (.cut 1 475248
    (.test 1 132184064) (.test 1 66124096)) (.cut 5 260355
    (.cut 1 482624
    (.test 2 66648064) (.test 1 66910528)) (.cut 1 475248
    (.test 1 66648064) (.test 1 66649408))))

theorem leaf630_144_ok : verify (rule630 table630) leaf630_144 [(453121,490000),(441596,478475),(430756,463350),(409875,452023),(244269,297889),(244269,268100)] 268100 = true := by decide +kernel

def leaf630_145 : Tree := (.cut 4 435164
    (.test 1 66124800) (.test 1 66649152))

theorem leaf630_145_ok : verify (rule630 table630) leaf630_145 [(453121,490000),(441596,478475),(430756,463350),(409875,452023),(268100,297889),(268100,297889)] 297889 = true := by decide +kernel

def leaf630_146 : Tree := (.cut 1 464185
    (.cut 5 256444
    (.test 0 33161024) (.test 1 66714944)) (.cut 2 459959
    (.cut 5 273022
    (.test 1 66649856) (.test 1 66649408)) (.cut 5 239865
    (.test 1 66649984) (.test 1 66649984))))

theorem leaf630_146_ok : verify (rule630 table630) leaf630_146 [(453121,490000),(452023,478475),(452023,463350),(452023,462560),(214998,297889)] 297889 = true := by decide +kernel

def leaf630_147 : Tree := (.cut 2 450816
    (.cut 4 434440
    (.cut 1 471560
    (.test 1 8453632) (.test 1 8453696)) (.cut 1 476170
    (.test 1 8453632) (.test 1 12648000))) (.cut 4 436218
    (.cut 1 466490
    (.cut 3 455201
    (.test 1 8519168) (.test 0 8453632)) (.cut 3 447053
    (.test 1 8453632) (.test 1 65024))) (.cut 1 466490
    (.cut 3 452497
    (.test 1 8519232) (.test 1 12123648)) (.cut 3 452497
    (.test 1 1637888) (.test 1 3735040)))))

theorem leaf630_147_ok : verify (rule630 table630) leaf630_147 [(443901,490000),(432376,478475),(422607,463350),(409875,462560),(297889,323792)] 323792 = true := by decide +kernel

def leaf630_148 : Tree := (.cut 5 297889
    (.cut 4 425680
    (.cut 5 246082
    (.test 1 66649920) (.test 1 66125568)) (.cut 4 440432
    (.cut 1 471345
    (.test 1 66125568) (.test 1 66649984)) (.cut 5 225359
    (.cut 1 484670
    (.test 1 66617216) .dead) (.cut 5 283383
    (.test 1 66649984) (.test 1 33095616))))) (.cut 4 452023
    (.test 1 3735040) .dead))

theorem leaf630_148_ok : verify (rule630 table630) leaf630_148 [(463350,490000),(463350,478475),(463350,473536),(409875,462560),(194275,323792)] 323792 = true := by decide +kernel

def leaf630_149 : Tree := (.cut 5 297889
    (.cut 3 437886
    (.cut 5 256443
    (.test 0 33095424) (.test 1 66125120)) (.cut 4 425680
    (.cut 5 235721
    (.test 1 66125632) (.cut 5 279239
    (.test 1 66125568) (.test 1 32571200))) (.cut 3 452146
    (.test 1 66649984) (.test 1 66649984)))) (.cut 4 446754
    (.test 1 1637888) .dead))

theorem leaf630_149_ok : verify (rule630 table630) leaf630_149 [(478475,490000),(478475,490000),(422607,473536),(409875,462560),(194275,323792)] 323792 = true := by decide +kernel

def leaf630_150 : Tree := (.cut 2 478475
    (.test 0 25231104) (.test 0 29425472))

theorem leaf630_150_ok : verify (rule630 table630) leaf630_150 [(443901,490000),(432376,490000),(409875,422607),(409875,422607),(323792,393176)] 393176 = true := by decide +kernel

def leaf630_151 : Tree := (.cut 5 365422
    (.cut 4 432650
    (.cut 1 480780
    (.test 1 25231168) (.test 0 25231168)) (.cut 1 480780
    (.test 1 25231104) (.test 0 25231168))) (.cut 1 466950
    (.test 0 29490944) (.cut 4 441761
    (.test 0 16842496) (.test 0 16842560))))

theorem leaf630_151_ok : verify (rule630 table630) leaf630_151 [(443901,490000),(432376,455426),(422607,455426),(409875,455426),(323792,393176)] 393176 = true := by decide +kernel

def leaf630_152 : Tree := (.cut 5 358484
    (.cut 3 448072
    (.cut 0 286787
    (.test 1 33619712) (.test 0 16842304)) (.cut 4 446754
    (.test 1 589568) (.test 0 1638144))) (.cut 4 436218
    (.cut 3 448072
    (.test 0 16842496) (.test 0 16842496)) (.cut 3 462341
    (.test 0 16842496) (.test 0 16842560))))

theorem leaf630_152_ok : verify (rule630 table630) leaf630_152 [(455426,490000),(455426,490000),(422607,473536),(409875,462560),(323792,393176)] 393176 = true := by decide +kernel

def leaf630_153 : Tree := (.cut 2 472713
    (.test 0 29425472) (.test 0 16842560))

theorem leaf630_153_ok : verify (rule630 table630) leaf630_153 [(443901,490000),(432376,490000),(409875,422607),(409875,422607),(393176,422607)] 422607 = true := by decide +kernel

def leaf630_154 : Tree := (.cut 4 432650
    (.cut 1 466950
    (.test 0 29490944) (.cut 3 442298
    (.test 0 16842496) (.test 0 16842496))) (.cut 1 462341
    (.cut 3 446316
    (.test 0 29491008) (.test 0 25231104)) (.cut 3 444038
    (.test 0 16842496) (.cut 1 478936
    (.test 0 16842496) (.test 0 16842560)))))

theorem leaf630_154_ok : verify (rule630 table630) leaf630_154 [(443901,490000),(432376,455426),(422607,455426),(409875,455426),(393176,420930)] 384690 = true := by decide +kernel

def leaf630_155 : Tree := (.cut 3 442298
    (.cut 1 466950
    (.cut 4 435888
    (.test 0 25296640) (.test 0 31588160)) (.cut 1 476170
    (.test 0 18939648) (.test 0 18939648))) (.cut 1 462341
    (.cut 4 445077
    (.cut 5 433004
    (.test 0 27328256) (.test 0 31588160)) (.test 0 31522560)) (.cut 4 441628
    (.cut 1 476170
    (.test 0 23133952) (.test 0 18939648)) (.cut 1 470639
    (.cut 5 443132
    (.test 0 23133952) (.test 0 31522624)) (.test 0 2162432)))))

theorem leaf630_155_ok : verify (rule630 table630) leaf630_155 [(443901,490000),(432376,455426),(422607,455426),(420930,455426),(420930,448683)] 384690 = true := by decide +kernel

def leaf630_156 : Tree := (.cut 5 419001
    (.cut 3 442979
    (.cut 1 472713
    (.test 0 16842496) (.test 0 16842496)) (.cut 2 462341
    (.cut 1 476170
    (.test 0 16842496) (.test 0 16842560)) (.cut 3 464369
    (.test 0 65280) (.test 0 16842560)))) (.cut 3 442979
    (.cut 1 472713
    (.test 0 16842496) (.test 0 16842496)) (.cut 1 469256
    (.cut 3 461373
    (.test 0 18939648) (.test 0 23134016)) (.cut 2 472713
    (.test 0 2162432) (.test 0 18939840)))))

theorem leaf630_156_ok : verify (rule630 table630) leaf630_156 [(455426,490000),(455426,490000),(422607,473536),(409875,436218),(393176,436218)] 384690 = true := by decide +kernel

def leaf630_157 : Tree := (.cut 5 409828
    (.cut 3 458609
    (.test 0 16842496) (.test 0 16842560)) (.cut 5 429256
    (.cut 1 469256
    (.cut 3 452737
    (.cut 5 425370
    (.test 0 18939648) (.test 0 31522560)) (.cut 4 457292
    (.test 0 18939648) .dead)) (.cut 3 454877
    (.cut 2 483085
    (.test 0 2162432) .dead) (.test 0 3211136))) (.cut 3 451145
    (.cut 1 469256
    (.cut 5 442855
    (.test 0 23133952) .dead) (.cut 2 479628
    (.test 0 2162432) .dead)) (.cut 1 465798
    (.cut 4 457292
    (.test 0 7405312) .dead) .dead))))

theorem leaf630_157_ok : verify (rule630 table630) leaf630_157 [(455426,490000),(455426,490000),(436218,473536),(436218,462560),(393176,448683)] 384690 = true := by decide +kernel

def leaf630_158 : Tree := .dead

theorem leaf630_158_ok : verify (rule630 table630) leaf630_158 [(443901,490000),(432376,490000),(422607,473536),(409875,462560),(393176,448683),(384690,404937)] 404937 = true := by decide +kernel

def leaf630_159 : Tree := .dead

theorem leaf630_159_ok : verify (rule630 table630) leaf630_159 [(443901,490000),(432376,490000),(422607,473536),(409875,462560),(393176,448683),(404937,426249)] 426249 = true := by decide +kernel

def leaf630_160 : Tree := .dead

theorem leaf630_160_ok : verify (rule630 table630) leaf630_160 [(443901,490000),(432376,490000),(422607,473536),(409875,462560),(393176,448683),(426249,448683)] 448683 = true := by decide +kernel

def leaf630_161 : Tree := .dead

theorem leaf630_161_ok : verify (rule630 table630) leaf630_161 [(448683,490000),(448683,490000),(448683,473536),(448683,462560),(448683,462560)] 462560 = true := by decide +kernel

def leaf630_162 : Tree := (.cut 4 392314
    (.cut 0 372698
    (.test 1 65280) (.test 0 16842560)) (.cut 4 420412
    (.cut 0 294288
    (.cut 4 411983
    (.test 1 62979840) (.test 1 66125632)) (.cut 5 395187
    (.test 1 65280) (.test 0 21036864))) .dead))

theorem leaf630_162_ok : verify (rule630 table630) leaf630_162 [(473536,490000),(473536,490000),(473536,490000),(374752,462560)] 462560 = true := by decide +kernel

def leaf630_163 : Tree := .dead

theorem leaf630_163_ok : verify (rule630 table630) leaf630_163 [(462560,490000),(462560,490000),(462560,490000),(462560,490000)] 490000 = true := by decide +kernel

def leaf630_164 : Tree := (.cut 1 532000
    (.cut 1 506800
    (.cut 0 224000
    (.cut 1 500080
    (.test 1 33554368) (.test 1 33554400)) (.test 1 33554368)) (.cut 0 238000
    (.cut 1 514360
    (.test 1 33554400) (.test 0 16777184)) (.test 1 16777184))) (.cut 1 554400
    (.test 0 8388576) (.test 0 8388576)))

theorem leaf630_164_ok : verify (rule630 table630) leaf630_164 [(490000,560000)] 280000 = true := by decide +kernel

def leaf630_165 : Tree := (.cut 1 518000
    (.cut 0 268800
    (.cut 1 506800
    (.test 1 33554368) (.test 1 33554400)) (.cut 3 315840
    (.cut 2 324800
    (.test 1 16777152) (.test 1 16777152)) (.test 1 8388416))) (.cut 0 319200
    (.cut 0 271320
    (.cut 1 543200
    (.test 0 16777184) (.test 0 8388576)) (.cut 1 551600
    (.test 1 8388576) (.test 0 8388576))) (.cut 1 530600
    (.test 1 8388576) (.test 1 8388192))))

theorem leaf630_165_ok : verify (rule630 table630) leaf630_165 [(490000,560000),(280000,336000)] 336000 = true := by decide +kernel

def leaf630_166 : Tree := (.cut 1 506800
    (.cut 0 275128
    (.cut 2 358400
    (.test 1 33553984) (.test 1 33554240)) (.test 1 16777024)) (.cut 0 275128
    (.cut 1 516880
    (.test 0 33553920) (.test 0 16776768)) (.cut 2 367360
    (.test 1 16777056) (.test 1 16777024))))

theorem leaf630_166_ok : verify (rule630 table630) leaf630_166 [(490000,532000),(336000,380800)] 323680 = true := by decide +kernel

def leaf630_167 : Tree := (.cut 1 506800
    (.cut 3 352240
    (.test 1 33554240) (.test 1 33554368)) (.cut 2 353920
    (.test 0 16777056) (.test 0 16776704)))

theorem leaf630_167_ok : verify (rule630 table630) leaf630_167 [(490000,532000),(336000,380800),(323680,380800)] 304640 = true := by decide +kernel

def leaf630_168 : Tree := (.cut 1 519400
    (.test 1 16777024) (.test 0 16777056))

theorem leaf630_168_ok : verify (rule630 table630) leaf630_168 [(490000,532000),(336000,380800),(323680,380800),(304640,319872)] 319872 = true := by decide +kernel

def leaf630_169 : Tree := (.cut 1 506800
    (.cut 4 368614
    (.test 1 31457088) (.test 0 31457216)) (.cut 4 368614
    (.test 0 10485600) (.test 0 14680032)))

theorem leaf630_169_ok : verify (rule630 table630) leaf630_169 [(490000,532000),(336000,380800),(323680,380800),(319872,380800)] 285600 = true := by decide +kernel

def leaf630_170 : Tree := (.cut 5 304640
    (.test 1 10484800) (.cut 1 498400
    (.cut 5 365568
    (.test 1 2096704) (.test 0 31457216)) (.cut 4 344243
    (.cut 0 275394
    (.test 0 4193600) (.cut 6 330473
    (.test 1 4193600) (.test 0 2096960))) (.cut 1 508480
    (.cut 5 365568
    (.test 1 1015616) (.test 0 31424448)) (.cut 5 350336
    (.test 0 1048064) (.test 0 5242688))))))

theorem leaf630_170_ok : verify (rule630 table630) leaf630_170 [(490000,532000),(336000,380800),(323680,380800),(319872,380800),(285600,380800)] 380800 = true := by decide +kernel

def leaf630_171 : Tree := (.cut 0 304640
    (.cut 2 371840
    (.test 0 8388448) (.test 0 8388448)) (.cut 0 304640
    (.cut 3 357952
    (.test 0 8388448) (.test 0 8388448)) (.cut 3 335104
    (.test 0 8388448) (.cut 0 285600
    (.test 0 2096480) (.test 0 2096992)))))

theorem leaf630_171_ok : verify (rule630 table630) leaf630_171 [(532000,560000),(336000,380800)] 380800 = true := by decide +kernel

def leaf630_172 : Tree := (.cut 0 266259
    (.cut 1 515200
    (.test 1 33554240) (.test 0 16777152)) (.cut 1 519400
    (.test 1 16776960) (.test 0 16777024)))

theorem leaf630_172_ok : verify (rule630 table630) leaf630_172 [(490000,532000),(380800,409472)] 313246 = true := by decide +kernel

def leaf630_173 : Tree := (.cut 0 294820
    (.cut 1 506800
    (.test 1 33554240) (.cut 3 346413
    (.test 0 16776704) (.test 0 16252736))) (.cut 4 324302
    (.cut 1 511000
    (.test 1 16777024) (.test 1 16777024)) (.cut 0 276394
    (.cut 1 511000
    (.test 0 33029440) (.test 0 16777024)) (.cut 5 304033
    (.test 1 9960768) (.cut 1 506800
    (.cut 5 336279
    (.test 1 1539584) (.test 1 1539904)) (.cut 5 329830
    (.test 1 1572416) (.test 0 1572672)))))))

theorem leaf630_173_ok : verify (rule630 table630) leaf630_173 [(490000,532000),(380800,409472),(313246,368525)] 368525 = true := by decide +kernel

def leaf630_174 : Tree := (.cut 0 294820
    (.cut 1 554400
    (.test 0 8388416) (.test 0 8388576)) (.cut 0 294820
    (.cut 3 353784
    (.test 0 8388448) (.test 0 7864160)) (.cut 4 324302
    (.cut 3 353784
    (.test 1 8387936) (.test 0 7863616)) (.cut 0 294820
    (.test 0 1571872) (.test 0 1572704)))))

theorem leaf630_174_ok : verify (rule630 table630) leaf630_174 [(532000,560000),(380800,409472)] 368525 = true := by decide +kernel

def leaf630_175 : Tree := (.cut 0 295843
    (.cut 1 523600
    (.test 0 16252672) (.test 0 16252864)) (.cut 1 506800
    (.cut 0 295843
    (.test 0 33029888) (.test 1 7831360)) (.cut 0 278441
    (.test 0 16252736) (.cut 5 334129
    (.test 1 7864128) (.test 0 3669824)))))

theorem leaf630_175_ok : verify (rule630 table630) leaf630_175 [(490000,532000),(380800,409472),(368525,409472)] 348051 = true := by decide +kernel

def leaf630_176 : Tree := (.cut 0 327578
    (.cut 1 498400
    (.test 1 33029952) (.cut 1 508480
    (.cut 4 372619
    (.test 1 13073920) (.test 0 32997184)) (.cut 4 366477
    (.cut 3 401283
    (.test 0 13106688) (.test 0 14155584)) (.cut 4 396574
    (.test 0 15203840) (.test 0 16252736))))) (.cut 4 378762
    (.cut 1 523600
    (.test 0 8912640) (.test 0 13107040)) (.cut 5 384904
    (.test 0 8912640) (.test 0 8912704))))

theorem leaf630_176_ok : verify (rule630 table630) leaf630_176 [(490000,532000),(380800,409472),(368525,409472),(348051,409472)] 409472 = true := by decide +kernel

def leaf630_177 : Tree := (.cut 0 348051
    (.cut 0 295843
    (.test 0 7864128) (.test 0 7864160)) (.cut 4 397188
    (.test 0 524032) (.test 0 524096)))

theorem leaf630_177_ok : verify (rule630 table630) leaf630_177 [(532000,560000),(380800,409472),(368525,409472)] 409472 = true := by decide +kernel

def leaf630_178 : Tree := (.cut 1 525000
    (.cut 2 466816
    (.test 0 16776960) (.test 0 16777152)) (.cut 2 489754
    (.test 0 8388352) (.test 0 8388544)))

theorem leaf630_178_ok : verify (rule630 table630) leaf630_178 [(490000,560000),(409472,524160)] 262080 = true := by decide +kernel

def leaf630_179 : Tree := (.cut 2 501222
    (.cut 1 532000
    (.cut 2 446172
    (.cut 1 523600
    (.test 1 16776960) (.test 1 16777152)) (.cut 2 484707
    (.test 1 16776448) (.test 0 16744384))) (.cut 2 446172
    (.cut 3 304013
    (.test 1 8387840) (.test 1 8388544)) (.cut 2 490212
    (.test 1 8387840) (.test 0 8355776)))) (.cut 1 542367
    (.test 0 16744384) (.test 1 8388544)))

theorem leaf630_179_ok : verify (rule630 table630) leaf630_179 [(490000,560000),(409472,524160),(262080,314496)] 314496 = true := by decide +kernel

def leaf630_180 : Tree := (.cut 0 295836
    (.cut 2 438144
    (.test 1 16776960) (.test 1 16777152)) (.cut 1 511000
    (.cut 2 420941
    (.cut 0 330640
    (.test 1 8093632) (.test 1 4161472)) (.cut 2 457641
    (.test 1 8355648) (.test 0 8290048))) (.cut 2 432410
    (.test 1 4193792) (.test 1 8388416))))

theorem leaf630_180_ok : verify (rule630 table630) leaf630_180 [(490000,532000),(409472,466816),(314496,348042)] 348042 = true := by decide +kernel

def leaf630_181 : Tree := (.cut 2 449613
    (.cut 0 313238
    (.cut 2 429542
    (.test 0 8388096) (.test 0 8388096)) (.cut 0 330640
    (.test 1 4194112) (.test 0 4194048))) (.cut 0 330640
    (.test 0 8388352) (.test 1 4063040)))

theorem leaf630_181_ok : verify (rule630 table630) leaf630_181 [(532000,560000),(409472,466816),(314496,348042)] 348042 = true := by decide +kernel

def leaf630_182 : Tree := (.cut 2 496563
    (.test 1 16744256) (.test 0 25132992))

theorem leaf630_182_ok : verify (rule630 table630) leaf630_182 [(490000,504000),(466816,504000),(314496,348042)] 348042 = true := by decide +kernel

def leaf630_183 : Tree := (.cut 2 478285
    (.test 1 8322816) (.cut 0 313238
    (.test 0 16744192) (.cut 0 295836
    (.test 0 8355648) (.cut 2 501222
    (.cut 0 313238
    (.test 0 4095488) (.test 1 4095808)) (.cut 0 278434
    (.test 1 4161024) (.test 1 4161344))))))

theorem leaf630_183_ok : verify (rule630 table630) leaf630_183 [(504000,532000),(466816,524160),(314496,348042)] 348042 = true := by decide +kernel

def leaf630_184 : Tree := (.cut 2 489754
    (.cut 0 313238
    (.test 0 8388416) (.cut 0 313238
    (.test 0 4128256) (.test 1 4128576))) (.cut 0 295836
    (.test 0 8388416) (.cut 2 510398
    (.cut 0 313238
    (.test 1 4161024) (.test 0 4161024)) (.cut 0 278434
    (.test 0 8387904) (.test 1 4144640)))))

theorem leaf630_184_ok : verify (rule630 table630) leaf630_184 [(532000,560000),(466816,524160),(314496,348042)] 348042 = true := by decide +kernel

def leaf630_185 : Tree := (.cut 0 353207
    (.cut 0 300226
    (.cut 2 455347
    (.test 1 33554240) (.test 0 33521472)) (.cut 2 438144
    (.cut 0 300226
    (.test 1 33553920) (.test 1 4194112)) (.cut 0 335547
    (.test 1 8388416) (.test 0 4193792)))) (.cut 2 438144
    (.cut 0 297438
    (.test 1 31457088) (.test 1 2096960)) (.cut 0 334617
    (.test 1 31457088) (.test 0 130880))))

theorem leaf630_185_ok : verify (rule630 table630) leaf630_185 [(490000,518000),(409472,466816),(348042,371797)] 371797 = true := by decide +kernel

def leaf630_186 : Tree := (.cut 0 316027
    (.cut 0 284424
    (.cut 2 443878
    (.test 0 8388352) (.test 0 8388416)) (.test 1 8388352)) (.cut 2 438144
    (.cut 1 530600
    (.cut 4 360643
    (.test 1 2096896) (.test 0 5504832)) (.cut 4 349489
    (.test 0 4194112) (.test 0 1310528))) (.cut 1 534800
    (.cut 4 349489
    (.test 1 4063040) (.test 1 1703680)) (.cut 4 343912
    (.test 1 4062976) (.cut 0 316027
    (.test 0 1965568) (.test 0 1703744))))))

theorem leaf630_186_ok : verify (rule630 table630) leaf630_186 [(518000,560000),(409472,466816),(348042,371797)] 371797 = true := by decide +kernel

def leaf630_187 : Tree := (.cut 1 539000
    (.test 0 16777152) (.test 0 8388544))

theorem leaf630_187_ok : verify (rule630 table630) leaf630_187 [(490000,560000),(409472,466816),(371797,466816)] 233408 = true := by decide +kernel

def leaf630_188 : Tree := (.cut 1 525000
    (.cut 3 438310
    (.test 1 16776640) (.test 0 16613312)) (.cut 3 419306
    (.cut 2 449613
    (.test 0 8386944) (.test 0 8388544)) (.test 0 8256896)))

theorem leaf630_188_ok : verify (rule630 table630) leaf630_188 [(490000,560000),(409472,466816),(371797,466816),(233408,280090)] 280090 = true := by decide +kernel

def leaf630_189 : Tree := (.cut 2 438144
    (.cut 4 332373
    (.cut 4 321916
    (.test 1 16777152) (.test 1 8388416)) (.cut 0 301563
    (.test 1 32767808) (.test 0 3407360))) (.cut 4 339842
    (.test 1 16613120) (.cut 3 409804
    (.test 1 11632448) (.test 0 28409664))))

theorem leaf630_189_ok : verify (rule630 table630) leaf630_189 [(490000,518000),(409472,466816),(371797,419306),(280090,354780)] 354780 = true := by decide +kernel

def leaf630_190 : Tree := (.cut 2 438144
    (.cut 4 324904
    (.cut 1 551600
    (.test 1 8388096) (.test 0 8388544)) (.cut 1 547400
    (.test 0 3407616) (.test 0 3407680))) (.cut 4 324904
    (.cut 1 547400
    (.test 1 8257344) (.test 0 7994880)) (.cut 1 534800
    (.test 1 3276608) (.cut 3 409804
    (.test 0 3276544) (.test 0 3800896)))))

theorem leaf630_190_ok : verify (rule630 table630) leaf630_190 [(518000,560000),(409472,466816),(371797,419306),(280090,354780)] 354780 = true := by decide +kernel

end Halfspace.G.Cert
