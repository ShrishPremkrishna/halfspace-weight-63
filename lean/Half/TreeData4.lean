import Half.DistanceData
import Half.Tree

/-! # Checked subtrees, part 4 of seven -/

namespace Halfspace.G.Cert
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

def leaf630_191 : Tree := (.cut 1 525000
    (.cut 4 324904
    (.test 1 16646080) (.cut 3 438310
    (.test 1 3800832) (.test 1 3768128))) (.cut 2 452563
    (.cut 4 339842
    (.test 1 7995200) (.test 0 3800896)) (.cut 4 339842
    (.test 1 8257472) (.test 0 3718912))))

theorem leaf630_191_ok : verify (rule630 table630) leaf630_191 [(490000,560000),(419306,466816),(419306,466816),(280090,354780)] 354780 = true := by decide +kernel

def leaf630_192 : Tree := (.cut 0 295122
    (.cut 2 432410
    (.test 1 32767488) (.test 1 32996928)) (.cut 2 438144
    (.cut 5 334472
    (.test 1 12844608) (.cut 0 295122
    (.test 0 25427712) (.test 0 25427776))) (.cut 5 334472
    (.cut 3 409804
    (.test 1 98112) (.test 0 16875328)) (.test 1 25263872))))

theorem leaf630_192_ok : verify (rule630 table630) leaf630_192 [(490000,518000),(409472,466816),(371797,419306),(354780,393496)] 393496 = true := by decide +kernel

def leaf630_193 : Tree := (.cut 2 443878
    (.cut 0 293514
    (.test 0 32603968) (.cut 5 343831
    (.cut 0 275065
    (.test 1 29457984) (.test 0 130624)) (.cut 5 404211
    (.test 0 25296640) (.test 0 29458240)))) (.cut 0 356410
    (.cut 0 285128
    (.test 1 32603968) (.test 1 8421120)) (.test 0 32512)))

theorem leaf630_193_ok : verify (rule630 table630) leaf630_193 [(490000,518000),(409472,466816),(393496,419306),(393496,419306)] 419306 = true := by decide +kernel

def leaf630_194 : Tree := (.cut 2 438144
    (.cut 1 534800
    (.cut 0 309634
    (.test 0 15990592) (.test 0 261952)) (.test 0 261888)) (.cut 1 539000
    (.cut 3 395552
    (.cut 0 309634
    (.test 0 15072768) (.test 0 130880)) (.cut 0 290282
    (.test 0 14810624) (.test 0 130880))) (.cut 3 400302
    (.cut 0 367691
    (.test 0 130816) (.test 0 130880)) (.test 0 114432))))

theorem leaf630_194_ok : verify (rule630 table630) leaf630_194 [(518000,560000),(409472,466816),(371797,419306),(354780,387043)] 387043 = true := by decide +kernel

def leaf630_195 : Tree := (.cut 2 438144
    (.cut 1 534800
    (.cut 0 283032
    (.test 0 15990592) (.test 0 261696)) (.cut 0 267308
    (.test 0 7601152) (.test 0 261632))) (.cut 1 530600
    (.cut 0 267308
    (.test 0 15826240) (.test 1 130624)) (.cut 4 403174
    (.test 0 130560) (.test 0 130816))))

theorem leaf630_195_ok : verify (rule630 table630) leaf630_195 [(518000,560000),(409472,466816),(387043,419306),(387043,419306)] 314480 = true := by decide +kernel

def leaf630_196 : Tree := (.cut 5 366893
    (.cut 1 534800
    (.cut 2 455347
    (.test 0 130880) (.test 0 130880)) (.cut 2 455347
    (.test 0 130816) (.test 0 130880))) (.cut 1 530600
    (.cut 2 455347
    (.test 0 130880) (.test 0 98112)) (.test 0 130816)))

theorem leaf630_196_ok : verify (rule630 table630) leaf630_196 [(518000,560000),(409472,466816),(387043,419306),(387043,419306),(314480,419306)] 419306 = true := by decide +kernel

def leaf630_197 : Tree := (.cut 2 447812
    (.cut 0 320609
    (.test 1 29982528) (.test 0 25263936)) (.cut 3 457314
    (.test 1 25722624) (.test 0 25722688)))

theorem leaf630_197_ok : verify (rule630 table630) leaf630_197 [(490000,518000),(419306,466816),(419306,466816),(354780,377187)] 377187 = true := by decide +kernel

def leaf630_198 : Tree := (.cut 2 447812
    (.cut 0 280866
    (.test 1 32603968) (.cut 5 301931
    (.test 1 25263168) (.test 1 98112))) (.cut 3 443061
    (.cut 1 506800
    (.cut 0 280866
    (.test 0 32538112) (.test 1 12615488)) (.cut 0 263312
    (.test 0 33324864) (.test 1 8421184))) (.cut 4 398698
    (.cut 0 298421
    (.test 1 29392384) (.test 0 16809792)) (.cut 1 506800
    (.test 1 29392640) (.test 1 12615488)))))

theorem leaf630_198_ok : verify (rule630 table630) leaf630_198 [(490000,518000),(419306,466816),(419306,466816),(377187,413039)] 351083 = true := by decide +kernel

def leaf630_199 : Tree := (.cut 5 388257
    (.cut 3 443061
    (.test 1 25263872) (.test 0 16809792)) (.cut 3 447812
    (.test 0 32512) (.test 0 16809792)))

theorem leaf630_199_ok : verify (rule630 table630) leaf630_199 [(490000,518000),(419306,466816),(419306,466816),(377187,413039),(351083,413039)] 413039 = true := by decide +kernel

def leaf630_200 : Tree := (.cut 0 364487
    (.test 1 29392640) (.test 0 29458240))

theorem leaf630_200_ok : verify (rule630 table630) leaf630_200 [(490000,518000),(419306,428808),(419306,428808),(413039,428808)] 428808 = true := by decide +kernel

def leaf630_201 : Tree := (.cut 0 240834
    (.test 0 33062720) (.cut 5 297029
    (.cut 5 257692
    (.cut 2 459214
    (.test 1 33062208) (.test 1 31488320)) (.cut 2 447812
    (.cut 1 512400
    (.test 1 31489024) (.test 0 29391872)) (.cut 1 512400
    (.test 1 31489024) (.test 1 31489344)))) (.test 1 32256)))

theorem leaf630_201_ok : verify (rule630 table630) leaf630_201 [(490000,518000),(428808,466816),(419306,438310),(413039,438310)] 321112 = true := by decide +kernel

def leaf630_202 : Tree := (.cut 2 455414
    (.cut 1 506800
    (.cut 0 259298
    (.test 0 33062720) (.test 1 31489344)) (.cut 0 289803
    (.test 1 31489792) (.test 0 16809536))) (.cut 3 452563
    (.cut 1 512400
    (.test 1 31489792) (.test 0 31489792)) (.cut 1 512400
    (.test 1 32538368) (.test 0 15761152))))

theorem leaf630_202_ok : verify (rule630 table630) leaf630_202 [(490000,518000),(438310,466816),(438310,466816),(413039,428097)] 305056 = true := by decide +kernel

def leaf630_203 : Tree := (.cut 1 504000
    (.cut 0 259298
    (.test 0 33062656) (.test 1 32538432)) (.cut 0 244045
    (.test 0 33062720) (.test 1 32538368)))

theorem leaf630_203_ok : verify (rule630 table630) leaf630_203 [(490000,518000),(438310,449712),(438310,449712),(428097,449712)] 305056 = true := by decide +kernel

def leaf630_204 : Tree := (.cut 1 509600
    (.cut 3 449712
    (.cut 4 438904
    (.test 1 32538368) (.cut 0 274550
    (.test 1 33062656) (.test 1 33062720))) (.cut 4 437131
    (.cut 0 259298
    (.test 1 33062656) (.test 1 33062720)) (.cut 0 244045
    (.test 1 33062784) (.test 1 33062848)))) (.cut 3 449712
    (.test 1 33062656) (.test 1 33062784)))

theorem leaf630_204_ok : verify (rule630 table630) leaf630_204 [(490000,518000),(449712,466816),(438310,466816),(428097,450683)] 305056 = true := by decide +kernel

def leaf630_205 : Tree := (.test 1 1605184)

theorem leaf630_205_ok : verify (rule630 table630) leaf630_205 [(490000,518000),(438310,466816),(438310,466816),(413039,450683),(305056,321112)] 321112 = true := by decide +kernel

def leaf630_206 : Tree := (.cut 5 385334
    (.cut 5 346801
    (.test 1 556800) (.cut 3 457314
    (.test 1 32512) (.test 0 16875328))) (.cut 3 438310
    (.cut 5 415304
    (.test 0 32512) (.test 0 32512)) (.cut 5 415304
    (.test 0 32512) (.test 0 2129664))))

theorem leaf630_206_ok : verify (rule630 table630) leaf630_206 [(490000,518000),(428808,466816),(419306,466816),(413039,450683),(321112,428149)] 428149 = true := by decide +kernel

def leaf630_207 : Tree := (.cut 3 443061
    (.cut 2 447812
    (.test 0 32512) (.test 0 2129664)) (.cut 4 443154
    (.test 0 2129792) .dead))

theorem leaf630_207_ok : verify (rule630 table630) leaf630_207 [(490000,518000),(428808,466816),(419306,466816),(413039,450683),(428149,450683)] 450683 = true := by decide +kernel

def leaf630_208 : Tree := .dead

theorem leaf630_208_ok : verify (rule630 table630) leaf630_208 [(490000,518000),(450683,466816),(450683,466816),(450683,466816)] 466816 = true := by decide +kernel

def leaf630_209 : Tree := (.cut 2 447812
    (.cut 1 534800
    (.cut 4 383462
    (.test 0 13238080) (.test 0 12713792)) (.cut 1 554960
    (.test 0 654848) (.test 0 130880))) (.cut 1 530600
    (.cut 3 457314
    (.test 1 556544) (.test 0 556864)) (.cut 3 443061
    (.test 0 589312) (.test 0 589568))))

theorem leaf630_209_ok : verify (rule630 table630) leaf630_209 [(518000,560000),(419306,466816),(419306,466816),(354780,390632)] 292974 = true := by decide +kernel

def leaf630_210 : Tree := (.cut 5 322271
    (.cut 1 547400
    (.test 1 654848) (.test 0 638528)) (.cut 2 447812
    (.cut 5 356452
    (.test 0 114176) (.test 0 130880)) (.cut 5 376960
    (.test 0 48896) (.test 0 130880))))

theorem leaf630_210_ok : verify (rule630 table630) leaf630_210 [(518000,560000),(419306,466816),(419306,466816),(354780,390632),(292974,390632)] 390632 = true := by decide +kernel

def leaf630_211 : Tree := (.cut 1 534800
    (.cut 0 309488
    (.test 0 8519168) (.test 0 130880)) (.test 0 130816))

theorem leaf630_211_ok : verify (rule630 table630) leaf630_211 [(518000,560000),(419306,428808),(419306,428808),(390632,428808)] 343876 = true := by decide +kernel

def leaf630_212 : Tree := (.test 0 6422400)

theorem leaf630_212_ok : verify (rule630 table630) leaf630_212 [(518000,560000),(428808,466816),(419306,466816),(390632,444409)] 171938 = true := by decide +kernel

def leaf630_213 : Tree := (.cut 4 433654
    (.test 0 16383936) (.test 0 15826880))

theorem leaf630_213_ok : verify (rule630 table630) leaf630_213 [(518000,534800),(428808,466816),(419306,466816),(390632,444409),(171938,199448)] 199448 = true := by decide +kernel

def leaf630_214 : Tree := (.cut 3 438310
    (.cut 5 254468
    (.cut 2 459214
    (.test 0 16351040) (.test 0 15761216)) (.cut 2 459214
    (.test 1 65024) (.test 0 32576))) (.cut 2 452563
    (.cut 5 287480
    (.test 1 8421120) (.test 0 65344)) (.cut 5 254468
    (.test 2 32512) (.test 1 32576))))

theorem leaf630_214_ok : verify (rule630 table630) leaf630_214 [(518000,534800),(428808,466816),(419306,466816),(390632,417520),(199448,309488)] 309488 = true := by decide +kernel

def leaf630_215 : Tree := (.cut 5 243464
    (.test 0 15761152) (.cut 5 263271
    (.test 2 31040) (.test 1 65280)))

theorem leaf630_215_ok : verify (rule630 table630) leaf630_215 [(518000,534800),(428808,466816),(419306,433559),(417520,433559),(199448,309488)] 309488 = true := by decide +kernel

def leaf630_216 : Tree := (.cut 5 287480
    (.cut 5 269874
    (.cut 2 440210
    (.test 0 12615424) (.cut 3 450188
    (.cut 4 430964
    (.cut 5 234661
    (.test 2 12615424) (.test 2 12615424)) (.cut 5 234661
    (.cut 2 458834
    (.test 2 14712576) .dead) (.cut 2 456174
    (.test 2 15761152) (.test 1 7897024)))) (.cut 5 255789
    (.test 1 7896960) (.test 1 7897024)))) (.cut 3 460165
    (.test 1 3702144) .dead)) (.test 1 1605440))

theorem leaf630_216_ok : verify (rule630 table630) leaf630_216 [(518000,534800),(433559,466816),(433559,466816),(417520,444409),(199448,309488)] 309488 = true := by decide +kernel

def leaf630_217 : Tree := (.cut 4 422898
    (.cut 5 281978
    (.cut 3 447812
    (.cut 2 444011
    (.cut 5 237962
    (.test 0 7356224) (.test 0 130816)) (.cut 1 542360
    (.test 1 49024) (.test 0 65408))) (.cut 5 259970
    (.test 0 16256) (.test 0 16256))) (.test 1 114432)) (.cut 3 436073
    (.cut 5 254468
    (.cut 5 237962
    (.test 0 16256) (.test 0 65280)) (.test 1 48896)) (.cut 2 448370
    (.cut 5 281978
    (.test 0 49024) (.test 0 16192)) .dead)))

theorem leaf630_217_ok : verify (rule630 table630) leaf630_217 [(534800,560000),(428808,466816),(419306,466816),(390632,444409),(171938,309488)] 309488 = true := by decide +kernel

def leaf630_218 : Tree := (.cut 3 438310
    (.cut 1 551600
    (.test 1 114432) (.test 0 130880)) (.cut 4 433654
    (.test 1 48896) (.test 0 540480)))

theorem leaf630_218_ok : verify (rule630 table630) leaf630_218 [(518000,560000),(428808,466816),(419306,466816),(390632,444409),(309488,343876)] 343876 = true := by decide +kernel

def leaf630_219 : Tree := (.test 0 114432)

theorem leaf630_219_ok : verify (rule630 table630) leaf630_219 [(518000,560000),(419306,466816),(419306,466816),(390632,444409),(343876,361975)] 361975 = true := by decide +kernel

def leaf630_220 : Tree := (.test 0 114432)

theorem leaf630_220_ok : verify (rule630 table630) leaf630_220 [(518000,560000),(419306,466816),(419306,466816),(390632,444409),(361975,381026)] 381026 = true := by decide +kernel

def leaf630_221 : Tree := (.cut 4 433654
    (.test 0 114432) (.test 0 98112))

theorem leaf630_221_ok : verify (rule630 table630) leaf630_221 [(518000,560000),(419306,466816),(419306,466816),(390632,444409),(381026,401080)] 401080 = true := by decide +kernel

def leaf630_222 : Tree := (.cut 1 530600
    (.test 0 32512) (.test 0 114432))

theorem leaf630_222_ok : verify (rule630 table630) leaf630_222 [(518000,560000),(419306,466816),(419306,466816),(390632,444409),(401080,422189)] 422189 = true := by decide +kernel

def leaf630_223 : Tree := (.cut 4 428276
    (.test 0 48896) (.test 0 3162048))

theorem leaf630_223_ok : verify (rule630 table630) leaf630_223 [(518000,560000),(419306,466816),(419306,466816),(390632,444409),(422189,444409)] 444409 = true := by decide +kernel

def leaf630_224 : Tree := .dead

theorem leaf630_224_ok : verify (rule630 table630) leaf630_224 [(518000,560000),(444409,466816),(444409,466816),(444409,466816)] 466816 = true := by decide +kernel

def leaf630_225 : Tree := (.cut 3 428553
    (.cut 1 539000
    (.test 0 16777152) (.test 0 8388544)) (.cut 1 546000
    (.test 0 8355776) (.test 0 8355776)))

theorem leaf630_225_ok : verify (rule630 table630) leaf630_225 [(490000,560000),(466816,524160),(348042,482227)] 241114 = true := by decide +kernel

def leaf630_226 : Tree := (.cut 4 310554
    (.cut 3 401716
    (.test 1 33521600) (.test 1 33521600)) (.cut 2 492408
    (.cut 0 303321
    (.test 0 33521152) (.cut 3 368170
    (.cut 0 321163
    (.test 1 4095808) (.test 1 3964736)) (.test 1 3964416))) (.cut 0 285478
    (.test 0 33521152) (.cut 3 381588
    (.cut 5 328300
    (.test 1 4095488) (.test 1 4095808)) (.test 1 3702272)))))

theorem leaf630_226_ok : verify (rule630 table630) leaf630_226 [(490000,518000),(466816,518000),(348042,415134),(241114,356848)] 356848 = true := by decide +kernel

def leaf630_227 : Tree := (.cut 4 322128
    (.cut 3 462099
    (.test 1 33324992) (.test 1 33324992)) (.cut 3 448680
    (.cut 2 507763
    (.test 1 3702592) (.test 0 20741952)) (.cut 2 502645
    (.test 1 3964672) (.test 0 20741952))))

theorem leaf630_227_ok : verify (rule630 table630) leaf630_227 [(490000,518000),(466816,518000),(415134,482227),(241114,356848)] 356848 = true := by decide +kernel

def leaf630_228 : Tree := (.test 1 8370432)

theorem leaf630_228_ok : verify (rule630 table630) leaf630_228 [(518000,560000),(466816,524160),(348042,401716),(241114,275834)] 275834 = true := by decide +kernel

def leaf630_229 : Tree := (.cut 4 300138
    (.test 1 8388544) (.cut 1 534800
    (.cut 0 303321
    (.cut 3 390981
    (.test 0 8355328) (.test 0 16023360)) (.cut 4 339835
    (.cut 3 390981
    (.test 1 8322560) (.test 0 7405376)) (.cut 3 390981
    (.test 1 3997184) (.test 0 3211072)))) (.cut 0 267636
    (.test 0 8387904) (.cut 5 312242
    (.cut 3 380246
    (.test 1 4128256) (.test 1 3473216)) (.cut 3 374879
    (.test 1 4128256) (.test 0 3210752))))))

theorem leaf630_229_ok : verify (rule630 table630) leaf630_229 [(518000,560000),(466816,495488),(348042,401716),(275834,356848)] 356848 = true := by decide +kernel

def leaf630_230 : Tree := (.test 1 8338432)

theorem leaf630_230_ok : verify (rule630 table630) leaf630_230 [(518000,560000),(495488,524160),(348042,401716),(275834,292037)] 292037 = true := by decide +kernel

def leaf630_231 : Tree := (.cut 4 324442
    (.cut 0 275776
    (.test 0 16743872) (.test 1 16727616)) (.cut 2 512691
    (.cut 3 374879
    (.cut 0 303321
    (.test 1 4079104) (.test 0 4095808)) (.test 1 3555072)) (.cut 3 380246
    (.cut 0 303321
    (.test 0 4144640) (.test 0 4144960)) (.test 0 3555072))))

theorem leaf630_231_ok : verify (rule630 table630) leaf630_231 [(518000,539000),(495488,524160),(348042,401716),(292037,356848)] 356848 = true := by decide +kernel

def leaf630_232 : Tree := (.cut 4 317961
    (.cut 3 390981
    (.test 1 8355328) (.test 0 7568896)) (.cut 2 512691
    (.cut 3 380246
    (.test 0 4161024) (.test 0 3555072)) (.cut 3 380246
    (.test 0 4144640) (.test 0 3620608))))

theorem leaf630_232_ok : verify (rule630 table630) leaf630_232 [(539000,560000),(495488,524160),(348042,401716),(292037,356848)] 356848 = true := by decide +kernel

def leaf630_233 : Tree := (.cut 4 310554
    (.cut 3 441972
    (.cut 1 551600
    (.test 1 7929728) (.test 0 7929792)) (.cut 1 551600
    (.test 1 8142784) (.test 0 8159168))) (.cut 3 433920
    (.cut 1 551600
    (.test 1 3718912) (.test 0 3718976)) (.cut 1 539000
    (.test 1 3948288) (.test 1 3948480))))

theorem leaf630_233_ok : verify (rule630 table630) leaf630_233 [(518000,560000),(466816,489754),(401716,482227),(241114,356848)] 356848 = true := by decide +kernel

def leaf630_234 : Tree := (.cut 3 466125
    (.test 1 8142272) (.test 0 8142272))

theorem leaf630_234_ok : verify (rule630 table630) leaf630_234 [(518000,560000),(489754,524160),(401716,482227),(241114,264261)] 264261 = true := by decide +kernel

def leaf630_235 : Tree := (.cut 4 282778
    (.cut 3 466125
    (.test 1 8158656) (.test 0 8158656)) (.cut 3 466125
    (.cut 1 534800
    (.cut 3 421039
    (.cut 4 342034
    (.test 1 3702272) (.test 0 3702592)) (.cut 4 334627
    (.test 1 8159168) (.test 0 3964736))) (.cut 2 510398
    (.cut 3 427480
    (.test 1 3686144) (.test 0 3948480)) (.cut 3 414598
    (.cut 4 342034
    (.test 0 3685888) (.test 0 3227456)) (.test 0 3948416)))) (.test 1 3948480)))

theorem leaf630_235_ok : verify (rule630 table630) leaf630_235 [(518000,560000),(489754,524160),(401716,482227),(264261,356848)] 356848 = true := by decide +kernel

def leaf630_236 : Tree := (.cut 2 492408
    (.cut 0 309551
    (.test 1 33455936) (.cut 5 371461
    (.test 1 32576) (.test 0 25198400))) (.cut 0 290204
    (.cut 2 512882
    (.test 0 33521472) (.test 0 31424320)) (.cut 5 328898
    (.test 1 294400) (.test 0 32512))))

theorem leaf630_236_ok : verify (rule630 table630) leaf630_236 [(490000,518000),(466816,518000),(356848,386939),(356848,386939)] 386939 = true := by decide +kernel

def leaf630_237 : Tree := (.cut 2 487290
    (.cut 4 386939
    (.test 1 25198336) (.test 1 25198336)) (.cut 4 386939
    (.cut 0 270857
    (.test 0 32996672) (.cut 5 363723
    (.test 1 32256) (.test 0 25198400))) (.cut 2 502645
    (.test 1 32512) (.test 0 32576))))

theorem leaf630_237_ok : verify (rule630 table630) leaf630_237 [(490000,518000),(466816,518000),(386939,407000),(356848,407000)] 407000 = true := by decide +kernel

def leaf630_238 : Tree := (.cut 3 381924
    (.cut 1 534800
    (.cut 0 305539
    (.test 0 13532672) (.test 0 65344)) (.cut 1 552440
    (.test 1 48896) (.test 0 65344))) (.cut 1 534800
    (.cut 4 386939
    (.test 0 32512) (.test 0 32512)) (.cut 4 381924
    (.cut 0 343732
    (.test 0 65280) (.test 0 65344)) (.cut 0 366300
    (.test 0 48896) (.test 0 65344)))))

theorem leaf630_238_ok : verify (rule630 table630) leaf630_238 [(518000,560000),(466816,489754),(356848,407000),(356848,407000)] 407000 = true := by decide +kernel

def leaf630_239 : Tree := (.cut 1 534800
    (.cut 3 376909
    (.cut 2 510398
    (.test 0 818944) (.test 0 950016)) (.cut 2 510398
    (.test 0 32512) (.test 0 32512))) (.cut 2 506957
    (.cut 3 376909
    (.test 0 409344) (.test 0 16128)) (.cut 3 371894
    (.test 0 999168) (.cut 0 267347
    (.test 0 147200) (.test 0 212736)))))

theorem leaf630_239_ok : verify (rule630 table630) leaf630_239 [(518000,560000),(489754,524160),(356848,407000),(356848,381924)] 381924 = true := by decide +kernel

def leaf630_240 : Tree := (.cut 1 534800
    (.cut 0 366300
    (.test 0 32512) (.test 0 98112)) (.cut 0 366300
    (.test 0 16128) (.test 0 98112)))

theorem leaf630_240_ok : verify (rule630 table630) leaf630_240 [(518000,560000),(489754,524160),(381924,407000),(381924,407000)] 407000 = true := by decide +kernel

def leaf630_241 : Tree := (.cut 2 487290
    (.cut 3 425807
    (.test 1 25198336) (.test 1 25722624)) (.cut 3 422046
    (.cut 0 271397
    (.test 1 25721856) (.test 0 32512)) (.cut 0 348939
    (.test 1 8945408) (.test 0 16809792))))

theorem leaf630_241_ok : verify (rule630 table630) leaf630_241 [(490000,518000),(466816,518000),(407000,444614),(356848,387710)] 387710 = true := by decide +kernel

def leaf630_242 : Tree := (.cut 2 487290
    (.cut 0 271397
    (.cut 3 474704
    (.test 1 25984832) (.test 0 30179136)) (.cut 5 329554
    (.test 1 8945472) (.test 0 556864))) (.cut 3 467182
    (.cut 0 290782
    (.test 1 25722624) (.test 0 556864)) (.cut 0 271397
    (.test 1 25984768) (.test 0 818944))))

theorem leaf630_242_ok : verify (rule630 table630) leaf630_242 [(490000,518000),(466816,518000),(444614,482227),(356848,387710)] 387710 = true := by decide +kernel

def leaf630_243 : Tree := (.cut 0 337636
    (.cut 2 487290
    (.cut 4 408311
    (.test 1 29392704) (.test 1 29392640)) (.cut 1 506800
    (.test 1 12615424) (.test 1 8421120))) (.cut 5 405163
    (.test 0 32512) (.test 0 16809792)))

theorem leaf630_243_ok : verify (rule630 table630) leaf630_243 [(490000,518000),(466816,518000),(407000,422045),(387710,422045)] 422045 = true := by decide +kernel

def leaf630_244 : Tree := (.cut 3 452136
    (.cut 2 483195
    (.cut 0 302242
    (.test 1 29392640) (.test 0 16809536)) (.test 1 12615424)) (.cut 2 483195
    (.cut 0 302242
    (.test 1 29392640) (.test 0 16809792)) (.cut 0 238612
    (.test 1 29392768) (.test 1 12615552))))

theorem leaf630_244_ok : verify (rule630 table630) leaf630_244 [(490000,518000),(466816,507763),(422045,482227),(387710,406228)] 318149 = true := by decide +kernel

def leaf630_245 : Tree := (.cut 2 479919
    (.cut 1 504000
    (.cut 0 254519
    (.test 1 32538432) (.test 1 14712576)) (.cut 0 254519
    (.cut 4 428449
    (.test 1 31489856) (.test 0 31489792)) (.test 1 14712576))) (.cut 4 422894
    (.cut 1 509600
    (.test 1 14712576) (.test 0 12615424)) (.cut 0 238612
    (.test 1 31489792) (.test 1 14712704))))

theorem leaf630_245_ok : verify (rule630 table630) leaf630_245 [(490000,518000),(466816,499574),(422045,441303),(406228,434004)] 318149 = true := by decide +kernel

def leaf630_246 : Tree := (.cut 0 302242
    (.cut 4 417338
    (.cut 2 479919
    (.cut 1 512400
    (.test 1 31489792) (.test 0 29392640)) (.cut 1 509600
    (.test 1 31489792) (.test 0 29392768))) (.cut 1 509600
    (.cut 2 476643
    (.cut 3 458636
    (.test 1 32538368) (.test 1 33062848)) (.cut 3 455747
    (.test 1 33062784) (.test 1 33062848))) (.cut 2 493022
    (.test 1 16285568) .dead))) (.test 1 1605440))

theorem leaf630_246_ok : verify (rule630 table630) leaf630_246 [(490000,518000),(466816,499574),(441303,470191),(406228,434004)] 318149 = true := by decide +kernel

end Halfspace.G.Cert
