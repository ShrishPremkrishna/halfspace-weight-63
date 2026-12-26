import Half.DistanceData
import Half.Tree

/-! # Checked subtrees, part 6 of seven -/

namespace Halfspace.G.Cert
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

def leaf630_310 : Tree := (.cut 0 307415
    (.cut 2 486336
    (.cut 0 292044
    (.test 0 1638336) (.test 0 1637824)) (.test 0 1605504)) (.cut 4 348404
    (.cut 0 278723
    (.test 1 1629696) (.test 0 1113600)) (.cut 4 385294
    (.test 0 65280) (.test 0 65408))))

theorem leaf630_310_ok : verify (rule630 table630) leaf630_310 [(587840,608000),(462975,496348),(397555,422918)] 409887 = true := by decide +kernel

def leaf630_311 : Tree := (.cut 3 458426
    (.cut 0 286921
    (.cut 2 489673
    (.test 0 1900416) (.test 0 1867712)) (.cut 4 348404
    (.cut 4 336107
    (.test 1 1900416) (.test 0 1900352)) (.cut 4 391442
    (.test 0 589696) .dead))) (.cut 0 307415
    (.cut 2 476324
    (.test 0 1859456) (.test 0 1859520)) (.cut 4 368898
    (.test 0 1867648) .dead)))

theorem leaf630_311_ok : verify (rule630 table630) leaf630_311 [(587840,608000),(462975,496348),(422918,482098)] 409887 = true := by decide +kernel

def leaf630_312 : Tree := .dead

theorem leaf630_312_ok : verify (rule630 table630) leaf630_312 [(574400,608000),(462975,496348),(397555,482098),(409887,431460)] 431460 = true := by decide +kernel

def leaf630_313 : Tree := (.cut 0 345168
    (.cut 2 513034
    (.cut 3 414464
    (.cut 0 327910
    (.test 0 3677952) (.test 0 3235648)) (.cut 3 468571
    (.test 0 3940224) (.test 0 3956672))) (.cut 3 414464
    (.cut 0 310651
    (.test 0 3907456) (.test 0 3383040)) (.cut 3 468571
    (.test 0 4038528) (.test 0 4071360)))) (.cut 3 431372
    (.cut 4 379650
    (.test 0 106240) .dead) .dead))

theorem leaf630_313_ok : verify (rule630 table630) leaf630_313 [(574400,591200),(496348,529720),(397555,482098)] 431460 = true := by decide +kernel

def leaf630_314 : Tree := (.cut 0 366741
    (.cut 2 513034
    (.cut 3 414464
    (.cut 0 293393
    (.test 0 1671104) (.test 0 1146752)) (.cut 3 441518
    (.test 0 1605504) (.test 0 1843136))) (.cut 3 431372
    (.cut 0 293393
    (.cut 3 417845
    (.test 0 1810304) (.test 0 1679296)) (.cut 4 344737
    (.test 0 1810304) .dead)) (.cut 3 471953
    (.test 0 1875840) (.test 0 1974208)))) .dead)

theorem leaf630_314_ok : verify (rule630 table630) leaf630_314 [(591200,608000),(496348,529720),(397555,482098)] 431460 = true := by decide +kernel

def leaf630_315 : Tree := (.cut 1 584000
    (.cut 0 345168
    (.test 0 4071360) .dead) (.cut 0 366741
    (.test 0 1974208) .dead))

theorem leaf630_315_ok : verify (rule630 table630) leaf630_315 [(560000,608000),(482098,529720),(482098,503234)] 431460 = true := by decide +kernel

def leaf630_316 : Tree := .dead

theorem leaf630_316_ok : verify (rule630 table630) leaf630_316 [(560000,608000),(462975,529720),(397555,503234),(431460,454168)] 454168 = true := by decide +kernel

def leaf630_317 : Tree := .dead

theorem leaf630_317_ok : verify (rule630 table630) leaf630_317 [(560000,608000),(462975,529720),(397555,503234),(454168,478072)] 478072 = true := by decide +kernel

def leaf630_318 : Tree := .dead

theorem leaf630_318_ok : verify (rule630 table630) leaf630_318 [(560000,608000),(462975,529720),(397555,503234),(478072,503234)] 503234 = true := by decide +kernel

def leaf630_319 : Tree := (.cut 2 501115
    .dead (.cut 0 317832
    (.test 0 2039744) .dead))

theorem leaf630_319_ok : verify (rule630 table630) leaf630_319 [(560000,608000),(434370,529720),(503234,529720)] 529720 = true := by decide +kernel

def leaf630_320 : Tree := (.cut 1 636800
    (.test 0 1048544) (.test 0 1048560))

theorem leaf630_320_ok : verify (rule630 table630) leaf630_320 [(608000,656000)] 315183 = true := by decide +kernel

def leaf630_321 : Tree := (.cut 1 646400
    (.test 0 1048544) (.test 0 1048560))

theorem leaf630_321_ok : verify (rule630 table630) leaf630_321 [(608000,656000),(315183,358408)] 358408 = true := by decide +kernel

def leaf630_322 : Tree := (.cut 1 636800
    (.test 0 1048352) (.test 0 1048560))

theorem leaf630_322_ok : verify (rule630 table630) leaf630_322 [(608000,656000),(358408,423246)] 296272 = true := by decide +kernel

def leaf630_323 : Tree := (.cut 3 334364
    (.cut 1 641600
    (.test 0 1048416) (.test 0 524272)) (.cut 1 622400
    (.cut 2 410278
    (.test 0 524064) (.test 0 1310560)) (.cut 2 410278
    (.test 0 524064) (.test 0 261920))))

theorem leaf630_323_ok : verify (rule630 table630) leaf630_323 [(608000,656000),(358408,423246),(296272,372456)] 372456 = true := by decide +kernel

def leaf630_324 : Tree := (.cut 1 622400
    (.cut 0 317434
    (.test 0 1310560) (.cut 4 380921
    (.cut 4 368224
    (.test 0 261920) (.test 0 261984)) (.test 0 261920))) (.cut 0 296272
    (.cut 1 649280
    (.test 0 262112) (.test 0 262128)) (.cut 4 372456
    (.cut 4 341982
    (.test 0 261664) (.test 0 261984)) (.cut 1 639200
    (.test 0 261920) (.test 0 262128)))))

theorem leaf630_324_ok : verify (rule630 table630) leaf630_324 [(608000,656000),(372456,423246),(372456,423246)] 423246 = true := by decide +kernel

def leaf630_325 : Tree := (.cut 0 303926
    (.test 0 1048320) (.test 0 917312))

theorem leaf630_325_ok : verify (rule630 table630) leaf630_325 [(608000,627200),(423246,450262)] 337696 = true := by decide +kernel

def leaf630_326 : Tree := (.cut 0 315183
    (.test 0 655104) (.cut 4 346701
    (.test 0 130560) (.cut 4 384523
    (.test 0 130816) (.test 0 130880))))

theorem leaf630_326_ok : verify (rule630 table630) leaf630_326 [(608000,627200),(423246,450262),(337696,393979)] 393979 = true := by decide +kernel

def leaf630_327 : Tree := (.cut 3 422120
    (.cut 0 316590
    (.cut 0 300760
    (.test 0 131008) (.test 0 130880)) (.cut 4 390461
    (.test 0 130816) (.test 0 131008))) (.cut 1 615680
    (.cut 0 315183
    (.cut 0 299424
    (.test 0 1703872) (.test 0 1703744)) (.cut 4 423246
    (.test 0 130944) .dead)) (.cut 3 430563
    (.cut 0 365979
    (.test 0 126720) (.test 0 131008)) (.cut 0 337696
    (.test 0 126848) (.test 0 131008)))))

theorem leaf630_327_ok : verify (rule630 table630) leaf630_327 [(608000,627200),(423246,450262),(393979,450262)] 450262 = true := by decide +kernel

def leaf630_328 : Tree := (.cut 1 638720
    (.cut 0 299424
    (.test 0 1048528) (.test 0 917328)) (.test 0 130832))

theorem leaf630_328_ok : verify (rule630 table630) leaf630_328 [(627200,656000),(423246,450262)] 315183 = true := by decide +kernel

def leaf630_329 : Tree := (.cut 3 348952
    (.cut 1 644480
    (.test 0 130560) (.test 0 130896)) (.cut 0 306178
    (.test 0 130832) (.test 0 130864)))

theorem leaf630_329_ok : verify (rule630 table630) leaf630_329 [(627200,656000),(423246,450262),(315183,382722)] 382722 = true := by decide +kernel

def leaf630_330 : Tree := (.cut 3 416492
    (.cut 1 635840
    (.cut 0 333194
    (.test 0 126720) (.test 0 130960)) (.cut 0 291544
    (.test 0 130960) (.cut 4 391502
    (.test 0 130992) .dead))) (.cut 1 635840
    (.cut 0 315183
    (.cut 3 443508
    (.test 0 126848) (.test 0 131024)) (.test 0 130944)) (.cut 3 440131
    (.test 0 130944) (.test 0 131024))))

theorem leaf630_330_ok : verify (rule630 table630) leaf630_330 [(627200,656000),(423246,450262),(382722,450262)] 450262 = true := by decide +kernel

def leaf630_331 : Tree := (.test 0 1048512)

theorem leaf630_331_ok : verify (rule630 table630) leaf630_331 [(608000,632000),(450262,489991)] 279295 = true := by decide +kernel

def leaf630_332 : Tree := (.cut 0 284881
    (.test 0 1048384) (.test 1 982848))

theorem leaf630_332_ok : verify (rule630 table630) leaf630_332 [(608000,632000),(450262,489991),(279295,316534)] 316534 = true := by decide +kernel

def leaf630_333 : Tree := (.cut 2 482045
    (.test 1 982784) (.test 0 982848))

theorem leaf630_333_ok : verify (rule630 table630) leaf630_333 [(608000,632000),(450262,489991),(316534,331430)] 331430 = true := by decide +kernel

def leaf630_334 : Tree := (.cut 3 373137
    (.cut 2 482045
    (.test 0 982784) (.test 0 982848)) (.test 0 65280))

theorem leaf630_334_ok : verify (rule630 table630) leaf630_334 [(608000,632000),(450262,489991),(331430,391012)] 293259 = true := by decide +kernel

def leaf630_335 : Tree := (.cut 4 361686
    (.cut 4 306944
    (.cut 3 379096
    (.test 0 982016) (.test 0 64768)) (.cut 2 466154
    (.cut 3 367179
    (.test 1 916992) (.test 0 130816)) (.cut 4 339789
    (.cut 3 373137
    (.test 1 982528) (.test 0 65024)) (.cut 3 375645
    (.test 1 982784) (.test 0 65344))))) (.cut 0 371461
    (.test 0 65280) (.test 0 65360)))

theorem leaf630_335_ok : verify (rule630 table630) leaf630_335 [(608000,632000),(450262,489991),(331430,391012),(293259,391012)] 391012 = true := by decide +kernel

def leaf630_336 : Tree := (.cut 2 470126
    (.cut 0 294563
    (.test 0 65408) (.cut 4 357684
    (.cut 4 345060
    (.test 0 65024) (.test 0 65344)) (.test 0 65408))) (.cut 1 617600
    (.cut 0 294563
    (.test 0 1114048) (.cut 4 382932
    (.test 0 65408) .dead)) (.cut 3 405908
    (.test 0 61312) (.test 0 61312))))

theorem leaf630_336_ok : verify (rule630 table630) leaf630_336 [(608000,632000),(450262,489991),(391012,420804)] 420804 = true := by decide +kernel

def leaf630_337 : Tree := (.cut 0 372393
    (.cut 1 617600
    (.cut 0 279295
    (.cut 3 456554
    (.test 0 1638272) (.test 0 1900480)) (.cut 4 316534
    (.test 1 1900416) (.test 0 1638272))) (.cut 2 466154
    (.cut 0 279295
    (.test 0 651136) (.test 0 651136)) (.cut 3 443148
    (.test 0 61312) (.test 0 585600)))) .dead)

theorem leaf630_337_ok : verify (rule630 table630) leaf630_337 [(608000,632000),(450262,489991),(420804,465491)] 465491 = true := by decide +kernel

def leaf630_338 : Tree := (.cut 2 470126
    (.cut 0 282076
    (.test 0 552832) (.cut 4 432516
    (.test 0 589696) .dead)) (.cut 1 624800
    (.test 0 819136) (.test 0 815040)))

theorem leaf630_338_ok : verify (rule630 table630) leaf630_338 [(608000,632000),(450262,489991),(465491,489991)] 489991 = true := by decide +kernel

def leaf630_339 : Tree := (.test 0 1048512)

theorem leaf630_339_ok : verify (rule630 table630) leaf630_339 [(608000,632000),(489991,529720)] 272501 = true := by decide +kernel

def leaf630_340 : Tree := (.cut 2 513828
    (.cut 1 627200
    (.test 0 1015552) (.test 0 1015760)) (.test 0 1043968))

theorem leaf630_340_ok : verify (rule630 table630) leaf630_340 [(608000,632000),(489991,529720),(272501,308834)] 308834 = true := by decide +kernel

def leaf630_341 : Tree := (.cut 3 337901
    (.cut 0 304111
    (.cut 2 521774
    (.test 0 1048064) (.test 0 1048384)) (.cut 2 521774
    (.test 1 1044032) (.test 0 1027584))) (.cut 2 509856
    (.cut 0 286126
    (.test 0 1015616) (.cut 4 362426
    (.test 1 1015552) (.test 0 491328))) (.cut 0 286126
    (.test 0 1044224) (.cut 4 333814
    (.test 1 1043968) (.test 0 1048320)))))

theorem leaf630_341_ok : verify (rule630 table630) leaf630_341 [(608000,632000),(489991,529720),(308834,381501)] 381501 = true := by decide +kernel

def leaf630_342 : Tree := (.cut 2 509856
    (.cut 1 617600
    (.cut 0 287398
    (.test 0 1540032) (.test 0 229248)) (.cut 0 307926
    (.test 0 225152) (.test 0 225152))) (.cut 1 617600
    (.cut 0 307926
    (.test 0 237440) (.test 0 245632)) (.cut 0 287398
    (.test 0 233344) (.test 0 257920))))

theorem leaf630_342_ok : verify (rule630 table630) leaf630_342 [(608000,632000),(489991,529720),(381501,410568)] 410568 = true := by decide +kernel

def leaf630_343 : Tree := (.cut 2 513828
    (.cut 3 423648
    (.cut 0 296554
    (.test 0 28544) (.test 0 32640)) (.cut 0 272501
    (.test 0 806784) (.cut 4 417835
    (.test 0 556928) .dead))) (.cut 3 423648
    (.test 0 114560) (.cut 0 386043
    (.test 0 835456) .dead)))

theorem leaf630_343_ok : verify (rule630 table630) leaf630_343 [(608000,632000),(489991,529720),(410568,454168)] 454168 = true := by decide +kernel

def leaf630_344 : Tree := (.cut 2 509856
    (.test 0 819136) (.test 0 802752))

theorem leaf630_344_ok : verify (rule630 table630) leaf630_344 [(608000,632000),(489991,529720),(454168,478072)] 478072 = true := by decide +kernel

def leaf630_345 : Tree := (.cut 2 517801
    (.test 0 933824) (.test 0 933824))

theorem leaf630_345_ok : verify (rule630 table630) leaf630_345 [(608000,632000),(489991,529720),(478072,503234)] 503234 = true := by decide +kernel

def leaf630_346 : Tree := (.cut 0 320906
    (.cut 0 288815
    (.test 0 1048336) (.cut 1 651200
    (.test 0 851456) (.test 0 393040))) (.cut 3 374390
    (.cut 3 342300
    (.cut 0 325185
    (.test 0 851456) (.test 0 327504)) (.cut 0 318232
    (.test 0 65024) (.test 0 327504))) (.cut 3 401132
    (.cut 0 300849
    (.cut 1 651200
    (.test 0 65280) (.test 0 65488)) (.test 0 65424)) (.cut 1 648800
    (.test 0 65408) (.test 0 65488)))))

theorem leaf630_346_ok : verify (rule630 table630) leaf630_346 [(632000,656000),(450262,474099)] 427874 = true := by decide +kernel

def leaf630_347 : Tree := (.test 0 65408)

theorem leaf630_347_ok : verify (rule630 table630) leaf630_347 [(632000,656000),(450262,474099),(427874,450394)] 450394 = true := by decide +kernel

def leaf630_348 : Tree := (.cut 1 651200
    (.test 0 65408) (.test 0 327632))

theorem leaf630_348_ok : verify (rule630 table630) leaf630_348 [(632000,656000),(450262,474099),(450394,474099)] 474099 = true := by decide +kernel

def leaf630_349 : Tree := (.test 0 1048528)

theorem leaf630_349_ok : verify (rule630 table630) leaf630_349 [(632000,656000),(474099,529720)] 258876 = true := by decide +kernel

def leaf630_350 : Tree := (.cut 2 501910
    (.cut 1 646400
    (.test 0 1040384) (.test 0 521552)) (.cut 1 648800
    (.test 0 1045760) (.test 0 521680)))

theorem leaf630_350_ok : verify (rule630 table630) leaf630_350 [(632000,656000),(474099,529720),(258876,293393)] 293393 = true := by decide +kernel

def leaf630_351 : Tree := (.cut 3 314103
    (.cut 0 282693
    (.cut 2 518596
    (.test 0 1047552) (.test 0 1048400)) (.cut 2 518596
    (.test 1 1047552) (.test 0 1031504))) (.cut 2 496347
    (.cut 3 338264
    (.cut 0 321351
    (.test 1 1048064) (.test 0 1048400)) (.test 0 458496)) (.cut 3 333432
    (.cut 2 519708
    (.test 1 1048064) (.test 0 1031680)) (.cut 0 289941
    (.test 0 1043968) (.test 0 1048320)))))

theorem leaf630_351_ok : verify (rule630 table630) leaf630_351 [(632000,656000),(474099,529720),(293393,362426)] 362426 = true := by decide +kernel

def leaf630_352 : Tree := (.cut 3 396943
    (.cut 2 496347
    (.cut 3 379684
    (.test 0 196352) (.cut 0 357249
    (.test 0 65280) .dead)) (.cut 2 513034
    (.cut 0 357249
    (.test 0 491264) .dead) (.cut 0 357249
    (.test 0 524032) .dead))) (.cut 2 501910
    (.cut 2 485223
    (.test 0 65408) (.cut 0 302022
    (.test 0 32640) (.test 0 32656))) (.cut 1 639200
    (.test 0 130944) (.cut 0 409887
    (.test 0 130944) .dead))))

theorem leaf630_352_ok : verify (rule630 table630) leaf630_352 [(632000,656000),(474099,529720),(362426,431460)] 431460 = true := by decide +kernel

def leaf630_353 : Tree := (.cut 2 501910
    (.test 0 65408) (.test 0 65408))

theorem leaf630_353_ok : verify (rule630 table630) leaf630_353 [(632000,656000),(474099,529720),(431460,454168)] 454168 = true := by decide +kernel

def leaf630_354 : Tree := (.cut 2 501910
    (.cut 0 286843
    (.cut 1 651200
    (.test 0 819072) (.test 0 294864)) .dead) (.cut 0 382458
    (.test 0 819072) .dead))

theorem leaf630_354_ok : verify (rule630 table630) leaf630_354 [(632000,656000),(474099,529720),(454168,478072)] 478072 = true := by decide +kernel

def leaf630_355 : Tree := (.cut 2 501910
    (.test 0 819136) (.test 0 933824))

theorem leaf630_355_ok : verify (rule630 table630) leaf630_355 [(632000,656000),(474099,529720),(478072,503234)] 503234 = true := by decide +kernel

def leaf630_356 : Tree := (.cut 2 497937
    .dead (.cut 1 641600
    (.test 0 999360) (.test 0 475088)))

theorem leaf630_356_ok : verify (rule630 table630) leaf630_356 [(608000,656000),(450262,529720),(503234,529720)] 529720 = true := by decide +kernel

def leaf630_357 : Tree := (.cut 0 321385
    (.cut 0 289246
    (.test 0 4186048) (.cut 0 305316
    (.test 0 4169216) (.test 0 4194112))) (.cut 0 321385
    (.cut 0 305316
    (.test 0 4177408) (.test 0 4193856)) (.test 0 4169216)))

theorem leaf630_357_ok : verify (rule630 table630) leaf630_357 [(560000,579200),(529720,555894)] 357094 = true := by decide +kernel

def leaf630_358 : Tree := (.cut 0 357094
    (.cut 3 392803
    (.cut 0 303530
    (.cut 2 550659
    (.test 0 4169216) (.test 0 4185920)) (.cut 0 267820
    (.test 0 4169216) (.test 0 3120640))) (.cut 3 408872
    (.cut 0 285675
    (.test 0 3383168) (.cut 4 342810
    (.test 0 3383168) (.test 0 3383104))) (.cut 3 427620
    (.test 0 3776384) (.test 0 4038592)))) (.cut 3 401730
    (.cut 0 281211
    (.test 0 499456) (.test 0 499456)) .dead))

theorem leaf630_358_ok : verify (rule630 table630) leaf630_358 [(560000,579200),(529720,555894),(357094,446367)] 446367 = true := by decide +kernel

def leaf630_359 : Tree := (.cut 0 306376
    (.cut 1 593600
    (.cut 2 550659
    (.test 0 4169472) (.test 0 4186048)) (.cut 2 550659
    (.test 0 2096896) (.test 0 2097088))) (.cut 3 333409
    (.cut 1 593600
    (.test 0 4185600) (.test 0 2072064)) (.cut 1 593600
    (.test 0 2072320) (.test 0 2072320))))

theorem leaf630_359_ok : verify (rule630 table630) leaf630_359 [(579200,608000),(529720,555894)] 360442 = true := by decide +kernel

def leaf630_360 : Tree := (.cut 1 593600
    (.cut 3 392246
    (.cut 0 313797
    (.test 0 1023744) (.test 0 1023744)) (.cut 0 318037
    (.cut 0 286233
    (.test 0 3907456) (.test 0 3907456)) (.test 0 237440))) (.cut 3 392246
    (.cut 0 333409
    (.test 0 1023744) (.test 0 1023744)) (.cut 0 296834
    (.test 0 1286016) (.test 0 237440))))

theorem leaf630_360_ok : verify (rule630 table630) leaf630_360 [(579200,608000),(529720,555894),(360442,424049)] 424049 = true := by decide +kernel

def leaf630_361 : Tree := (.cut 0 379412
    (.test 0 892800) .dead)

theorem leaf630_361_ok : verify (rule630 table630) leaf630_361 [(579200,608000),(529720,555894),(424049,446367)] 446367 = true := by decide +kernel

def leaf630_362 : Tree := (.cut 0 357094
    (.cut 0 321385
    (.cut 2 567136
    (.cut 0 305316
    (.test 0 4185856) (.test 0 4185920)) (.cut 0 305316
    (.test 0 4185984) (.test 0 4185920))) (.cut 0 303530
    (.test 0 4185600) (.test 0 4185600))) (.cut 3 392803
    (.cut 2 567136
    (.cut 0 353523
    (.test 0 3120896) (.test 0 1023808)) (.test 0 1040256)) (.cut 0 334775
    (.cut 2 567136
    (.cut 3 435654
    (.test 0 3907456) (.test 0 4054976)) (.test 0 4169600)) .dead)))

theorem leaf630_362_ok : verify (rule630 table630) leaf630_362 [(560000,584000),(555894,584000)] 446367 = true := by decide +kernel

def leaf630_363 : Tree := (.cut 0 357094
    (.cut 0 303530
    (.cut 1 603200
    (.test 0 2088704) (.test 0 2097088)) (.cut 3 330312
    (.test 0 2088448) (.test 0 2088704))) (.cut 3 392803
    (.cut 0 353523
    (.test 0 1040128) .dead) (.cut 3 419585
    (.test 0 253824) (.test 0 909184))))

theorem leaf630_363_ok : verify (rule630 table630) leaf630_363 [(584000,608000),(555894,571599)] 446367 = true := by decide +kernel

def leaf630_364 : Tree := (.cut 0 357094
    (.cut 0 303530
    (.cut 1 596000
    (.test 0 2088896) (.test 0 2084800)) (.cut 3 324956
    (.cut 0 308708
    (.test 0 2088512) (.test 0 2088256)) (.test 0 2088768))) (.cut 3 392803
    (.cut 1 598400
    (.test 0 1040256) (.test 0 1040256)) (.cut 3 419585
    (.test 0 253824) (.test 0 909248))))

theorem leaf630_364_ok : verify (rule630 table630) leaf630_364 [(584000,608000),(571599,595156)] 446367 = true := by decide +kernel

def leaf630_365 : Tree := (.cut 0 424049
    (.cut 0 296834
    (.cut 1 627200
    (.test 0 1027840) (.test 0 1048528)) (.cut 3 360442
    (.cut 3 322277
    (.cut 0 306163
    (.test 0 1019392) (.test 0 1019200)) (.cut 0 306376
    (.test 0 1019392) (.test 0 1027840))) (.cut 3 385885
    (.cut 0 328002
    (.test 0 1019648) (.test 0 507712)) (.cut 1 617600
    (.test 0 237440) (.test 0 241536))))) (.test 0 638848))

theorem leaf630_365_ok : verify (rule630 table630) leaf630_365 [(608000,632000),(529720,548042)] 446367 = true := by decide +kernel

def leaf630_366 : Tree := (.cut 0 381644
    (.cut 2 559035
    (.cut 0 305315
    (.cut 1 627200
    (.test 0 1036160) (.test 0 1040336)) (.cut 3 335847
    (.test 0 1019392) (.test 0 1019648))) (.cut 1 617600
    (.cut 0 305315
    (.test 0 2088896) (.cut 3 366378
    (.test 0 2088896) (.test 0 1040192))) (.cut 0 305315
    (.test 0 1036224) (.cut 3 366378
    (.test 0 1036224) (.test 0 511808))))) (.cut 1 617600
    (.test 0 515968) (.test 0 249728)))

theorem leaf630_366_ok : verify (rule630 table630) leaf630_366 [(608000,632000),(548042,575525)] 424049 = true := by decide +kernel

def leaf630_367 : Tree := (.test 0 909184)

theorem leaf630_367_ok : verify (rule630 table630) leaf630_367 [(608000,632000),(548042,575525),(424049,446367)] 446367 = true := by decide +kernel

def leaf630_368 : Tree := (.cut 2 548042
    (.cut 0 379412
    (.cut 0 303530
    (.cut 1 644000
    (.test 0 1027968) (.test 0 495552)) (.cut 3 326295
    (.cut 0 293666
    (.test 0 1018944) (.test 0 1031232)) (.cut 0 284559
    (.test 0 1019712) (.test 0 1032000)))) (.cut 3 419585
    (.test 0 245632) (.test 0 114640))) .dead)

theorem leaf630_368_ok : verify (rule630 table630) leaf630_368 [(632000,656000),(529720,575525)] 446367 = true := by decide +kernel

def leaf630_369 : Tree := .dead

theorem leaf630_369_ok : verify (rule630 table630) leaf630_369 [(608000,656000),(575525,595156)] 446367 = true := by decide +kernel

def leaf630_370 : Tree := (.cut 3 541592
    (.cut 0 324955
    (.cut 3 465412
    (.test 0 3972992) (.cut 3 526356
    (.test 0 4169664) (.test 0 4169664))) .dead) (.cut 0 339239
    (.test 0 4169664) .dead))

theorem leaf630_370_ok : verify (rule630 table630) leaf630_370 [(560000,579200),(529720,579200),(446367,565398)] 565398 = true := by decide +kernel

def leaf630_371 : Tree := (.cut 1 617600
    (.cut 2 555894
    (.cut 1 598400
    (.cut 0 354117
    (.test 0 2072512) .dead) (.cut 0 354117
    (.test 0 2072512) .dead)) (.cut 3 470173
    (.cut 0 282104
    (.test 0 1892288) .dead) (.cut 0 354117
    (.test 0 2088896) .dead))) (.cut 2 562438
    (.cut 3 493979
    (.cut 1 636800
    (.cut 0 296387
    (.test 0 954304) .dead) (.test 0 442304)) (.test 0 921536)) .dead))

theorem leaf630_371_ok : verify (rule630 table630) leaf630_371 [(579200,656000),(529720,595156),(446367,505882)] 505882 = true := by decide +kernel

def leaf630_372 : Tree := (.test 0 2072512)

theorem leaf630_372_ok : verify (rule630 table630) leaf630_372 [(579200,617600),(529720,549351),(505882,549351)] 537128 = true := by decide +kernel

def leaf630_373 : Tree := (.cut 2 563092
    (.test 0 2072512) (.cut 1 590720
    (.test 0 4169664) (.cut 3 516595
    (.test 0 1843136) (.cut 2 569505
    (.cut 1 612224
    (.test 0 2072512) (.test 0 2039744)) (.cut 2 590026
    (.cut 1 596096
    (.test 0 2039744) (.cut 3 531593
    (.cut 1 606848
    (.test 0 2039744) (.test 0 8128)) (.cut 1 606848
    (.cut 2 581818
    (.cut 0 161138
    (.test 0 1974208) .dead) (.cut 0 161138
    (.test 0 8128) .dead)) (.cut 0 161138
    (.test 0 8128) .dead)))) .dead)))))

theorem leaf630_373_ok : verify (rule630 table630) leaf630_373 [(579200,617600),(549351,595156),(505882,541592)] 322277 = true := by decide +kernel

end Halfspace.G.Cert
