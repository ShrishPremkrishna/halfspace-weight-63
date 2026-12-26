import Half.DistanceData
import Half.Tree

/-! # Checked subtrees, part 7 of seven -/

namespace Halfspace.G.Cert
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

def leaf630_374 : Tree := (.cut 3 560637
    (.test 0 4169664) (.test 0 4169664))

theorem leaf630_374_ok : verify (rule630 table630) leaf630_374 [(579200,594560),(549351,567673),(541592,565398)] 322277 = true := by decide +kernel

def leaf630_375 : Tree := (.cut 1 608384
    (.cut 2 564009
    (.test 0 2056128) (.test 0 2039744)) (.cut 2 558512
    (.test 0 925632) (.cut 3 551114
    (.test 0 8128) (.test 0 8128))))

theorem leaf630_375_ok : verify (rule630 table630) leaf630_375 [(594560,617600),(549351,567673),(541592,553495)] 161138 = true := by decide +kernel

def leaf630_376 : Tree := (.cut 2 562002
    (.test 0 2056128) (.cut 0 80569
    (.cut 3 560637
    (.test 0 532416) (.cut 1 601933
    (.test 0 532416) (.test 0 73664))) (.test 0 1073088)))

theorem leaf630_376_ok : verify (rule630 table630) leaf630_376 [(594560,603776),(553495,567673),(553495,565398)] 161138 = true := by decide +kernel

def leaf630_377 : Tree := (.cut 2 562002
    (.cut 1 609306
    (.cut 3 559450
    (.test 0 925632) (.test 0 8128)) (.cut 1 615941
    (.test 0 8128) (.test 0 8128))) (.cut 1 607923
    (.cut 3 560637
    (.cut 3 559209
    (.test 0 8128) (.test 0 8128)) (.cut 0 96683
    (.test 0 8128) .dead)) (.cut 3 560637
    (.test 0 8128) (.test 0 8128))))

theorem leaf630_377_ok : verify (rule630 table630) leaf630_377 [(603776,617600),(553495,567673),(553495,565398)] 161138 = true := by decide +kernel

def leaf630_378 : Tree := .dead

theorem leaf630_378_ok : verify (rule630 table630) leaf630_378 [(594560,617600),(549351,567673),(541592,565398),(161138,322277)] 322277 = true := by decide +kernel

def leaf630_379 : Tree := (.cut 3 560637
    (.test 0 4153280) (.test 0 2039744))

theorem leaf630_379_ok : verify (rule630 table630) leaf630_379 [(579200,591488),(567673,572436),(541592,565398)] 161138 = true := by decide +kernel

def leaf630_380 : Tree := (.test 0 1974208)

theorem leaf630_380_ok : verify (rule630 table630) leaf630_380 [(579200,591488),(572436,591488),(541592,546353)] 161138 = true := by decide +kernel

def leaf630_381 : Tree := (.test 0 2039744)

theorem leaf630_381_ok : verify (rule630 table630) leaf630_381 [(579200,581658),(572436,581658),(546353,565398)] 161138 = true := by decide +kernel

def leaf630_382 : Tree := (.test 0 2039744)

theorem leaf630_382_ok : verify (rule630 table630) leaf630_382 [(581658,591488),(572436,581962),(546353,555876)] 161138 = true := by decide +kernel

def leaf630_383 : Tree := (.test 0 2039744)

theorem leaf630_383_ok : verify (rule630 table630) leaf630_383 [(581658,583624),(572436,581962),(555876,565398)] 80569 = true := by decide +kernel

def leaf630_384 : Tree := (.cut 2 574341
    (.test 0 2039744) (.cut 3 562541
    (.cut 1 586770
    (.test 0 2039744) (.cut 2 578914
    (.cut 3 561208
    (.test 0 925632) (.test 0 794560)) (.cut 3 560542
    (.test 0 8128) (.test 0 8128)))) (.cut 1 588342
    (.cut 2 578914
    (.cut 1 587398
    (.test 0 925632) (.test 0 794560)) (.cut 1 586927
    (.test 0 270272) (.test 0 335808))) (.cut 2 578914
    (.test 0 8128) (.test 0 73664)))))

theorem leaf630_384_ok : verify (rule630 table630) leaf630_384 [(583624,591488),(572436,581962),(555876,565398)] 80569 = true := by decide +kernel

def leaf630_385 : Tree := (.test 0 3170240)

theorem leaf630_385_ok : verify (rule630 table630) leaf630_385 [(581658,591488),(572436,581962),(555876,565398),(80569,161138)] 161138 = true := by decide +kernel

def leaf630_386 : Tree := (.cut 0 80569
    (.cut 1 586725
    (.test 0 1974208) (.cut 3 554352
    (.cut 2 586725
    (.test 0 532416) (.test 0 8128)) (.cut 2 586725
    (.test 0 8128) (.test 0 8128)))) (.test 0 3170240))

theorem leaf630_386_ok : verify (rule630 table630) leaf630_386 [(581962,591488),(581962,591488),(546353,557780)] 161138 = true := by decide +kernel

def leaf630_387 : Tree := (.cut 0 80569
    (.cut 2 587678
    (.cut 1 586725
    (.cut 3 562351
    (.cut 2 583867
    (.test 0 794560) (.test 0 8128)) (.cut 2 583867
    (.cut 1 585772
    (.test 0 270272) (.test 0 335808)) (.test 0 73664))) (.cut 3 563113
    (.cut 2 584820
    (.cut 3 561513
    (.test 0 8128) (.test 0 8128)) (.cut 3 560980
    (.test 0 8128) .dead)) .dead)) .dead) (.test 0 3170240))

theorem leaf630_387_ok : verify (rule630 table630) leaf630_387 [(581962,591488),(581962,591488),(557780,565398)] 161138 = true := by decide +kernel

def leaf630_388 : Tree := (.cut 1 595174
    (.test 0 2039744) (.cut 0 80569
    (.cut 1 601072
    (.cut 3 551591
    (.test 0 794560) (.cut 2 576467
    (.test 0 532416) (.test 0 270272))) (.cut 3 551591
    (.test 0 8128) (.cut 2 576467
    (.test 0 8128) (.test 0 73664)))) (.test 0 1073088)))

theorem leaf630_388_ok : verify (rule630 table630) leaf630_388 [(591488,609920),(567673,578666),(541592,555876)] 161138 = true := by decide +kernel

def leaf630_389 : Tree := (.cut 1 602547
    (.cut 3 550162
    (.cut 0 80569
    (.cut 1 597018
    (.test 0 8128) (.test 0 8128)) (.test 0 1073088)) (.cut 0 80569
    (.cut 1 595912
    (.cut 2 585262
    (.test 0 8128) (.test 0 8128)) (.cut 2 585262
    (.test 0 8128) .dead)) (.test 0 1073088))) .dead)

theorem leaf630_389_ok : verify (rule630 table630) leaf630_389 [(591488,609920),(578666,589659),(541592,555876)] 161138 = true := by decide +kernel

def leaf630_390 : Tree := (.cut 0 80569
    (.cut 2 572950
    (.cut 3 562541
    (.cut 3 561208
    (.test 0 925632) (.test 0 794560)) (.cut 1 596206
    (.test 0 270272) (.test 0 335808))) (.cut 3 561589
    (.test 0 8128) (.cut 1 596206
    (.test 0 8128) (.test 0 73664)))) (.test 0 1073088))

theorem leaf630_390_ok : verify (rule630 table630) leaf630_390 [(591488,597386),(567673,576468),(555876,565398)] 161138 = true := by decide +kernel

def leaf630_391 : Tree := (.cut 0 80569
    (.cut 1 600925
    (.cut 2 572950
    (.cut 3 563494
    (.test 0 8128) (.test 0 73664)) (.cut 3 563494
    (.test 0 8128) .dead)) (.cut 3 561589
    (.cut 2 574709
    (.test 0 8128) .dead) (.cut 2 573830
    (.test 0 73664) .dead))) (.test 0 1073088))

theorem leaf630_391_ok : verify (rule630 table630) leaf630_391 [(597386,606234),(567673,576468),(555876,565398)] 161138 = true := by decide +kernel

def leaf630_392 : Tree := (.cut 1 600336
    (.cut 0 80569
    (.cut 0 40284
    (.cut 3 561589
    (.cut 1 598566
    (.test 0 73664) (.test 0 73664)) (.cut 1 598566
    (.test 0 73664) .dead)) (.test 0 8128)) (.test 0 1073088)) .dead)

theorem leaf630_392_ok : verify (rule630 table630) leaf630_392 [(591488,606234),(576468,585262),(555876,565398)] 161138 = true := by decide +kernel

def leaf630_393 : Tree := (.cut 2 571191
    (.cut 3 563494
    (.test 0 8128) .dead) .dead)

theorem leaf630_393_ok : verify (rule630 table630) leaf630_393 [(606234,609920),(567673,585262),(555876,565398)] 161138 = true := by decide +kernel

def leaf630_394 : Tree := .dead

theorem leaf630_394_ok : verify (rule630 table630) leaf630_394 [(591488,609920),(585262,589659),(555876,565398)] 161138 = true := by decide +kernel

def leaf630_395 : Tree := .dead

theorem leaf630_395_ok : verify (rule630 table630) leaf630_395 [(591488,609920),(589659,595156),(541592,565398)] 161138 = true := by decide +kernel

def leaf630_396 : Tree := (.cut 2 573170
    (.cut 3 555876
    (.test 0 8128) .dead) .dead)

theorem leaf630_396_ok : verify (rule630 table630) leaf630_396 [(609920,617600),(567673,595156),(541592,565398)] 161138 = true := by decide +kernel

def leaf630_397 : Tree := .dead

theorem leaf630_397_ok : verify (rule630 table630) leaf630_397 [(579200,617600),(567673,595156),(541592,565398),(161138,322277)] 322277 = true := by decide +kernel

def leaf630_398 : Tree := .dead

theorem leaf630_398_ok : verify (rule630 table630) leaf630_398 [(579200,617600),(549351,595156),(505882,565398),(322277,537128)] 537128 = true := by decide +kernel

def leaf630_399 : Tree := (.cut 2 562438
    (.cut 3 534160
    (.cut 1 629120
    (.test 0 987072) (.cut 2 542807
    (.cut 1 650624
    (.test 0 4032) .dead) (.cut 1 650624
    (.test 0 4032) .dead))) (.cut 1 632960
    (.cut 3 545471
    (.cut 2 553955
    (.test 0 4032) (.test 0 4032)) (.cut 3 553954
    (.test 0 4032) (.test 0 4032))) (.cut 3 548299
    (.test 0 4032) .dead))) .dead)

theorem leaf630_399_ok : verify (rule630 table630) leaf630_399 [(617600,656000),(529720,595156),(505882,565398)] 537128 = true := by decide +kernel

def leaf630_400 : Tree := .dead

theorem leaf630_400_ok : verify (rule630 table630) leaf630_400 [(579200,656000),(529720,595156),(446367,565398),(537128,565398)] 565398 = true := by decide +kernel

def leaf630_401 : Tree := (.test 0 2072512)

theorem leaf630_401_ok : verify (rule630 table630) leaf630_401 [(565398,576270),(565398,576270),(565398,576270)] 357094 = true := by decide +kernel

def leaf630_402 : Tree := (.test 0 4153280)

theorem leaf630_402_ok : verify (rule630 table630) leaf630_402 [(576270,586418),(565398,570754),(565398,570754)] 178547 = true := by decide +kernel

def leaf630_403 : Tree := (.cut 3 572897
    (.cut 1 579314
    (.test 0 2039744) (.cut 0 44637
    (.cut 2 575253
    (.test 0 794560) (.cut 3 571397
    (.test 0 991168) (.test 0 991168))) (.test 0 8128))) (.cut 0 44637
    (.cut 1 583374
    (.test 0 991168) (.test 0 466880)) (.test 0 8128)))

theorem leaf630_403_ok : verify (rule630 table630) leaf630_403 [(576270,586418),(570754,578253),(565398,577896)] 89274 = true := by decide +kernel

def leaf630_404 : Tree := (.cut 3 572897
    (.cut 0 44637
    (.cut 1 583152
    (.cut 3 571397
    (.test 0 991168) (.test 0 991168)) (.test 0 466880)) (.test 0 8128)) (.cut 1 581519
    (.cut 0 62492
    (.test 0 466880) .dead) .dead))

theorem leaf630_404_ok : verify (rule630 table630) leaf630_404 [(578253,586418),(578253,583253),(565398,577896)] 89274 = true := by decide +kernel

def leaf630_405 : Tree := (.test 0 3170240)

theorem leaf630_405_ok : verify (rule630 table630) leaf630_405 [(576270,586418),(570754,583253),(565398,577896),(89274,178547)] 178547 = true := by decide +kernel

def leaf630_406 : Tree := (.cut 3 572897
    (.cut 2 574326
    (.cut 1 594028
    (.cut 0 89274
    (.cut 0 44637
    (.cut 2 571648
    (.test 0 794560) (.test 0 860096)) (.test 0 8128)) (.test 0 3170240)) (.cut 3 569148
    (.cut 0 89274
    (.cut 0 44637
    (.test 0 73664) (.test 0 8128)) .dead) .dead)) (.cut 1 592506
    (.cut 2 580575
    (.cut 0 89274
    (.cut 0 44637
    (.cut 3 569148
    (.test 0 335808) (.test 0 204736)) (.test 0 8128)) .dead) .dead) .dead)) .dead)

theorem leaf630_406_ok : verify (rule630 table630) leaf630_406 [(586418,601639),(565398,583253),(565398,577896)] 178547 = true := by decide +kernel

def leaf630_407 : Tree := .dead

theorem leaf630_407_ok : verify (rule630 table630) leaf630_407 [(577896,601639),(577896,583253),(577896,583253)] 178547 = true := by decide +kernel

def leaf630_408 : Tree := .dead

theorem leaf630_408_ok : verify (rule630 table630) leaf630_408 [(576270,601639),(565398,583253),(565398,583253),(178547,357094)] 357094 = true := by decide +kernel

def leaf630_409 : Tree := .dead

theorem leaf630_409_ok : verify (rule630 table630) leaf630_409 [(583253,601639),(583253,595156),(565398,595156)] 357094 = true := by decide +kernel

def leaf630_410 : Tree := .dead

theorem leaf630_410_ok : verify (rule630 table630) leaf630_410 [(565398,601639),(565398,595156),(565398,595156),(357094,595156)] 595156 = true := by decide +kernel

def leaf630_411 : Tree := .dead

theorem leaf630_411_ok : verify (rule630 table630) leaf630_411 [(601639,656000),(565398,595156),(565398,595156)] 595156 = true := by decide +kernel

def leaf630_412 : Tree := .dead

theorem leaf630_412_ok : verify (rule630 table630) leaf630_412 [(595156,656000),(595156,623200)] 623200 = true := by decide +kernel

def leaf630_413 : Tree := .dead

theorem leaf630_413_ok : verify (rule630 table630) leaf630_413 [(560000,656000),(623200,656000)] 656000 = true := by decide +kernel

def leaf630_414 : Tree := (.cut 0 361566
    (.cut 0 307331
    (.test 0 524272) (.cut 1 686720
    (.test 0 524144) (.test 0 524272))) (.cut 0 297760
    (.test 0 522096) (.cut 3 361566
    (.cut 2 412611
    (.test 0 524144) (.test 0 261936)) (.cut 3 399850
    (.test 0 262064) (.test 0 262064)))))

theorem leaf630_414_ok : verify (rule630 table630) leaf630_414 [(656000,694400)] 425372 = true := by decide +kernel

def leaf630_415 : Tree := (.cut 2 458456
    (.cut 0 320919
    (.cut 0 304873
    (.test 0 128784) (.test 0 130896)) (.cut 3 389688
    (.cut 3 375934
    (.test 0 130832) (.test 0 131024)) (.cut 3 437826
    (.test 0 130960) (.test 0 131024)))) (.cut 0 401740
    (.cut 0 301305
    (.test 0 63312) (.cut 3 361566
    (.test 0 65296) (.test 0 65488))) (.test 0 65424)))

theorem leaf630_415_ok : verify (rule630 table630) leaf630_415 [(656000,675200),(425372,472635)] 472635 = true := by decide +kernel

def leaf630_416 : Tree := (.cut 2 458456
    (.cut 0 320919
    (.cut 0 288827
    (.test 0 128848) (.test 0 128848)) (.cut 3 403441
    (.test 0 130992) (.test 0 130960))) (.cut 0 401740
    (.cut 0 301305
    (.test 0 63248) (.cut 3 381653
    (.test 0 65424) (.test 0 65488))) (.test 0 65488)))

theorem leaf630_416_ok : verify (rule630 table630) leaf630_416 [(675200,694400),(425372,472635)] 472635 = true := by decide +kernel

def leaf630_417 : Tree := (.cut 0 340298
    (.cut 1 725120
    (.test 0 262128) (.test 0 262128)) (.cut 2 408357
    (.test 0 262128) (.test 0 262064)))

theorem leaf630_417_ok : verify (rule630 table630) leaf630_417 [(694400,732800)] 425372 = true := by decide +kernel

def leaf630_418 : Tree := (.cut 1 709760
    (.cut 0 425372
    (.cut 2 453730
    (.cut 0 361566
    (.test 0 130832) (.test 0 131056)) (.cut 0 340298
    (.test 0 65296) (.test 0 65488))) (.test 0 65424)) (.cut 0 401740
    (.cut 2 458456
    (.test 0 130992) (.test 0 65488)) (.cut 3 451366
    (.test 0 65424) (.test 0 65488))))

theorem leaf630_418_ok : verify (rule630 table630) leaf630_418 [(694400,732800),(425372,472635)] 472635 = true := by decide +kernel

def leaf630_419 : Tree := (.cut 0 279380
    (.cut 2 514647
    (.test 0 521088) (.test 0 522192)) (.cut 3 315300
    (.cut 2 498892
    (.cut 0 299535
    (.test 0 522064) (.test 0 523600)) (.cut 0 283770
    (.test 0 521680) (.test 0 523600))) (.cut 3 357207
    (.cut 2 514647
    (.test 0 524032) (.test 0 524112)) (.cut 2 504144
    (.test 0 262016) (.test 0 524240)))))

theorem leaf630_419_ok : verify (rule630 table630) leaf630_419 [(656000,669440),(472635,525150)] 399114 = true := by decide +kernel

def leaf630_420 : Tree := (.cut 0 279380
    (.cut 2 514647
    (.test 0 260048) .dead) (.cut 3 315300
    (.cut 2 498892
    (.cut 0 299535
    (.test 0 259088) (.test 0 521552)) (.test 0 259264)) (.cut 3 357207
    (.test 0 261968) (.test 0 262096))))

theorem leaf630_420_ok : verify (rule630 table630) leaf630_420 [(669440,682880),(472635,525150)] 399114 = true := by decide +kernel

def leaf630_421 : Tree := (.test 0 130960)

theorem leaf630_421_ok : verify (rule630 table630) leaf630_421 [(656000,682880),(472635,525150),(399114,420120)] 420120 = true := by decide +kernel

def leaf630_422 : Tree := (.cut 2 498892
    (.cut 1 693632
    (.cut 0 294084
    (.test 0 63376) (.cut 3 394913
    (.test 0 65488) (.test 0 131024))) (.cut 0 294084
    (.test 0 65488) (.cut 3 394913
    (.test 0 65488) (.test 0 131024)))) .dead)

theorem leaf630_422_ok : verify (rule630 table630) leaf630_422 [(682880,709760),(472635,525150)] 420120 = true := by decide +kernel

def leaf630_423 : Tree := (.cut 1 677504
    (.cut 3 472635
    (.cut 2 498892
    (.test 0 65424) (.test 0 65488)) (.cut 3 504144
    (.test 0 425920) (.test 0 32720))) (.cut 3 472635
    (.cut 1 693632
    (.cut 0 283581
    (.test 0 63440) .dead) (.cut 2 514647
    (.test 0 65488) .dead)) (.cut 1 693632
    (.test 0 30672) (.test 0 32720))))

theorem leaf630_423_ok : verify (rule630 table630) leaf630_423 [(656000,709760),(472635,525150),(420120,525150)] 525150 = true := by decide +kernel

def leaf630_424 : Tree := .dead

theorem leaf630_424_ok : verify (rule630 table630) leaf630_424 [(709760,732800),(472635,525150)] 525150 = true := by decide +kernel

def leaf630_425 : Tree := .dead

theorem leaf630_425_ok : verify (rule630 table630) leaf630_425 [(656000,732800),(525150,552790)] 552790 = true := by decide +kernel

def leaf630_426 : Tree := .dead

theorem leaf630_426_ok : verify (rule630 table630) leaf630_426 [(656000,732800),(552790,581884)] 581884 = true := by decide +kernel

def leaf630_427 : Tree := .dead

theorem leaf630_427_ok : verify (rule630 table630) leaf630_427 [(656000,732800),(581884,612509)] 612509 = true := by decide +kernel

def leaf630_428 : Tree := (.cut 0 459382
    (.cut 0 413444
    (.test 0 131056) (.test 0 131056)) .dead)

theorem leaf630_428_ok : verify (rule630 table630) leaf630_428 [(732800,752000)] 612509 = true := by decide +kernel

def leaf630_429 : Tree := .dead

theorem leaf630_429_ok : verify (rule630 table630) leaf630_429 [(656000,752000),(612509,644746)] 644746 = true := by decide +kernel

def leaf630_430 : Tree := .dead

theorem leaf630_430_ok : verify (rule630 table630) leaf630_430 [(656000,752000),(644746,678680)] 678680 = true := by decide +kernel

def leaf630_431 : Tree := .dead

theorem leaf630_431_ok : verify (rule630 table630) leaf630_431 [(656000,752000),(678680,714400)] 714400 = true := by decide +kernel

def leaf630_432 : Tree := .dead

theorem leaf630_432_ok : verify (rule630 table630) leaf630_432 [(656000,752000),(714400,752000)] 752000 = true := by decide +kernel

def leaf630_433 : Tree := (.cut 0 480000
    (.cut 1 766400
    (.cut 0 408000
    (.test 0 131056) (.test 0 65520)) (.cut 0 384000
    (.test 0 65520) (.test 0 65520))) .dead)

theorem leaf630_433_ok : verify (rule630 table630) leaf630_433 [(752000,800000)] 800000 = true := by decide +kernel

end Halfspace.G.Cert
