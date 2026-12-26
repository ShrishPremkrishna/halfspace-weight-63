import Half.DistanceData
import Half.Tree

/-! # Checked subtrees, part 5 of seven -/

namespace Halfspace.G.Cert
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

def leaf630_247 : Tree := (.cut 3 446118
    (.test 1 15761280) .dead)

theorem leaf630_247_ok : verify (rule630 table630) leaf630_247 [(499574,518000),(499574,507763),(422045,470191),(406228,434004)] 318149 = true := by decide +kernel

def leaf630_248 : Tree := (.cut 2 477705
    (.test 1 16285568) .dead)

theorem leaf630_248_ok : verify (rule630 table630) leaf630_248 [(490000,518000),(470191,507763),(470191,482227),(406228,434004)] 318149 = true := by decide +kernel

def leaf630_249 : Tree := (.cut 3 446118
    (.test 1 1081216) .dead)

theorem leaf630_249_ok : verify (rule630 table630) leaf630_249 [(507763,518000),(507763,518000),(422045,482227),(387710,434004)] 318149 = true := by decide +kernel

def leaf630_250 : Tree := (.cut 3 470191
    (.test 1 556864) (.test 0 556864))

theorem leaf630_250_ok : verify (rule630 table630) leaf630_250 [(490000,518000),(466816,518000),(422045,482227),(387710,434004),(318149,334894)] 334894 = true := by decide +kernel

def leaf630_251 : Tree := (.cut 3 470191
    (.test 0 32512) (.test 0 17334080))

theorem leaf630_251_ok : verify (rule630 table630) leaf630_251 [(490000,518000),(466816,518000),(422045,482227),(387710,434004),(334894,372105)] 372105 = true := by decide +kernel

def leaf630_252 : Tree := (.test 0 32576)

theorem leaf630_252_ok : verify (rule630 table630) leaf630_252 [(490000,518000),(466816,518000),(422045,482227),(387710,434004),(372105,391689)] 391689 = true := by decide +kernel

def leaf630_253 : Tree := (.test 0 32512)

theorem leaf630_253_ok : verify (rule630 table630) leaf630_253 [(490000,518000),(466816,518000),(422045,482227),(387710,434004),(391689,412304)] 412304 = true := by decide +kernel

def leaf630_254 : Tree := (.cut 3 446118
    (.test 0 32512) (.test 0 2129792))

theorem leaf630_254_ok : verify (rule630 table630) leaf630_254 [(490000,518000),(466816,518000),(422045,482227),(387710,434004),(412304,434004)] 434004 = true := by decide +kernel

def leaf630_255 : Tree := (.cut 2 489754
    (.cut 1 534800
    (.cut 0 368324
    (.test 1 556800) (.test 0 32576)) (.cut 0 310168
    (.test 0 589568) (.test 0 48960))) (.cut 1 534800
    (.cut 0 271397
    (.test 0 556800) (.test 0 32512)) (.cut 0 271397
    (.test 0 16128) (.test 0 16128))))

theorem leaf630_255_ok : verify (rule630 table630) leaf630_255 [(518000,560000),(466816,524160),(407000,437091),(356848,387710)] 387710 = true := by decide +kernel

def leaf630_256 : Tree := (.cut 2 484019
    (.cut 1 534800
    (.cut 0 310168
    (.test 1 556864) (.test 0 819008)) (.cut 0 368324
    (.test 1 540416) (.test 0 294720))) (.cut 3 459659
    (.cut 1 543200
    (.test 1 540416) (.test 0 802752)) (.cut 1 539000
    (.test 1 802688) (.test 0 802752))))

theorem leaf630_256_ok : verify (rule630 table630) leaf630_256 [(518000,560000),(466816,524160),(437091,482227),(356848,387710)] 387710 = true := by decide +kernel

def leaf630_257 : Tree := (.cut 1 534800
    (.cut 4 409392
    (.cut 2 489754
    (.test 1 32512) (.test 0 32640)) (.cut 2 484019
    (.cut 0 366412
    (.test 1 32512) (.test 0 32576)) (.cut 0 258644
    (.test 0 32640) (.test 0 32640)))) (.cut 2 484019
    (.cut 4 413728
    (.test 0 16256) (.test 0 16320)) (.cut 2 512118
    (.test 0 16256) .dead)))

theorem leaf630_257_ok : verify (rule630 table630) leaf630_257 [(518000,560000),(466816,524160),(407000,431073),(387710,431073)] 431073 = true := by decide +kernel

def leaf630_258 : Tree := (.cut 2 506957
    (.cut 4 410857
    (.cut 1 530600
    (.cut 2 490901
    (.test 1 32640) (.test 0 32704)) (.cut 2 490901
    (.test 1 16256) .dead)) (.cut 1 534800
    (.cut 3 445517
    (.cut 2 482872
    (.test 1 32640) .dead) .dead) .dead)) .dead)

theorem leaf630_258_ok : verify (rule630 table630) leaf630_258 [(518000,560000),(466816,524160),(431073,467182),(387710,434004)] 434004 = true := by decide +kernel

def leaf630_259 : Tree := .dead

theorem leaf630_259_ok : verify (rule630 table630) leaf630_259 [(518000,560000),(467182,524160),(467182,482227),(387710,434004)] 434004 = true := by decide +kernel

def leaf630_260 : Tree := (.cut 1 511000
    (.cut 3 453293
    (.cut 0 317305
    (.cut 2 475653
    (.cut 0 285574
    (.test 1 33062784) (.test 1 16285504)) (.cut 2 496861
    (.test 1 16285568) .dead)) (.cut 5 398898
    (.test 0 556800) (.test 0 3178368))) .dead) .dead)

theorem leaf630_260_ok : verify (rule630 table630) leaf630_260 [(490000,560000),(466816,524160),(434004,482227),(434004,482227)] 482227 = true := by decide +kernel

def leaf630_261 : Tree := (.cut 1 504000
    (.cut 0 336118
    (.test 1 16547776) (.test 0 20741952)) (.cut 1 532000
    (.cut 0 318427
    (.cut 3 499000
    (.test 1 16678848) (.test 0 16678848)) (.cut 3 507387
    (.test 1 4095936) .dead)) (.cut 3 499000
    (.test 1 4079552) (.test 0 4079552))))

theorem leaf630_261_ok : verify (rule630 table630) leaf630_261 [(490000,560000),(482227,524160),(482227,524160)] 353808 = true := by decide +kernel

def leaf630_262 : Tree := (.cut 1 511000
    (.cut 4 377395
    (.cut 0 264176
    (.test 1 819008) (.test 0 819008)) (.cut 0 235872
    (.test 0 25984960) (.cut 5 330221
    (.test 1 32640) (.test 0 17071936)))) (.cut 2 494807
    (.test 1 802752) .dead))

theorem leaf630_262_ok : verify (rule630 table630) leaf630_262 [(490000,560000),(482227,524160),(482227,524160),(353808,393120)] 393120 = true := by decide +kernel

def leaf630_263 : Tree := .dead

theorem leaf630_263_ok : verify (rule630 table630) leaf630_263 [(490000,560000),(482227,524160),(482227,524160),(393120,524160)] 524160 = true := by decide +kernel

def leaf630_264 : Tree := (.cut 0 300713
    (.test 0 8388544) (.cut 0 283024
    (.test 0 8388544) (.cut 4 318402
    (.cut 3 343167
    (.test 1 8371712) (.test 0 8371712)) (.cut 4 329015
    (.test 0 4177408) (.test 0 4177408)))))

theorem leaf630_264_ok : verify (rule630 table630) leaf630_264 [(524160,545664),(524160,545664)] 353780 = true := by decide +kernel

def leaf630_265 : Tree := (.cut 0 318402
    (.cut 0 286562
    (.test 0 8388544) (.cut 2 545664
    (.test 1 8371712) (.test 0 8372032))) (.cut 2 542080
    (.cut 0 318402
    (.test 0 8371712) (.test 0 4177728)) (.cut 0 336091
    (.test 0 8371712) (.test 0 4177728))))

theorem leaf630_265_ok : verify (rule630 table630) leaf630_265 [(545664,560000),(524160,560000)] 353780 = true := by decide +kernel

def leaf630_266 : Tree := (.cut 0 317038
    (.cut 0 285334
    (.test 0 16728000) (.test 1 16727552)) (.cut 3 390169
    (.cut 0 317038
    (.test 0 4144640) (.test 0 4144704)) (.test 0 3358208)))

theorem leaf630_266_ok : verify (rule630 table630) leaf630_266 [(524160,538496),(524160,538496),(353780,414428)] 352264 = true := by decide +kernel

def leaf630_267 : Tree := (.cut 0 299424
    (.cut 2 538496
    (.cut 3 382891
    (.test 0 8371968) (.test 0 7847680)) (.cut 3 382891
    (.test 0 8371968) (.test 0 7847680))) (.cut 2 542080
    (.cut 4 331128
    (.test 0 8371712) (.cut 0 317038
    (.test 0 4177408) (.test 0 4177472))) (.cut 4 341696
    (.test 0 4177408) (.test 0 1032000))))

theorem leaf630_267_ok : verify (rule630 table630) leaf630_267 [(538496,560000),(524160,560000),(353780,390169)] 352264 = true := by decide +kernel

def leaf630_268 : Tree := (.cut 0 299424
    (.cut 2 542080
    (.cut 0 284453
    (.test 0 8077184) (.test 0 8371584)) (.test 0 8109952)) (.cut 4 320560
    (.cut 2 552832
    (.test 1 8109568) (.test 0 7864128)) (.cut 2 542080
    (.test 0 3391232) (.test 0 3391232))))

theorem leaf630_268_ok : verify (rule630 table630) leaf630_268 [(538496,560000),(524160,560000),(390169,414428)] 352264 = true := by decide +kernel

def leaf630_269 : Tree := (.cut 4 370913
    (.cut 3 378039
    (.cut 1 538496
    (.test 0 2047744) (.test 0 1031936)) (.cut 2 531328
    (.test 0 212736) (.test 0 245504))) (.cut 4 383968
    (.cut 2 531328
    (.test 0 212736) (.test 0 245504)) (.cut 2 538496
    (.test 0 114560) .dead)))

theorem leaf630_269_ok : verify (rule630 table630) leaf630_269 [(524160,560000),(524160,560000),(353780,414428),(352264,414428)] 414428 = true := by decide +kernel

def leaf630_270 : Tree := (.cut 0 338492
    (.cut 3 456882
    (.cut 1 542080
    (.cut 3 431410
    (.test 0 7880576) (.test 0 8142784)) (.cut 2 538496
    (.test 0 8142720) (.test 0 8241024))) (.test 0 8142720)) (.cut 4 383624
    (.cut 1 542080
    (.cut 3 456882
    (.test 0 802560) .dead) (.cut 3 462946
    (.test 0 900992) .dead)) .dead))

theorem leaf630_270_ok : verify (rule630 table630) leaf630_270 [(524160,560000),(524160,560000),(414428,475076)] 451322 = true := by decide +kernel

def leaf630_271 : Tree := .dead

theorem leaf630_271_ok : verify (rule630 table630) leaf630_271 [(524160,560000),(524160,560000),(353780,475076),(451322,475076)] 475076 = true := by decide +kernel

def leaf630_272 : Tree := (.cut 0 353780
    (.test 0 4079552) .dead)

theorem leaf630_272_ok : verify (rule630 table630) leaf630_272 [(524160,560000),(524160,560000),(475076,505400)] 505400 = true := by decide +kernel

def leaf630_273 : Tree := (.cut 0 319200
    (.test 0 8339392) .dead)

theorem leaf630_273_ok : verify (rule630 table630) leaf630_273 [(524160,560000),(524160,560000),(505400,532000)] 532000 = true := by decide +kernel

def leaf630_274 : Tree := (.cut 0 392000
    (.test 0 2080704) .dead)

theorem leaf630_274_ok : verify (rule630 table630) leaf630_274 [(524160,560000),(524160,560000),(532000,560000)] 560000 = true := by decide +kernel

def leaf630_275 : Tree := (.cut 1 593600
    (.test 0 4194272) (.test 0 2097120))

theorem leaf630_275_ok : verify (rule630 table630) leaf630_275 [(560000,608000)] 264860 = true := by decide +kernel

def leaf630_276 : Tree := (.cut 1 584000
    (.cut 2 339021
    (.cut 2 316773
    (.test 0 4194272) (.test 0 4194272)) (.cut 0 315183
    (.test 0 4194144) (.test 0 2096992))) (.cut 2 328426
    (.test 0 2097120) (.test 0 2096992)))

theorem leaf630_276_ok : verify (rule630 table630) leaf630_276 [(560000,608000),(264860,370804)] 370804 = true := by decide +kernel

def leaf630_277 : Tree := (.test 0 2096992)

theorem leaf630_277_ok : verify (rule630 table630) leaf630_277 [(560000,608000),(370804,434370)] 217185 = true := by decide +kernel

def leaf630_278 : Tree := (.cut 1 593600
    (.test 0 4194272) (.test 0 2097120))

theorem leaf630_278_ok : verify (rule630 table630) leaf630_278 [(560000,608000),(370804,434370),(217185,260622)] 260622 = true := by decide +kernel

def leaf630_279 : Tree := (.cut 1 584000
    (.cut 3 304406
    (.cut 2 415300
    (.test 0 4193568) (.test 0 4194240)) (.cut 2 408944
    (.test 0 4193824) (.test 0 4194112))) (.cut 2 408944
    (.test 0 2096928) (.cut 3 319001
    (.test 0 2096416) (.test 0 2096992))))

theorem leaf630_279_ok : verify (rule630 table630) leaf630_279 [(560000,608000),(370804,434370),(260622,333596)] 333596 = true := by decide +kernel

def leaf630_280 : Tree := (.cut 1 584000
    (.cut 2 408944
    (.cut 0 346627
    (.test 0 4194080) (.test 0 1572704)) (.cut 0 346627
    (.test 0 3931904) (.test 0 1310528))) (.cut 2 415300
    (.test 0 1572704) (.test 0 1834752)))

theorem leaf630_280_ok : verify (rule630 table630) leaf630_280 [(560000,608000),(370804,434370),(333596,364871)] 364871 = true := by decide +kernel

def leaf630_281 : Tree := (.test 0 2097120)

theorem leaf630_281_ok : verify (rule630 table630) leaf630_281 [(560000,608000),(370804,434370),(364871,434370)] 217185 = true := by decide +kernel

def leaf630_282 : Tree := (.cut 1 588800
    (.cut 4 304059
    (.cut 2 408944
    (.test 0 3669792) (.cut 3 420470
    (.test 0 3932064) (.test 0 4194240))) (.cut 3 420470
    (.test 0 3407392) (.test 0 3932096))) (.cut 4 293200
    (.test 0 2097120) (.test 0 1310304)))

theorem leaf630_282_ok : verify (rule630 table630) leaf630_282 [(560000,608000),(370804,434370),(364871,434370),(217185,325778)] 325778 = true := by decide +kernel

def leaf630_283 : Tree := (.cut 1 574400
    (.cut 3 406570
    (.test 0 261920) (.test 0 261952)) (.cut 3 399620
    (.cut 2 415300
    (.cut 0 323063
    (.test 0 524128) (.test 0 524064)) (.cut 0 323063
    (.test 0 261632) (.test 0 261888))) (.cut 1 587840
    (.cut 0 323063
    (.test 0 253760) (.test 0 253760)) (.cut 0 285056
    (.test 0 261952) (.test 0 261888)))))

theorem leaf630_283_ok : verify (rule630 table630) leaf630_283 [(560000,608000),(370804,434370),(364871,434370),(325778,380074)] 380074 = true := by decide +kernel

def leaf630_284 : Tree := (.cut 1 574400
    (.cut 3 412652
    (.test 0 261888) (.cut 0 390933
    (.test 0 130816) (.test 0 261952))) (.cut 3 407222
    (.cut 1 587840
    (.test 0 253696) (.cut 0 285055
    (.test 0 261952) (.test 0 261888))) (.cut 1 587840
    (.cut 0 325778
    (.test 0 253696) (.test 0 253760)) (.cut 4 412652
    (.test 0 261888) (.test 0 131008)))))

theorem leaf630_284_ok : verify (rule630 table630) leaf630_284 [(560000,608000),(380074,434370),(380074,434370),(380074,434370)] 434370 = true := by decide +kernel

def leaf630_285 : Tree := (.test 0 2097088)

theorem leaf630_285_ok : verify (rule630 table630) leaf630_285 [(560000,608000),(434370,462975)] 231488 = true := by decide +kernel

def leaf630_286 : Tree := (.cut 1 593600
    (.test 0 4194240) (.test 0 2097088))

theorem leaf630_286_ok : verify (rule630 table630) leaf630_286 [(560000,608000),(434370,462975),(231488,277785)] 277785 = true := by decide +kernel

def leaf630_287 : Tree := (.cut 1 588800
    (.cut 3 322231
    (.test 0 4194048) (.cut 0 316675
    (.test 0 4194112) (.test 0 4062976))) (.cut 3 314823
    (.test 0 2096960) (.cut 0 334268
    (.test 0 1965888) (.test 0 1965888))))

theorem leaf630_287_ok : verify (rule630 table630) leaf630_287 [(560000,608000),(434370,462975),(277785,351861)] 351861 = true := by decide +kernel

def leaf630_288 : Tree := (.cut 1 588800
    (.cut 0 303175
    (.test 0 4193792) (.test 0 4062720)) (.cut 3 378529
    (.test 0 1965824) (.test 0 1179392)))

theorem leaf630_288_ok : verify (rule630 table630) leaf630_288 [(560000,608000),(434370,462975),(351861,396307)] 336861 = true := by decide +kernel

def leaf630_289 : Tree := (.cut 1 574400
    (.cut 4 372529
    (.test 0 1703680) (.test 0 130880)) (.cut 4 360639
    (.cut 1 591200
    (.cut 0 342607
    (.test 0 1703680) (.test 0 1171264)) (.cut 0 324575
    (.test 0 130560) (.test 0 1179456))) (.cut 1 587840
    (.cut 0 356676
    (.test 0 122624) (.test 0 122688)) (.cut 0 277415
    (.test 0 130880) (.test 0 130816)))))

theorem leaf630_289_ok : verify (rule630 table630) leaf630_289 [(560000,608000),(434370,462975),(351861,396307),(336861,396307)] 396307 = true := by decide +kernel

def leaf630_290 : Tree := (.cut 0 347231
    (.cut 3 436308
    (.test 0 3800832) (.cut 0 329869
    (.test 0 3801024) (.test 0 3800896))) (.cut 4 393529
    (.cut 3 429641
    (.test 0 130816) (.test 0 655104)) (.cut 4 421307
    (.cut 3 442975
    (.test 0 130944) (.test 0 131008)) (.cut 0 231488
    (.test 0 1621888) (.test 0 1638272)))))

theorem leaf630_290_ok : verify (rule630 table630) leaf630_290 [(560000,574400),(434370,462975),(396307,462975)] 462975 = true := by decide +kernel

def leaf630_291 : Tree := (.cut 0 307878
    (.cut 3 449641
    (.test 0 3801024) (.test 0 4063168)) (.cut 4 360657
    (.cut 3 422974
    (.test 0 1171200) (.cut 0 306558
    (.test 0 1695488) (.test 0 1695552))) (.cut 3 429641
    (.cut 4 402047
    (.test 0 122624) (.test 0 122816)) (.cut 4 416075
    (.test 0 122752) .dead))))

theorem leaf630_291_ok : verify (rule630 table630) leaf630_291 [(574400,587840),(434370,462975),(396307,462975)] 439826 = true := by decide +kernel

def leaf630_292 : Tree := (.cut 3 422974
    (.cut 0 317230
    (.test 0 1179392) (.cut 4 370102
    (.cut 0 277576
    (.test 0 1179456) (.test 0 1179392)) (.cut 4 407112
    (.test 0 130816) (.test 0 131008)))) (.cut 0 373852
    (.cut 0 299082
    (.cut 3 454975
    (.test 0 1703808) (.test 0 1966016)) (.cut 4 336467
    (.cut 3 454975
    (.test 1 1703424) (.test 0 1638336)) (.test 0 1703680))) (.cut 4 420034
    (.test 0 130944) .dead)))

theorem leaf630_292_ok : verify (rule630 table630) leaf630_292 [(587840,608000),(434370,462975),(396307,462975)] 439826 = true := by decide +kernel

def leaf630_293 : Tree := .dead

theorem leaf630_293_ok : verify (rule630 table630) leaf630_293 [(574400,608000),(434370,462975),(396307,462975),(439826,462975)] 462975 = true := by decide +kernel

def leaf630_294 : Tree := (.cut 2 516371
    (.test 0 2096896) (.test 0 2097088))

theorem leaf630_294_ok : verify (rule630 table630) leaf630_294 [(560000,608000),(462975,529720)] 251617 = true := by decide +kernel

def leaf630_295 : Tree := (.cut 1 588800
    (.cut 3 289360
    (.test 0 4193728) (.cut 2 496348
    (.cut 0 294392
    (.test 0 4194240) (.test 1 4128576)) (.cut 0 278037
    (.test 0 4194240) (.cut 2 523046
    (.test 1 4193856) (.test 0 4177728))))) (.cut 2 496348
    (.cut 3 296908
    (.test 0 2097088) (.test 1 2096896)) (.cut 3 289360
    (.cut 2 523046
    (.test 0 2097088) (.test 0 2097088)) (.cut 2 523046
    (.test 1 2096640) (.test 0 2096960)))))

theorem leaf630_295_ok : verify (rule630 table630) leaf630_295 [(560000,608000),(462975,529720),(251617,327102)] 327102 = true := by decide +kernel

def leaf630_296 : Tree := (.test 0 2039552)

theorem leaf630_296_ok : verify (rule630 table630) leaf630_296 [(560000,608000),(462975,529720),(327102,397555)] 238533 = true := by decide +kernel

def leaf630_297 : Tree := (.cut 1 584000
    (.cut 2 496348
    (.cut 3 383464
    (.test 0 4194112) (.test 0 3604224)) (.cut 4 263976
    (.test 0 4186048) (.test 1 4193600))) (.cut 2 496348
    (.cut 3 376419
    (.cut 3 366556
    (.test 1 2030592) (.test 0 2031360)) (.cut 2 489673
    (.test 0 1376000) (.test 0 1998784))) (.cut 3 383464
    (.cut 3 372192
    (.test 0 2096384) (.test 0 2096384)) (.test 0 1572096))))

theorem leaf630_297_ok : verify (rule630 table630) leaf630_297 [(560000,608000),(462975,529720),(327102,397555),(238533,289420)] 289420 = true := by decide +kernel

def leaf630_298 : Tree := (.cut 4 350485
    (.cut 3 369374
    (.cut 4 338272
    (.test 1 4128576) (.test 0 4128576)) (.cut 4 338272
    (.test 0 3997184) (.test 0 3473216))) (.cut 0 329176
    (.test 0 1900032) (.test 0 1376064)))

theorem leaf630_298_ok : verify (rule630 table630) leaf630_298 [(560000,574400),(462975,489673),(327102,397555),(289420,365751)] 365751 = true := by decide +kernel

def leaf630_299 : Tree := (.cut 4 335219
    (.cut 2 513701
    (.test 1 4161088) (.cut 3 383464
    (.test 0 4177408) (.test 0 3653184))) (.cut 2 509696
    (.cut 3 385088
    (.test 0 2047744) (.test 0 1408832)) (.cut 3 385088
    (.test 0 2080512) (.test 0 1556288))))

theorem leaf630_299_ok : verify (rule630 table630) leaf630_299 [(560000,574400),(489673,529720),(327102,397555),(289420,365751)] 365751 = true := by decide +kernel

def leaf630_300 : Tree := (.cut 3 383464
    (.test 1 2031424) (.test 0 1113856))

theorem leaf630_300_ok : verify (rule630 table630) leaf630_300 [(574400,608000),(462975,489673),(327102,397555),(289420,312319)] 312319 = true := by decide +kernel

def leaf630_301 : Tree := (.test 1 2031104)

theorem leaf630_301_ok : verify (rule630 table630) leaf630_301 [(574400,608000),(462975,489673),(327102,348238),(312319,348238)] 348238 = true := by decide +kernel

def leaf630_302 : Tree := (.cut 1 591200
    (.cut 4 349721
    (.cut 3 377828
    (.test 1 4120064) (.test 1 3202560)) (.cut 0 292601
    (.cut 3 387988
    (.test 0 1900032) (.test 0 1113920)) (.cut 5 351121
    (.test 1 843264) (.test 0 1105728)))) (.cut 4 344378
    (.cut 3 377828
    (.test 1 2031104) (.test 1 1113664)) (.cut 3 367965
    (.cut 0 310888
    (.test 0 2031104) (.test 0 1375744)) (.cut 0 329176
    (.test 0 65024) (.test 0 65344)))))

theorem leaf630_302_ok : verify (rule630 table630) leaf630_302 [(574400,608000),(462975,489673),(348238,397555),(312319,365751)] 365751 = true := by decide +kernel

def leaf630_303 : Tree := (.cut 4 312319
    (.cut 3 383464
    (.test 1 4193856) (.test 0 3661312)) (.cut 2 509696
    (.cut 3 376419
    (.cut 0 329176
    (.test 1 2055680) (.test 0 2055744)) (.test 0 483072)) (.cut 3 369374
    (.cut 0 310888
    (.test 0 2072064) (.test 0 2072128)) (.cut 0 310888
    (.test 0 499456) (.test 0 1548096)))))

theorem leaf630_303_ok : verify (rule630 table630) leaf630_303 [(574400,591200),(489673,529720),(327102,397555),(289420,365751)] 365751 = true := by decide +kernel

def leaf630_304 : Tree := (.cut 2 509696
    (.cut 4 335219
    (.cut 3 383464
    (.test 1 2055744) (.test 0 482816)) (.cut 3 385088
    (.test 0 1015552) (.test 0 1277760))) (.cut 4 327586
    (.cut 3 383464
    (.test 1 2072128) (.test 0 1547776)) (.cut 3 376564
    (.test 0 1023744) (.test 0 515840))))

theorem leaf630_304_ok : verify (rule630 table630) leaf630_304 [(591200,608000),(489673,529720),(327102,397555),(289420,365751)] 365751 = true := by decide +kernel

def leaf630_305 : Tree := (.cut 1 574400
    (.cut 2 496348
    (.cut 0 298166
    (.test 0 65280) (.test 0 65280)) (.cut 0 357800
    (.test 0 245504) (.test 0 130880))) (.cut 2 489673
    (.cut 1 587840
    (.test 0 57088) (.cut 0 238533
    (.test 0 65344) (.cut 5 302142
    (.test 0 65280) (.test 0 65280)))) (.cut 1 591200
    (.cut 2 513701
    (.test 0 220928) (.test 0 499520)) (.cut 0 238533
    (.test 0 253696) (.test 0 261888)))))

theorem leaf630_305_ok : verify (rule630 table630) leaf630_305 [(560000,608000),(462975,529720),(365751,397555),(365751,397555)] 397555 = true := by decide +kernel

def leaf630_306 : Tree := (.cut 3 431372
    (.cut 0 310651
    (.cut 2 489673
    (.test 0 3735424) (.test 0 3702720)) (.test 1 3735360)) (.cut 3 451662
    (.cut 0 327910
    (.test 0 3997632) (.test 0 3997504)) (.cut 0 293393
    (.test 0 3964864) (.test 0 3948480))))

theorem leaf630_306_ok : verify (rule630 table630) leaf630_306 [(560000,574400),(462975,496348),(397555,482098)] 345168 = true := by decide +kernel

def leaf630_307 : Tree := (.cut 2 516371
    (.cut 3 414464
    (.cut 0 327910
    (.test 0 3702528) (.test 0 3227456)) (.cut 3 468571
    (.test 0 3948480) (.test 0 3948480))) (.cut 3 414464
    (.cut 0 310651
    (.test 0 3915648) (.test 0 3391296)) (.cut 3 468571
    (.test 0 4014016) (.test 0 4079552))))

theorem leaf630_307_ok : verify (rule630 table630) leaf630_307 [(560000,574400),(496348,529720),(397555,482098)] 345168 = true := by decide +kernel

def leaf630_308 : Tree := (.cut 4 379685
    (.cut 2 496348
    (.cut 3 431372
    (.test 0 65280) (.cut 3 471953
    (.test 0 851712) .dead)) (.cut 3 431372
    (.test 0 114432) (.test 0 802752))) (.cut 3 439826
    (.cut 2 489673
    (.cut 4 421105
    (.test 0 65408) .dead) (.cut 4 421105
    (.test 0 16256) .dead)) .dead))

theorem leaf630_308_ok : verify (rule630 table630) leaf630_308 [(560000,574400),(462975,529720),(397555,482098),(345168,431460)] 431460 = true := by decide +kernel

def leaf630_309 : Tree := (.cut 0 348404
    (.cut 3 414464
    (.cut 0 313564
    (.test 0 3735424) (.test 0 3202816)) (.cut 3 461808
    (.cut 0 296143
    (.test 0 3989376) (.test 1 3989376)) (.test 0 3956672))) (.cut 3 431372
    (.cut 4 385294
    (.test 0 57088) (.test 0 57280)) (.cut 4 379146
    (.test 0 843648) .dead)))

theorem leaf630_309_ok : verify (rule630 table630) leaf630_309 [(574400,587840),(462975,496348),(397555,482098)] 409887 = true := by decide +kernel

end Halfspace.G.Cert
