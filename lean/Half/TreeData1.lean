import Half.DistanceData
import Half.Tree

/-! # Checked subtrees, part 1 of seven -/

namespace Halfspace.G.Cert
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

def leaf630_0 : Tree := (.cut 0 113400
    (.test 3 137430564864) (.cut 1 158760
    (.cut 1 122472
    (.test 3 1236948484096) (.cut 0 119070
    (.test 3 1236950515712) (.cut 0 119070
    (.test 3 1236950515712) (.cut 0 119070
    (.test 3 1236950515712) (.cut 0 119070
    (.test 3 1236950515712) (.cut 0 119070
    (.test 3 1236950515712) (.cut 6 138915
    (.test 3 2197951545344) (.test 3 1099511562240)))))))) (.cut 0 151200
    (.test 3 549623676928) (.test 3 549755797504))))

theorem leaf630_0_ok : verify (rule630 table630) leaf630_0 [] 189000 = true := by decide +kernel

def leaf630_1 : Tree := (.cut 0 199500
    (.test 3 274877902848) (.test 3 1168231100416))

theorem leaf630_1_ok : verify (rule630 table630) leaf630_1 [(189000,210000)] 210000 = true := by decide +kernel

def leaf630_2 : Tree := (.cut 0 226800
    (.cut 0 192780
    (.cut 1 243600
    (.test 3 1649267439616) (.test 3 2199023254528)) (.cut 0 192780
    (.test 3 1649267440640) (.test 3 17179868160))) (.cut 0 214200
    (.cut 0 192780
    (.test 3 2199023254528) (.test 3 1168231103488)) (.cut 0 214200
    (.cut 3 229320
    (.cut 1 243600
    (.test 3 1168231102464) (.test 2 67645733888)) (.test 2 66571992064)) (.cut 4 229320
    (.test 3 8589933568) (.test 2 1073740800)))))

theorem leaf630_2_ok : verify (rule630 table630) leaf630_2 [(210000,252000)] 252000 = true := by decide +kernel

def leaf630_3 : Tree := (.cut 0 192780
    (.test 3 2199023255040) (.test 3 1168231104000))

theorem leaf630_3_ok : verify (rule630 table630) leaf630_3 [(252000,285600)] 214200 = true := by decide +kernel

def leaf630_4 : Tree := (.cut 0 212058
    (.cut 0 201455
    (.test 3 1649267441152) (.test 2 68719476224)) (.cut 0 212058
    (.test 2 68719476224) (.test 2 4294966784)))

theorem leaf630_4_ok : verify (rule630 table630) leaf630_4 [(252000,285600),(214200,235620)] 235620 = true := by decide +kernel

def leaf630_5 : Tree := (.cut 0 192780
    (.cut 2 275604
    (.test 3 2199023255040) (.test 2 137304735232)) (.test 3 68719476224))

theorem leaf630_5_ok : verify (rule630 table630) leaf630_5 [(252000,285600),(235620,285600)] 214200 = true := by decide +kernel

def leaf630_6 : Tree := (.cut 0 218484
    (.cut 0 196636
    (.test 3 2199023255040) (.cut 2 275604
    (.test 3 34359737856) (.test 2 34225520128))) (.cut 0 205632
    (.test 2 137438952960) (.cut 5 231336
    (.cut 2 275604
    (.test 2 8589934080) (.test 2 8455716352)) (.cut 2 275604
    (.test 2 268434944) (.test 2 69122129408)))))

theorem leaf630_6_ok : verify (rule630 table630) leaf630_6 [(252000,285600),(235620,285600),(214200,257040)] 257040 = true := by decide +kernel

def leaf630_7 : Tree := (.cut 0 214200
    (.test 2 137036299776) (.cut 0 214200
    (.test 2 137304735232) (.cut 5 235620
    (.cut 4 271320
    (.test 2 3892313600) (.test 2 72880225792)) (.cut 4 270606
    (.cut 0 216485
    (.test 2 136767864320) (.cut 6 259782
    (.test 2 68853693952) (.test 2 103213432320))) (.cut 0 228480
    (.test 2 127909494272) (.cut 6 268464
    (.test 2 103213432320) (.test 2 120393301504)))))))

theorem leaf630_7_ok : verify (rule630 table630) leaf630_7 [(257040,285600),(257040,285600),(257040,285600)] 285600 = true := by decide +kernel

def leaf630_8 : Tree := (.cut 1 325920
    (.cut 0 197770
    (.test 2 137438953216) (.test 3 34359738112)) (.test 2 34359738240))

theorem leaf630_8_ok : verify (rule630 table630) leaf630_8 [(285600,366240)] 219744 = true := by decide +kernel

def leaf630_9 : Tree := (.cut 0 224139
    (.cut 1 317856
    (.cut 0 212932
    (.test 2 68719476480) (.test 2 17179868928)) (.test 2 17179869056)) (.cut 0 211687
    (.test 2 34359738240) (.cut 1 350112
    (.test 2 2147483392) (.test 2 2147483520))))

theorem leaf630_9_ok : verify (rule630 table630) leaf630_9 [(285600,366240),(219744,249043)] 249043 = true := by decide +kernel

def leaf630_10 : Tree := (.cut 1 317856
    (.cut 0 207087
    (.test 2 137438953216) (.test 2 34359738112)) (.test 2 34359738112))

theorem leaf630_10_ok : verify (rule630 table630) leaf630_10 [(285600,366240),(249043,272482)] 217986 = true := by decide +kernel

def leaf630_11 : Tree := (.cut 0 217986
    (.cut 1 309792
    (.cut 0 207087
    (.test 2 137438952960) (.test 2 34359737856)) (.test 2 34359738240)) (.cut 0 217986
    (.cut 1 325920
    (.test 2 68719476480) (.test 2 34359738240)) (.cut 4 256133
    (.cut 3 250684
    (.test 2 1073741696) (.test 2 536870784)) (.cut 5 261583
    (.cut 1 350112
    (.test 2 268435200) (.test 2 536870784)) (.test 2 268435328)))))

theorem leaf630_11_ok : verify (rule630 table630) leaf630_11 [(285600,366240),(249043,272482),(217986,272482)] 272482 = true := by decide +kernel

def leaf630_12 : Tree := (.cut 2 319361
    (.cut 1 333984
    (.cut 0 197770
    (.test 3 274877906688) (.cut 1 295277
    (.test 2 34292628992) (.test 3 34359738112))) (.test 2 34359738240)) (.test 2 34359738240))

theorem leaf630_12_ok : verify (rule630 table630) leaf630_12 [(285600,366240),(272482,366240)] 219744 = true := by decide +kernel

def leaf630_13 : Tree := (.cut 0 224139
    (.cut 2 298734
    (.cut 1 317856
    (.cut 0 212932
    (.test 2 137438953216) (.test 2 17179868928)) (.test 2 17179869056)) (.cut 1 325736
    (.cut 2 304134
    (.test 2 17146314496) (.test 2 17163091712)) (.test 2 17179869056))) (.cut 2 298734
    (.cut 0 224139
    (.test 2 17179869056) (.test 2 2147483520)) (.cut 1 325736
    (.cut 0 236591
    (.test 2 4278189824) (.test 2 70866960128)) (.test 2 2147483392))))

theorem leaf630_13_ok : verify (rule630 table630) leaf630_13 [(285600,366240),(272482,338113),(219744,249043)] 249043 = true := by decide +kernel

def leaf630_14 : Tree := (.cut 2 354989
    (.test 2 2147483392) (.test 2 2147483520))

theorem leaf630_14_ok : verify (rule630 table630) leaf630_14 [(338113,366240),(338113,366240),(219744,249043)] 249043 = true := by decide +kernel

def leaf630_15 : Tree := (.cut 1 325920
    (.cut 2 299201
    (.cut 1 293664
    (.test 2 68518149632) (.cut 1 306566
    (.test 2 68652367360) (.test 2 68719476480))) (.test 2 68702699264)) (.test 2 34359738240))

theorem leaf630_15_ok : verify (rule630 table630) leaf630_15 [(285600,366240),(272482,347488),(249043,272482)] 217986 = true := by decide +kernel

def leaf630_16 : Tree := (.cut 0 217986
    (.cut 1 309792
    (.cut 4 250684
    (.test 2 34359737856) (.test 2 136868527616)) (.cut 2 324986
    (.test 2 34359738240) (.test 2 34359738240))) (.cut 0 217986
    (.cut 1 325920
    (.test 2 137438953216) (.test 2 34359738240)) (.cut 5 256133
    (.cut 1 317856
    (.cut 4 261583
    (.test 2 1073741568) (.test 2 69088575232)) (.test 2 1073741696)) (.cut 1 325920
    (.test 2 34393292544) (.test 2 134217600)))))

theorem leaf630_16_ok : verify (rule630 table630) leaf630_16 [(285600,366240),(272482,347488),(249043,272482),(217986,272482)] 272482 = true := by decide +kernel

def leaf630_17 : Tree := (.cut 0 245234
    (.test 2 2145386368) (.test 2 266338176))

theorem leaf630_17_ok : verify (rule630 table630) leaf630_17 [(347488,366240),(347488,366240),(249043,272482)] 272482 = true := by decide +kernel

def leaf630_18 : Tree := (.cut 1 350112
    (.test 2 68585258752) (.test 2 34359738240))

theorem leaf630_18_ok : verify (rule630 table630) leaf630_18 [(285600,366240),(272482,291234),(272482,291234)] 218426 = true := by decide +kernel

def leaf630_19 : Tree := (.cut 1 333984
    (.test 2 4093640448) (.test 2 4294967168))

theorem leaf630_19_ok : verify (rule630 table630) leaf630_19 [(285600,366240),(272482,291234),(272482,291234),(218426,240268)] 240268 = true := by decide +kernel

def leaf630_20 : Tree := (.test 2 34225520512)

theorem leaf630_20_ok : verify (rule630 table630) leaf630_20 [(285600,366240),(272482,291234),(272482,291234),(240268,291234)] 218426 = true := by decide +kernel

def leaf630_21 : Tree := (.cut 5 247549
    (.cut 4 270848
    (.cut 1 337210
    (.test 2 1946156800) (.test 2 2147483392)) (.cut 1 324307
    (.test 2 1677721344) (.test 2 2013265664))) (.cut 0 218426
    (.test 2 68585258752) (.cut 6 262111
    (.cut 5 273760
    (.cut 1 337210
    (.test 2 34426846976) (.test 2 402652928)) (.test 2 34426846976)) (.cut 0 232987
    (.test 2 59659779840) (.cut 1 298502
    (.test 2 120326192640) (.test 1 67108608))))))

theorem leaf630_21_ok : verify (rule630 table630) leaf630_21 [(285600,350112),(272482,291234),(272482,291234),(240268,291234),(218426,291234)] 291234 = true := by decide +kernel

def leaf630_22 : Tree := (.cut 5 276672
    (.test 2 134217600) (.test 1 67108736))

theorem leaf630_22_ok : verify (rule630 table630) leaf630_22 [(350112,366240),(272482,291234),(272482,291234),(240268,291234),(218426,291234)] 291234 = true := by decide +kernel

def leaf630_23 : Tree := (.cut 1 321236
    (.test 2 68685922048) (.test 2 34359738240))

theorem leaf630_23_ok : verify (rule630 table630) leaf630_23 [(291234,366240),(291234,366240),(272482,366240)] 219744 = true := by decide +kernel

def leaf630_24 : Tree := (.cut 0 224139
    (.cut 2 321236
    (.test 2 17179869056) (.test 2 17179869056)) (.cut 2 321236
    (.test 2 2147483520) (.test 2 2147483520)))

theorem leaf630_24_ok : verify (rule630 table630) leaf630_24 [(291234,366240),(291234,366240),(272482,366240),(219744,249043)] 249043 = true := by decide +kernel

def leaf630_25 : Tree := (.cut 2 351239
    (.cut 0 226381
    (.cut 1 321236
    (.test 2 137405398784) (.test 2 34359738240)) (.cut 0 226381
    (.test 2 17179869056) (.test 2 1073741696))) (.test 2 1071644544))

theorem leaf630_25_ok : verify (rule630 table630) leaf630_25 [(291234,366240),(291234,366240),(272482,366240),(249043,295922)] 251534 = true := by decide +kernel

def leaf630_26 : Tree := (.cut 0 221942
    (.test 2 34359738240) (.cut 6 244136
    (.cut 1 351239
    (.test 2 2113928960) (.test 2 2147483520)) (.cut 0 221942
    (.test 2 34158411648) (.cut 6 270029
    (.cut 1 336238
    (.test 2 34376515328) (.test 1 33554176)) (.cut 1 313736
    (.test 1 16776960) (.test 1 16777088))))))

theorem leaf630_26_ok : verify (rule630 table630) leaf630_26 [(291234,366240),(291234,321236),(272482,321236),(249043,295922),(251534,295922)] 295922 = true := by decide +kernel

def leaf630_27 : Tree := (.cut 0 251534
    (.cut 0 226381
    (.test 2 34359738240) (.test 2 1073741696)) (.cut 5 273728
    (.cut 3 317486
    (.test 2 268435200) (.test 2 268435328)) (.cut 2 334737
    (.cut 3 322535
    (.test 1 8387840) (.test 1 25165696)) (.cut 3 332736
    (.test 1 33554176) (.test 1 67108736)))))

theorem leaf630_27_ok : verify (rule630 table630) leaf630_27 [(321236,366240),(321236,366240),(272482,347488),(249043,295922),(251534,295922)] 295922 = true := by decide +kernel

def leaf630_28 : Tree := (.cut 4 286546
    (.test 1 132120448) (.test 1 65011584))

theorem leaf630_28_ok : verify (rule630 table630) leaf630_28 [(347488,366240),(347488,366240),(347488,366240),(249043,295922),(251534,295922)] 295922 = true := by decide +kernel

def leaf630_29 : Tree := (.test 2 34359738240)

theorem leaf630_29_ok : verify (rule630 table630) leaf630_29 [(295922,366240),(295922,366240),(295922,366240),(295922,366240)] 219744 = true := by decide +kernel

def leaf630_30 : Tree := (.cut 2 317017
    (.test 2 2097151872) (.test 2 2147483520))

theorem leaf630_30_ok : verify (rule630 table630) leaf630_30 [(295922,366240),(295922,366240),(295922,366240),(295922,366240),(219744,249043)] 249043 = true := by decide +kernel

def leaf630_31 : Tree := (.cut 2 324049
    (.cut 0 231610
    (.test 2 25719472000) (.cut 1 317017
    (.test 1 16776960) (.test 1 218103680))) (.cut 0 231610
    (.test 2 25769803648) (.test 2 268435328)))

theorem leaf630_31_ok : verify (rule630 table630) leaf630_31 [(295922,366240),(295922,366240),(295922,366240),(295922,366240),(249043,272482)] 272482 = true := by decide +kernel

def leaf630_32 : Tree := (.cut 2 317017
    (.cut 1 309986
    (.test 1 1912602112) (.test 1 2030043008)) (.cut 2 356395
    (.test 1 2118123392) (.test 1 2147483520)))

theorem leaf630_32_ok : verify (rule630 table630) leaf630_32 [(295922,366240),(295922,366240),(295922,331081),(295922,331081),(272482,331081)] 248311 = true := by decide +kernel

def leaf630_33 : Tree := (.cut 6 306250
    (.cut 2 324049
    (.cut 0 245000
    (.test 1 1895825280) (.cut 1 324049
    (.test 1 16776960) (.test 1 16777088))) (.cut 0 245000
    (.cut 5 319361
    (.test 1 1883242368) (.test 1 2038431616)) (.cut 5 307641
    (.test 1 8388480) (.test 1 1082130304)))) (.cut 0 264865
    (.cut 2 336245
    (.test 1 2021653760) (.test 1 2019557248)) (.cut 2 330246
    (.test 1 1082129664) (.test 1 1881145216))))

theorem leaf630_33_ok : verify (rule630 table630) leaf630_33 [(295922,366240),(295922,366240),(295922,331081),(295922,331081),(272482,331081),(248311,331081)] 331081 = true := by decide +kernel

def leaf630_34 : Tree := (.test 1 2147483520)

theorem leaf630_34_ok : verify (rule630 table630) leaf630_34 [(331081,366240),(331081,366240),(331081,366240),(295922,366240),(272482,366240)] 256368 = true := by decide +kernel

def leaf630_35 : Tree := (.cut 5 328737
    (.cut 6 299789
    (.cut 0 254821
    (.test 1 1006632832) (.test 1 52428672)) (.cut 0 262990
    (.test 1 2015362944) (.cut 4 352950
    (.test 1 1881145088) (.test 1 1885339520)))) (.cut 6 289330
    (.test 1 52428672) (.cut 0 256368
    (.test 1 2116025728) (.cut 6 335476
    (.cut 7 311744
    (.test 1 270531968) (.test 1 1881145216)) (.cut 7 322291
    (.test 1 1881145088) (.cut 0 256368
    (.test 1 2015362944) (.test 0 2097024)))))))

theorem leaf630_35_ok : verify (rule630 table630) leaf630_35 [(331081,366240),(331081,366240),(331081,366240),(295922,366240),(272482,366240),(256368,366240)] 366240 = true := by decide +kernel

def leaf630_36 : Tree := (.cut 1 409248
    (.cut 0 239400
    (.cut 1 396346
    (.cut 1 390325
    (.test 2 4294967168) (.test 2 4294967168)) (.cut 0 227430
    (.test 2 2147483520) (.test 2 2147483520))) (.test 2 1073741696)) (.cut 0 176400
    (.cut 1 415699
    (.test 2 2147483520) (.test 1 1073741696)) (.test 2 1073741696)))

theorem leaf630_36_ok : verify (rule630 table630) leaf630_36 [(366240,420000)] 252000 = true := by decide +kernel

def leaf630_37 : Tree := (.cut 1 387744
    (.cut 0 231336
    (.test 2 8589934464) (.test 2 1073741696)) (.cut 1 403872
    (.cut 0 205632
    (.test 2 2147483520) (.test 2 1073741696)) (.cut 0 179928
    (.cut 2 278880
    (.test 2 1073741760) (.test 1 1073741760)) (.test 2 1073741760))))

theorem leaf630_37_ok : verify (rule630 table630) leaf630_37 [(366240,420000),(252000,285600)] 257040 = true := by decide +kernel

def leaf630_38 : Tree := (.cut 1 387744
    (.cut 0 242760
    (.cut 2 278880
    (.test 2 2147483520) (.test 2 2013265792)) (.test 2 134217600)) (.cut 0 242760
    (.cut 1 413549
    (.test 2 2147483520) (.test 1 1073741760)) (.cut 1 413549
    (.test 2 134217600) (.test 1 134217664))))

theorem leaf630_38_ok : verify (rule630 table630) leaf630_38 [(366240,420000),(252000,285600),(257040,285600)] 285600 = true := by decide +kernel

def leaf630_39 : Tree := (.cut 0 252328
    (.cut 1 409248
    (.cut 0 227095
    (.cut 1 396346
    (.cut 1 390325
    (.test 2 8589934464) (.test 2 4294967168)) (.test 2 2147483520)) (.cut 1 396346
    (.test 2 1073741696) (.test 2 1073741696))) (.cut 0 214479
    (.test 1 1073741696) (.test 2 1073741760))) (.cut 1 387744
    (.cut 0 252328
    (.test 2 1073741696) (.test 2 536870784)) (.cut 1 413549
    (.test 2 536870784) (.test 1 536870848))))

theorem leaf630_39_ok : verify (rule630 table630) leaf630_39 [(366240,420000),(285600,312480)] 265608 = true := by decide +kernel

def leaf630_40 : Tree := (.cut 0 249984
    (.cut 1 387744
    (.cut 0 237485
    (.test 2 4294967168) (.test 2 2147483520)) (.cut 1 403872
    (.test 2 2147483520) (.test 1 1073741760))) (.cut 0 249984
    (.cut 1 387744
    (.cut 4 287482
    (.test 2 2147483520) (.test 1 2113929088)) (.cut 4 274982
    (.test 2 1073741760) (.test 1 1040187328))) (.cut 0 249984
    (.cut 1 393120
    (.test 2 2080374656) (.test 1 1073741760)) (.cut 5 274982
    (.test 2 100663232) (.test 1 33553664)))))

theorem leaf630_40_ok : verify (rule630 table630) leaf630_40 [(366240,420000),(285600,312480),(265608,312480)] 312480 = true := by decide +kernel

def leaf630_41 : Tree := (.cut 2 387744
    (.cut 2 372691
    (.cut 1 409248
    (.cut 0 214200
    (.cut 1 396346
    (.test 2 4294967168) (.test 2 2147483520)) (.cut 1 383443
    (.cut 2 324522
    (.test 2 1073741696) (.test 2 1073741568)) (.test 2 1073741568))) (.cut 2 330543
    (.cut 0 226800
    (.test 1 1073741760) (.test 1 1073741760)) (.test 2 1073741632))) (.test 2 1073741760)) (.test 1 1073741760))

theorem leaf630_41_ok : verify (rule630 table630) leaf630_41 [(366240,420000),(312480,420000)] 252000 = true := by decide +kernel

def leaf630_42 : Tree := (.cut 2 376992
    (.cut 1 387744
    (.cut 0 231336
    (.test 2 8589934464) (.test 2 268435328)) (.cut 0 217728
    (.test 2 1073741632) (.cut 2 351187
    (.test 2 268435392) (.test 2 268435392)))) (.test 2 268435264))

theorem leaf630_42_ok : verify (rule630 table630) leaf630_42 [(366240,420000),(312480,420000),(252000,272160)] 272160 = true := by decide +kernel

def leaf630_43 : Tree := (.cut 1 387744
    (.cut 0 234612
    (.test 2 4294967168) (.test 2 2147483520)) (.cut 1 403872
    (.test 2 2147483392) (.cut 2 350112
    (.test 1 1073741760) (.test 1 1073741760))))

theorem leaf630_43_ok : verify (rule630 table630) leaf630_43 [(366240,420000),(312480,387744),(272160,352800)] 246960 = true := by decide +kernel

def leaf630_44 : Tree := (.cut 1 387744
    (.cut 2 335059
    (.cut 3 316189
    (.test 2 268435328) (.test 2 260046720)) (.test 2 268435200)) (.cut 2 327533
    (.test 2 268435392) (.test 2 268435264)))

theorem leaf630_44_ok : verify (rule630 table630) leaf630_44 [(366240,420000),(312480,387744),(272160,352800),(246960,268128)] 268128 = true := by decide +kernel

def leaf630_45 : Tree := (.cut 1 387744
    (.cut 0 245045
    (.test 2 2013265792) (.test 2 134217600)) (.cut 1 403872
    (.test 2 134217600) (.test 1 134217536)))

theorem leaf630_45_ok : verify (rule630 table630) leaf630_45 [(366240,420000),(312480,387744),(272160,288288),(268128,288288)] 288288 = true := by decide +kernel

def leaf630_46 : Tree := (.cut 1 387744
    (.cut 4 301997
    (.test 2 2147483392) (.test 1 2147483520)) (.cut 4 327398
    (.test 1 1073741056) (.test 1 1073741760)))

theorem leaf630_46_ok : verify (rule630 table630) leaf630_46 [(366240,420000),(312480,387744),(288288,352800),(268128,352800)] 246960 = true := by decide +kernel

def leaf630_47 : Tree := (.cut 0 254898
    (.cut 1 382368
    (.cut 4 310464
    (.test 2 1073741568) (.test 1 1073741696)) (.test 1 1073741120)) (.cut 4 310464
    (.cut 2 350112
    (.cut 3 313018
    (.cut 1 409248
    (.test 1 33553664) (.test 1 67108800)) (.cut 1 409248
    (.test 1 67108096) (.test 1 67108800))) (.cut 3 326995
    (.test 1 67108160) (.test 1 67108800))) (.cut 0 254898
    (.test 1 872414528) (.test 1 67108160))))

theorem leaf630_47_ok : verify (rule630 table630) leaf630_47 [(366240,420000),(312480,387744),(288288,352800),(268128,352800),(246960,299880)] 299880 = true := by decide +kernel

def leaf630_48 : Tree := (.test 1 1073741760)

theorem leaf630_48_ok : verify (rule630 table630) leaf630_48 [(366240,420000),(312480,387744),(299880,352800),(299880,352800),(299880,352800)] 246960 = true := by decide +kernel

def leaf630_49 : Tree := (.cut 0 248371
    (.cut 6 285062
    (.test 1 1065353152) (.test 1 964689216)) (.cut 6 291413
    (.cut 2 372691
    (.test 1 58719552) (.test 1 58720192)) (.cut 2 372691
    (.test 1 4193600) (.test 1 293601216))))

theorem leaf630_49_ok : verify (rule630 table630) leaf630_49 [(366240,420000),(312480,387744),(299880,352800),(299880,352800),(299880,352800),(246960,310464)] 310464 = true := by decide +kernel

def leaf630_50 : Tree := (.cut 5 331632
    (.cut 0 265306
    (.cut 2 372691
    (.test 1 943717376) (.test 1 1015021504)) (.cut 2 372691
    (.test 1 809500480) (.test 1 276824000))) (.cut 0 264600
    (.test 1 1008729536) (.cut 7 335160
    (.test 1 806354880) (.test 0 1048512))))

theorem leaf630_50_ok : verify (rule630 table630) leaf630_50 [(366240,420000),(312480,387744),(310464,352800),(310464,352800),(310464,352800),(310464,352800)] 352800 = true := by decide +kernel

def leaf630_51 : Tree := (.cut 3 288288
    (.cut 2 410323
    (.test 2 134217536) (.test 1 134217664)) (.cut 0 264600
    (.test 1 536870848) (.cut 4 299880
    (.cut 1 403872
    (.test 2 66583808) (.test 1 67108160)) (.cut 0 264600
    (.test 1 536870848) (.cut 5 317520
    (.cut 0 269892
    (.test 1 536870848) (.test 1 16777152)) (.cut 0 299880
    (.cut 1 407098
    (.test 1 321388288) (.test 1 327155648)) (.cut 6 336924
    (.test 1 271843264) (.test 0 17039296))))))))

theorem leaf630_51_ok : verify (rule630 table630) leaf630_51 [(387744,420000),(387744,420000),(272160,352800)] 352800 = true := by decide +kernel

def leaf630_52 : Tree := (.test 1 1073741760)

theorem leaf630_52_ok : verify (rule630 table630) leaf630_52 [(366240,420000),(352800,420000),(352800,420000)] 252000 = true := by decide +kernel

def leaf630_53 : Tree := (.cut 0 257040
    (.test 1 1073741760) (.test 1 134217664))

theorem leaf630_53_ok : verify (rule630 table630) leaf630_53 [(366240,420000),(352800,420000),(352800,420000),(252000,285600)] 285600 = true := by decide +kernel

def leaf630_54 : Tree := (.test 1 1073741632)

theorem leaf630_54_ok : verify (rule630 table630) leaf630_54 [(366240,420000),(352800,420000),(352800,420000),(285600,393120)] 235872 = true := by decide +kernel

def leaf630_55 : Tree := (.test 1 536870208)

theorem leaf630_55_ok : verify (rule630 table630) leaf630_55 [(366240,420000),(352800,420000),(352800,420000),(285600,393120),(235872,267322)] 267322 = true := by decide +kernel

def leaf630_56 : Tree := (.cut 1 393120
    (.test 1 32505088) (.test 1 33554368))

theorem leaf630_56_ok : verify (rule630 table630) leaf630_56 [(366240,420000),(352800,420000),(352800,420000),(285600,307104),(267322,307104)] 307104 = true := by decide +kernel

def leaf630_57 : Tree := (.cut 2 386400
    (.cut 4 330893
    (.test 1 66059584) (.test 1 66059584)) (.test 1 66583872))

theorem leaf630_57_ok : verify (rule630 table630) leaf630_57 [(366240,420000),(352800,420000),(352800,420000),(307104,393120),(267322,292482)] 292482 = true := by decide +kernel

def leaf630_58 : Tree := (.test 1 1073741632)

theorem leaf630_58_ok : verify (rule630 table630) leaf630_58 [(366240,420000),(352800,420000),(352800,420000),(307104,393120),(292482,393120)] 235872 = true := by decide +kernel

def leaf630_59 : Tree := (.cut 5 362929
    (.test 2 536869184) (.test 1 534249408))

theorem leaf630_59_ok : verify (rule630 table630) leaf630_59 [(366240,420000),(352800,420000),(352800,420000),(307104,393120),(292482,393120),(235872,261032)] 261032 = true := by decide +kernel

end Halfspace.G.Cert
