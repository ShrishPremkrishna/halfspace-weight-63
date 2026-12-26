import Half.DistanceData
import Half.Tree

/-! # Checked subtrees, part 2 of seven -/

namespace Halfspace.G.Cert
set_option maxRecDepth 8192
set_option maxHeartbeats 12000000

def leaf630_60 : Tree := (.cut 2 393120
    (.test 1 15728448) (.test 1 284688320))

theorem leaf630_60_ok : verify (rule630 table630) leaf630_60 [(366240,420000),(352800,420000),(352800,420000),(307104,324307),(292482,324307),(261032,324307)] 324307 = true := by decide +kernel

def leaf630_61 : Tree := (.cut 2 386400
    (.test 1 13630784) (.test 1 15990080))

theorem leaf630_61_ok : verify (rule630 table630) leaf630_61 [(366240,420000),(352800,420000),(352800,420000),(324307,393120),(292482,312610),(261032,312610)] 312610 = true := by decide +kernel

def leaf630_62 : Tree := (.cut 6 291223
    (.test 1 65011648) (.cut 5 352852
    (.cut 6 328200
    (.cut 0 262560
    (.test 1 1007680960) (.test 1 806354880)) (.cut 0 264639
    (.test 1 1041235392) (.cut 7 335209
    (.test 1 806354496) (.test 0 17825728)))) (.cut 0 271252
    (.cut 6 347581
    (.test 1 1057488192) (.test 1 1065876928)) (.cut 7 316461
    (.cut 6 347581
    (.test 1 805830080) (.test 0 523328)) (.cut 1 409248
    (.test 0 17301376) (.test 0 17825728))))))

theorem leaf630_62_ok : verify (rule630 table630) leaf630_62 [(366240,420000),(352800,379680),(352800,379680),(324307,379680),(312610,379680),(261032,361670)] 361670 = true := by decide +kernel

def leaf630_63 : Tree := (.cut 5 377018
    (.test 1 131333440) (.test 0 29621568))

theorem leaf630_63_ok : verify (rule630 table630) leaf630_63 [(379680,420000),(379680,420000),(352800,420000),(324307,393120),(312610,393120),(261032,281160)] 281160 = true := by decide +kernel

def leaf630_64 : Tree := (.test 1 274988864)

theorem leaf630_64_ok : verify (rule630 table630) leaf630_64 [(379680,420000),(379680,420000),(352800,420000),(324307,338070),(312610,338070),(281160,338070)] 338070 = true := by decide +kernel

def leaf630_65 : Tree := (.cut 6 297262
    (.cut 5 368967
    (.test 1 63176000) (.test 1 332660672)) (.cut 5 328712
    (.cut 3 399840
    (.test 1 268696896) (.test 0 261440)) (.cut 0 253169
    (.cut 3 406560
    (.test 2 1069809472) (.test 0 30670656)) (.cut 7 296569
    (.cut 5 354475
    (.cut 3 406560
    (.test 1 50593088) (.test 0 22281664)) (.test 1 63175680)) (.cut 7 316099
    (.test 1 268697088) (.cut 5 348034
    (.test 1 268697408) (.test 0 17038848)))))))

theorem leaf630_65_ok : verify (rule630 table630) leaf630_65 [(379680,420000),(379680,420000),(352800,420000),(338070,393120),(312610,393120),(281160,361670)] 361670 = true := by decide +kernel

def leaf630_66 : Tree := (.cut 2 379169
    (.cut 1 409248
    (.test 0 25689856) (.test 0 25690048)) (.test 0 29622080))

theorem leaf630_66_ok : verify (rule630 table630) leaf630_66 [(366240,420000),(361670,420000),(361670,420000),(361670,393120),(361670,393120),(361670,393120)] 393120 = true := by decide +kernel

def leaf630_67 : Tree := (.cut 0 294000
    (.test 1 401866560) (.cut 0 294000
    (.test 1 133431104) (.cut 6 394800
    (.test 0 31719168) (.test 0 33030080))))

theorem leaf630_67_ok : verify (rule630 table630) leaf630_67 [(393120,420000),(393120,420000),(393120,420000),(393120,420000)] 420000 = true := by decide +kernel

def leaf630_68 : Tree := (.cut 0 264600
    (.cut 0 224910
    (.cut 1 430500
    (.test 1 1073741760) (.test 1 536870848)) (.cut 2 256662
    (.test 2 536870848) (.test 1 536870848))) (.cut 0 264600
    (.cut 0 251370
    (.test 1 536870848) (.test 1 536870848)) (.test 1 67108800)))

theorem leaf630_68_ok : verify (rule630 table630) leaf630_68 [(420000,441000)] 294000 = true := by decide +kernel

def leaf630_69 : Tree := (.cut 1 460600
    (.cut 0 264600
    (.cut 0 238140
    (.test 1 268435392) (.test 1 268435392)) (.cut 0 279300
    (.test 1 134217664) (.test 1 67108800))) (.cut 1 472360
    (.cut 0 264600
    (.test 1 134217664) (.test 1 67108800)) (.cut 0 235200
    (.test 1 67108800) (.test 1 67108800))))

theorem leaf630_69_ok : verify (rule630 table630) leaf630_69 [(441000,490000)] 294000 = true := by decide +kernel

def leaf630_70 : Tree := (.cut 1 441000
    (.cut 0 266560
    (.cut 0 239904
    (.test 1 536870848) (.test 1 536870848)) (.cut 0 266560
    (.test 1 536870848) (.test 1 16777152))) (.cut 0 282240
    (.cut 1 460600
    (.cut 0 268128
    (.test 1 268435392) (.test 1 134217664)) (.cut 1 484120
    (.test 1 67108800) (.test 1 67108800))) (.cut 1 460600
    (.cut 0 297920
    (.test 1 67108800) (.test 1 16777152)) (.test 1 16777152))))

theorem leaf630_70_ok : verify (rule630 table630) leaf630_70 [(420000,490000),(294000,313600)] 313600 = true := by decide +kernel

def leaf630_71 : Tree := (.cut 1 462000
    (.test 1 209715136) (.test 1 67108800))

theorem leaf630_71_ok : verify (rule630 table630) leaf630_71 [(420000,490000),(313600,392000)] 166600 = true := by decide +kernel

def leaf630_72 : Tree := (.cut 1 476000
    (.cut 3 248234
    (.cut 1 448000
    (.cut 3 223744
    (.cut 2 329280
    (.cut 3 212315
    (.test 1 268435392) (.test 1 268435392)) (.test 1 268435264)) (.test 2 268435392)) (.cut 2 337120
    (.test 1 134217664) (.test 1 134217536))) (.cut 1 436800
    (.cut 0 269059
    (.test 1 268435264) (.test 1 134217664)) (.cut 2 344960
    (.test 1 134217536) (.test 1 134217664)))) (.cut 3 259896
    (.test 1 67108800) (.test 1 67108800)))

theorem leaf630_72_ok : verify (rule630 table630) leaf630_72 [(420000,490000),(313600,392000),(166600,283220)] 283220 = true := by decide +kernel

def leaf630_73 : Tree := (.cut 1 441000
    (.cut 0 269892
    (.cut 2 352800
    (.test 1 268435392) (.test 1 268435392)) (.cut 2 368480
    (.test 1 67108800) (.test 1 67108800))) (.cut 1 460600
    (.cut 0 269892
    (.test 1 268435392) (.test 1 67108672)) (.cut 0 239904
    (.test 1 67108800) (.test 1 67108672))))

theorem leaf630_73_ok : verify (rule630 table630) leaf630_73 [(420000,490000),(313600,392000),(283220,333200)] 299880 = true := by decide +kernel

def leaf630_74 : Tree := (.cut 1 441000
    (.cut 0 283220
    (.cut 2 352800
    (.test 1 134217664) (.test 1 134217664)) (.cut 2 360640
    (.test 1 8388416) (.test 1 8388544))) (.cut 0 266560
    (.cut 2 352800
    (.test 1 67108672) (.cut 1 480200
    (.test 1 134217664) (.test 1 67108800))) (.cut 5 306544
    (.test 1 33553728) (.test 1 8388416))))

theorem leaf630_74_ok : verify (rule630 table630) leaf630_74 [(420000,490000),(313600,392000),(283220,333200),(299880,333200)] 333200 = true := by decide +kernel

def leaf630_75 : Tree := .dead

theorem leaf630_75_ok : verify (rule630 table630) leaf630_75 [(420000,490000),(313600,329280),(333200,329280)] 329280 = true := by decide +kernel

def leaf630_76 : Tree := (.cut 1 441000
    (.cut 0 264600
    (.test 1 536870848) (.test 1 67108800)) (.cut 1 460600
    (.cut 0 279300
    (.test 1 134217472) (.test 1 67108800)) (.cut 2 354368
    (.cut 1 484120
    (.test 1 67108800) (.test 1 67108800)) (.cut 3 350840
    (.test 1 67108608) (.test 1 67108672)))))

theorem leaf630_76_ok : verify (rule630 table630) leaf630_76 [(420000,490000),(329280,392000),(333200,392000)] 294000 = true := by decide +kernel

def leaf630_77 : Tree := (.cut 1 441000
    (.cut 2 360640
    (.cut 0 297920
    (.test 1 67108800) (.test 1 16777152)) (.test 1 16777024)) (.cut 1 465500
    (.test 1 16776704) (.test 1 16777152)))

theorem leaf630_77_ok : verify (rule630 table630) leaf630_77 [(420000,490000),(329280,392000),(333200,392000),(294000,313600)] 313600 = true := by decide +kernel

def leaf630_78 : Tree := (.cut 1 476000
    (.test 1 134217536) (.test 0 33554240))

theorem leaf630_78_ok : verify (rule630 table630) leaf630_78 [(420000,490000),(329280,392000),(333200,392000),(313600,392000)] 196000 = true := by decide +kernel

def leaf630_79 : Tree := (.cut 1 462000
    (.test 1 268435392) (.test 1 67108800))

theorem leaf630_79_ok : verify (rule630 table630) leaf630_79 [(420000,490000),(329280,392000),(333200,392000),(313600,392000),(196000,235200)] 235200 = true := by decide +kernel

def leaf630_80 : Tree := (.cut 1 469000
    (.test 1 134217024) (.test 1 67108800))

theorem leaf630_80_ok : verify (rule630 table630) leaf630_80 [(420000,490000),(329280,392000),(333200,392000),(313600,392000),(235200,266560)] 266560 = true := by decide +kernel

def leaf630_81 : Tree := (.cut 1 448000
    (.test 1 67108800) (.test 1 65011008))

theorem leaf630_81_ok : verify (rule630 table630) leaf630_81 [(420000,490000),(329280,392000),(333200,392000),(313600,392000),(266560,291648)] 291648 = true := by decide +kernel

def leaf630_82 : Tree := (.cut 1 476000
    (.test 1 4193856) (.test 0 4194240))

theorem leaf630_82_ok : verify (rule630 table630) leaf630_82 [(420000,490000),(329280,341824),(333200,341824),(313600,341824),(291648,341824)] 341824 = true := by decide +kernel

def leaf630_83 : Tree := (.cut 1 448000
    (.test 1 8388416) (.test 1 8388544))

theorem leaf630_83_ok : verify (rule630 table630) leaf630_83 [(420000,490000),(341824,392000),(333200,392000),(313600,329280),(291648,329280)] 329280 = true := by decide +kernel

def leaf630_84 : Tree := (.cut 1 448000
    (.test 1 31456320) (.test 1 31456576))

theorem leaf630_84_ok : verify (rule630 table630) leaf630_84 [(420000,490000),(341824,392000),(333200,392000),(329280,392000),(291648,307704)] 307704 = true := by decide +kernel

def leaf630_85 : Tree := (.cut 1 476000
    (.test 1 134217664) (.test 0 33554368))

theorem leaf630_85_ok : verify (rule630 table630) leaf630_85 [(420000,490000),(341824,392000),(333200,392000),(329280,392000),(307704,371930)] 185965 = true := by decide +kernel

def leaf630_86 : Tree := (.cut 1 462000
    (.test 1 268435392) (.test 1 67108800))

theorem leaf630_86_ok : verify (rule630 table630) leaf630_86 [(420000,490000),(341824,392000),(333200,392000),(329280,392000),(307704,371930),(185965,223158)] 223158 = true := by decide +kernel

def leaf630_87 : Tree := (.cut 1 469000
    (.test 1 132119360) (.test 1 65011648))

theorem leaf630_87_ok : verify (rule630 table630) leaf630_87 [(420000,490000),(341824,392000),(333200,392000),(329280,392000),(307704,371930),(223158,252912)] 252912 = true := by decide +kernel

def leaf630_88 : Tree := (.cut 1 476000
    (.test 1 127925568) (.test 1 65011648))

theorem leaf630_88_ok : verify (rule630 table630) leaf630_88 [(420000,490000),(341824,392000),(333200,392000),(329280,392000),(307704,371930),(252912,276716)] 276716 = true := by decide +kernel

def leaf630_89 : Tree := (.cut 1 476000
    (.test 1 2097088) (.test 0 4194240))

theorem leaf630_89_ok : verify (rule630 table630) leaf630_89 [(420000,490000),(341824,392000),(333200,344960),(329280,344960),(307704,344960),(276716,344960)] 344960 = true := by decide +kernel

def leaf630_90 : Tree := (.cut 1 476000
    (.test 1 59768128) (.test 1 65011136))

theorem leaf630_90_ok : verify (rule630 table630) leaf630_90 [(420000,490000),(344960,392000),(344960,392000),(329280,392000),(307704,371930),(276716,295759)] 295759 = true := by decide +kernel

def leaf630_91 : Tree := (.cut 1 441000
    (.cut 4 354368
    (.cut 6 342646
    (.test 1 3145664) (.test 0 17825728)) (.cut 6 333844
    (.cut 5 359085
    (.test 1 1048128) (.test 0 8912448)) (.cut 0 297544
    (.test 1 59768640) (.test 0 17825728)))) (.cut 5 346240
    (.cut 1 460600
    (.test 1 1048064) (.test 1 1048384)) (.cut 4 359968
    (.cut 1 480200
    (.test 1 1048128) (.test 0 18874304)) (.cut 6 341462
    (.test 1 1048384) (.test 0 26214208)))))

theorem leaf630_91_ok : verify (rule630 table630) leaf630_91 [(420000,490000),(344960,392000),(344960,392000),(329280,392000),(307704,371930),(295759,371930)] 371930 = true := by decide +kernel

def leaf630_92 : Tree := (.cut 1 441000
    (.test 0 29622080) (.test 0 29884224))

theorem leaf630_92_ok : verify (rule630 table630) leaf630_92 [(420000,490000),(371930,392000),(371930,392000),(371930,392000),(371930,392000)] 392000 = true := by decide +kernel

def leaf630_93 : Tree := (.cut 1 462000
    (.test 1 268435392) (.test 1 67108800))

theorem leaf630_93_ok : verify (rule630 table630) leaf630_93 [(420000,490000),(392000,490000)] 245000 = true := by decide +kernel

def leaf630_94 : Tree := (.cut 2 441000
    (.cut 1 441000
    (.test 1 67108672) (.test 1 67108608)) (.test 1 67108800))

theorem leaf630_94_ok : verify (rule630 table630) leaf630_94 [(420000,490000),(392000,490000),(245000,294000)] 294000 = true := by decide +kernel

def leaf630_95 : Tree := (.cut 1 476000
    (.test 1 134217664) (.test 0 33554368))

theorem leaf630_95_ok : verify (rule630 table630) leaf630_95 [(420000,490000),(392000,454720),(294000,352800)] 211680 = true := by decide +kernel

def leaf630_96 : Tree := (.cut 1 476000
    (.test 1 134217536) (.test 0 33554176))

theorem leaf630_96_ok : verify (rule630 table630) leaf630_96 [(420000,490000),(392000,454720),(294000,352800),(211680,254016)] 254016 = true := by decide +kernel

def leaf630_97 : Tree := (.test 1 67108096)

theorem leaf630_97_ok : verify (rule630 table630) leaf630_97 [(420000,490000),(392000,454720),(294000,352800),(254016,283651)] 283651 = true := by decide +kernel

def leaf630_98 : Tree := (.cut 1 441000
    (.cut 2 416500
    (.test 1 16777024) (.test 1 16515008)) (.cut 2 410816
    (.cut 1 470400
    (.test 1 16777024) (.test 1 16777152)) (.cut 1 480200
    (.test 1 16776960) (.test 1 33554368))))

theorem leaf630_98_ok : verify (rule630 table630) leaf630_98 [(420000,490000),(392000,454720),(294000,352800),(283651,318226)] 318226 = true := by decide +kernel

def leaf630_99 : Tree := (.cut 1 441000
    (.cut 0 299880
    (.test 1 67108800) (.cut 5 336924
    (.test 1 3931968) (.test 1 1310656))) (.cut 0 299880
    (.cut 2 410816
    (.test 1 67108672) (.test 1 62914368)) (.cut 0 282240
    (.test 1 54524928) (.cut 2 404544
    (.test 1 3669824) (.cut 6 338688
    (.test 1 4194112) (.test 0 524032))))))

theorem leaf630_99_ok : verify (rule630 table630) leaf630_99 [(420000,490000),(392000,454720),(318226,352800),(318226,352800)] 352800 = true := by decide +kernel

def leaf630_100 : Tree := (.cut 0 317520
    (.test 1 33488832) (.test 1 8322880))

theorem leaf630_100_ok : verify (rule630 table630) leaf630_100 [(454720,490000),(454720,470400),(294000,352800)] 352800 = true := by decide +kernel

def leaf630_101 : Tree := (.test 1 16711488)

theorem leaf630_101_ok : verify (rule630 table630) leaf630_101 [(470400,490000),(470400,490000),(294000,352800)] 352800 = true := by decide +kernel

def leaf630_102 : Tree := (.cut 1 476000
    (.test 1 134217664) (.test 0 33554368))

theorem leaf630_102_ok : verify (rule630 table630) leaf630_102 [(420000,490000),(392000,441000),(352800,407680)] 256838 = true := by decide +kernel

def leaf630_103 : Tree := (.test 1 67108160)

theorem leaf630_103_ok : verify (rule630 table630) leaf630_103 [(420000,490000),(392000,441000),(352800,407680),(256838,289860)] 289860 = true := by decide +kernel

def leaf630_104 : Tree := (.cut 1 469000
    (.test 1 33291584) (.test 1 33554368))

theorem leaf630_104_ok : verify (rule630 table630) leaf630_104 [(420000,490000),(392000,441000),(352800,407680),(289860,305270)] 305270 = true := by decide +kernel

def leaf630_105 : Tree := (.test 1 67108160)

theorem leaf630_105_ok : verify (rule630 table630) leaf630_105 [(420000,490000),(392000,441000),(352800,407680),(305270,366912)] 220147 = true := by decide +kernel

def leaf630_106 : Tree := (.test 1 67106112)

theorem leaf630_106_ok : verify (rule630 table630) leaf630_106 [(420000,490000),(392000,441000),(352800,407680),(305270,366912),(220147,249500)] 249500 = true := by decide +kernel

def leaf630_107 : Tree := (.cut 1 476000
    (.test 1 134217024) (.test 1 67108800))

theorem leaf630_107_ok : verify (rule630 table630) leaf630_107 [(420000,490000),(392000,441000),(352800,407680),(305270,366912),(249500,272982)] 272982 = true := by decide +kernel

def leaf630_108 : Tree := (.cut 1 476000
    (.test 1 67108160) (.test 1 67108800))

theorem leaf630_108_ok : verify (rule630 table630) leaf630_108 [(420000,490000),(392000,441000),(352800,407680),(305270,366912),(272982,291768)] 291768 = true := by decide +kernel

def leaf630_109 : Tree := (.test 1 16776512)

theorem leaf630_109_ok : verify (rule630 table630) leaf630_109 [(420000,490000),(392000,441000),(352800,407680),(305270,317598),(291768,317598)] 317598 = true := by decide +kernel

def leaf630_110 : Tree := (.cut 5 329340
    (.cut 0 296406
    (.test 1 66321728) (.test 1 3407168)) (.cut 0 293530
    (.test 1 60030784) (.cut 6 337559
    (.test 1 261952) (.test 0 17039168))))

theorem leaf630_110_ok : verify (rule630 table630) leaf630_110 [(420000,441000),(392000,441000),(352800,407680),(317598,366912),(291768,366912)] 366912 = true := by decide +kernel

def leaf630_111 : Tree := (.cut 5 329340
    (.cut 0 279939
    (.cut 1 480200
    (.test 1 133954560) (.test 1 67108160)) (.cut 1 465500
    (.test 1 8126272) (.test 1 8388416))) (.cut 0 293530
    (.cut 1 460600
    (.cut 3 396704
    (.test 1 60030784) (.test 0 26344960)) (.cut 3 396704
    (.test 1 59506432) (.test 0 26476352))) (.cut 6 337559
    (.cut 1 480200
    (.test 1 1310208) (.test 0 2096960)) (.test 0 17039104))))

theorem leaf630_111_ok : verify (rule630 table630) leaf630_111 [(441000,490000),(392000,441000),(352800,407680),(317598,366912),(291768,366912)] 366912 = true := by decide +kernel

def leaf630_112 : Tree := (.cut 3 363776
    .dead (.cut 1 441000
    (.cut 0 294549
    (.test 1 66322240) (.cut 0 294549
    (.cut 2 431200
    (.test 1 65273344) (.test 0 32767808)) (.test 1 6553152))) (.cut 0 294549
    (.cut 1 470400
    (.test 1 66322240) (.test 1 66322240)) (.cut 0 294549
    (.cut 1 480200
    (.test 1 66321920) (.test 0 32767552)) (.cut 1 480200
    (.test 1 7601984) (.test 0 24379200))))))

theorem leaf630_112_ok : verify (rule630 table630) leaf630_112 [(420000,490000),(392000,441000),(352800,407680),(366912,407680)] 346528 = true := by decide +kernel

def leaf630_113 : Tree := (.cut 1 441000
    (.cut 0 285376
    (.test 1 133431104) (.cut 6 334298
    (.test 1 31719232) (.test 0 29622080))) (.cut 0 285376
    (.test 1 65273600) (.cut 6 322067
    (.test 1 25427456) (.cut 6 347751
    (.test 0 17039104) (.test 0 25427712)))))

theorem leaf630_113_ok : verify (rule630 table630) leaf630_113 [(420000,490000),(392000,441000),(352800,407680),(366912,407680),(346528,407680)] 407680 = true := by decide +kernel

def leaf630_114 : Tree := (.cut 1 465500
    (.cut 0 311875
    (.cut 3 396704
    (.test 1 33423168) (.test 0 32636736)) (.cut 3 369264
    (.cut 0 329202
    (.test 1 33423168) (.test 1 25034688)) (.test 1 33423104))) (.cut 2 470400
    (.cut 0 311875
    (.test 1 33488832) (.test 1 33488704)) (.test 1 33488704)))

theorem leaf630_114_ok : verify (rule630 table630) leaf630_114 [(441000,490000),(441000,490000),(352800,407680)] 346528 = true := by decide +kernel

def leaf630_115 : Tree := (.cut 2 460600
    (.cut 1 460600
    (.cut 3 374752
    (.test 1 31063808) (.test 1 32636736)) (.cut 3 396704
    (.test 1 31260416) (.test 0 30474048))) (.cut 0 333890
    (.cut 3 396704
    (.test 1 31391552) (.test 0 32833344)) (.test 1 17891136)))

theorem leaf630_115_ok : verify (rule630 table630) leaf630_115 [(441000,490000),(441000,490000),(352800,407680),(346528,370989)] 370989 = true := by decide +kernel

def leaf630_116 : Tree := (.cut 0 305760
    (.cut 2 465500
    (.test 1 32570944) (.test 0 32964416)) (.cut 2 460600
    (.cut 5 346528
    (.test 1 25231168) (.cut 5 395450
    (.test 0 25231168) (.test 0 29491008))) (.cut 5 377104
    (.test 1 25231104) (.test 0 29425472))))

theorem leaf630_116_ok : verify (rule630 table630) leaf630_116 [(441000,490000),(441000,490000),(370989,407680),(370989,407680)] 407680 = true := by decide +kernel

def leaf630_117 : Tree := (.test 1 67108800)

theorem leaf630_117_ok : verify (rule630 table630) leaf630_117 [(420000,490000),(407680,490000),(407680,490000)] 245000 = true := by decide +kernel

def leaf630_118 : Tree := (.cut 3 448840
    (.test 1 67108224) (.test 0 33488832))

theorem leaf630_118_ok : verify (rule630 table630) leaf630_118 [(420000,490000),(407680,490000),(407680,490000),(245000,294000)] 294000 = true := by decide +kernel

def leaf630_119 : Tree := (.cut 2 457072
    (.cut 1 462000
    (.cut 0 299880
    (.test 1 66715456) (.cut 4 341040
    (.test 1 7994944) (.test 1 20578112))) (.cut 3 442254
    (.test 1 33095424) (.test 0 33357632))) (.cut 3 457072
    (.cut 3 427437
    (.test 1 33095488) (.test 1 33095488)) (.cut 4 335160
    (.test 1 16580416) (.test 1 20774720))))

theorem leaf630_119_ok : verify (rule630 table630) leaf630_119 [(420000,490000),(407680,490000),(407680,490000),(294000,352800)] 352800 = true := by decide +kernel

def leaf630_120 : Tree := (.cut 1 455000
    (.cut 0 287530
    (.test 1 133300032) (.test 1 32898880)) (.test 1 32570880))

theorem leaf630_120_ok : verify (rule630 table630) leaf630_120 [(420000,490000),(407680,432376),(407680,432376),(352800,432376)] 302663 = true := by decide +kernel

def leaf630_121 : Tree := (.cut 4 400546
    (.cut 5 332028
    (.cut 1 476000
    (.test 1 15859200) (.test 0 32767808)) (.cut 1 448000
    (.cut 5 386842
    (.test 0 29490944) (.test 0 29491008)) (.cut 5 379991
    (.test 0 25231104) (.test 0 29491008)))) (.cut 1 455000
    (.cut 5 344171
    (.test 0 32636736) (.cut 5 393981
    (.test 0 29490944) (.test 0 29491008))) (.cut 5 333794
    (.test 1 65088) (.cut 5 391905
    (.test 0 29425472) (.test 0 29425472)))))

theorem leaf630_121_ok : verify (rule630 table630) leaf630_121 [(420000,490000),(407680,432376),(407680,432376),(352800,432376),(302663,406433)] 406433 = true := by decide +kernel

def leaf630_122 : Tree := (.cut 1 476000
    (.test 0 29425408) (.test 0 29425600))

theorem leaf630_122_ok : verify (rule630 table630) leaf630_122 [(420000,490000),(407680,432376),(407680,432376),(406433,432376),(406433,432376)] 432376 = true := by decide +kernel

def leaf630_123 : Tree := (.cut 3 457072
    (.cut 1 466950
    (.cut 0 318539
    (.test 1 66715200) (.cut 3 447194
    (.test 0 26345216) (.test 0 26345280))) (.cut 0 299802
    (.test 1 64814912) (.cut 2 478475
    (.test 1 26804032) (.test 0 26804032)))) (.cut 0 299802
    (.test 1 60620608) (.test 1 26804032)))

theorem leaf630_123_ok : verify (rule630 table630) leaf630_123 [(432376,490000),(432376,490000),(407680,490000),(352800,374752)] 374752 = true := by decide +kernel

def leaf630_124 : Tree := (.cut 0 310731
    (.test 0 32636736) (.cut 5 403950
    (.cut 4 416241
    (.cut 5 385306
    (.test 0 25296640) (.test 0 29491008)) (.test 0 29490944)) (.test 0 29491008)))

theorem leaf630_124_ok : verify (rule630 table630) leaf630_124 [(432376,443901),(432376,443901),(407680,443901),(374752,443901)] 443901 = true := by decide +kernel

def leaf630_125 : Tree := (.cut 0 278715
    (.test 1 66912064) (.cut 3 439785
    (.cut 5 306587
    (.test 1 32636736) (.cut 1 480780
    (.test 1 16842240) (.test 0 16842560))) (.cut 5 299619
    (.test 1 62979136) (.cut 1 480780
    (.test 1 25230912) (.test 0 16842560)))))

theorem leaf630_125_ok : verify (rule630 table630) leaf630_125 [(443901,490000),(432376,461188),(407680,461188),(374752,409875)] 348394 = true := by decide +kernel

def leaf630_126 : Tree := (.cut 3 440608
    (.cut 0 278715
    (.test 1 66125632) (.cut 5 299619
    (.test 1 62979136) (.test 1 16842240))) (.cut 0 296135
    (.cut 4 392314
    (.cut 3 466950
    (.test 1 63766016) (.test 0 29949440)) (.cut 2 469832
    (.cut 1 484238
    (.test 1 62979584) (.test 1 62979904)) (.cut 3 463658
    (.test 1 62979840) (.test 1 62979904)))) (.cut 5 327490
    (.test 1 65024) (.test 0 16842560))))

theorem leaf630_126_ok : verify (rule630 table630) leaf630_126 [(461188,490000),(461188,490000),(407680,473536),(374752,409875)] 348394 = true := by decide +kernel

def leaf630_127 : Tree := (.cut 2 461188
    (.cut 3 445136
    (.cut 0 286912
    (.test 1 62979904) (.test 0 29425472)) (.cut 0 286912
    (.test 1 58785600) (.test 0 25231168))) (.cut 5 385283
    (.cut 3 453779
    (.test 0 25231104) (.test 0 16842560)) (.cut 3 460365
    (.test 0 16842496) (.test 0 16842560))))

theorem leaf630_127_ok : verify (rule630 table630) leaf630_127 [(443901,490000),(432376,490000),(407680,473536),(374752,409875),(348394,409875)] 409875 = true := by decide +kernel

def leaf630_128 : Tree := (.cut 2 455426
    (.cut 1 480780
    (.test 0 32571200) (.test 0 31522624)) (.cut 0 275223
    (.test 0 32571200) (.test 1 29425216)))

theorem leaf630_128_ok : verify (rule630 table630) leaf630_128 [(443901,490000),(432376,490000),(409875,422607),(409875,422607)] 323792 = true := by decide +kernel

def leaf630_129 : Tree := (.test 0 33554368)

theorem leaf630_129_ok : verify (rule630 table630) leaf630_129 [(443901,490000),(432376,490000),(422607,473536),(409875,462560)] 161896 = true := by decide +kernel

def leaf630_130 : Tree := (.cut 2 478475
    (.test 1 66977728) (.test 0 33324992))

theorem leaf630_130_ok : verify (rule630 table630) leaf630_130 [(443901,490000),(432376,490000),(422607,473536),(409875,462560),(161896,194275)] 194275 = true := by decide +kernel

def leaf630_131 : Tree := (.test 1 66715456)

theorem leaf630_131_ok : verify (rule630 table630) leaf630_131 [(443901,453121),(432376,453121),(422607,453121),(409875,453121),(194275,297889)] 297889 = true := by decide +kernel

def leaf630_132 : Tree := (.test 1 66645888)

theorem leaf630_132_ok : verify (rule630 table630) leaf630_132 [(453121,490000),(432376,478475),(422607,463350),(409875,462560),(194275,214998)] 214998 = true := by decide +kernel

end Halfspace.G.Cert
