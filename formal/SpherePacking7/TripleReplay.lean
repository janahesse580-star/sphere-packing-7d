module

public import SpherePacking7.TWork30
public import SpherePacking7.TWork31
public import SpherePacking7.TWork32
public import SpherePacking7.TWork33

/-! Reassembly of all checked subtrees at the 128 roots. -/

@[expose] public section

namespace SpherePacking7.TCheck

open Net

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem replay0000 : Checked 0 (job 0 0 0 0 m0000 g0000) :=
ok0000

theorem replay0001 : Checked 0 (job 0 0 0 1 m0001 g0001) :=
ok0001

theorem replay0002 : Checked 0 (job 0 0 0 2 m0002 g0002) :=
ok0002

theorem replay0003 : Checked 0 (job 0 0 0 3 m0003 g0003) :=
ok0003

theorem replay0004 : Checked 0 (job 0 0 0 4 m0004 g0004) :=
ok0004

theorem replay0005 : Checked 0 (job 0 0 0 5 m0005 g0005) :=
(.split .first
ok0005
(.split .second
ok0006
(.split .first
ok0007
ok0008)))

theorem replay0006 : Checked 0 (job 0 0 0 6 m0006 g0006) :=
ok0009

theorem replay0007 : Checked 0 (job 0 0 0 7 m0007 g0007) :=
ok0010

theorem replay0011 : Checked 0 (job 0 0 1 1 m0011 g0011) :=
ok0011

theorem replay0012 : Checked 0 (job 0 0 1 2 m0012 g0012) :=
ok0012

theorem replay0013 : Checked 0 (job 0 0 1 3 m0013 g0013) :=
ok0013

theorem replay0014 : Checked 0 (job 0 0 1 4 m0014 g0014) :=
ok0014

theorem replay0015 : Checked 0 (job 0 0 1 5 m0015 g0015) :=
(.split .first
ok0015
(.split .first
ok0016
(.split .second
ok0017
ok0018)))

theorem replay0016 : Checked 0 (job 0 0 1 6 m0016 g0016) :=
ok0019

theorem replay0017 : Checked 0 (job 0 0 1 7 m0017 g0017) :=
ok0020

theorem replay0022 : Checked 0 (job 0 0 2 2 m0022 g0022) :=
ok0021

theorem replay0023 : Checked 0 (job 0 0 2 3 m0023 g0023) :=
ok0022

theorem replay0024 : Checked 0 (job 0 0 2 4 m0024 g0024) :=
ok0023

theorem replay0025 : Checked 0 (job 0 0 2 5 m0025 g0025) :=
ok0024

theorem replay0026 : Checked 0 (job 0 0 2 6 m0026 g0026) :=
ok0025

theorem replay0027 : Checked 0 (job 0 0 2 7 m0027 g0027) :=
ok0026

theorem replay0033 : Checked 0 (job 0 0 3 3 m0033 g0033) :=
ok0027

theorem replay0034 : Checked 0 (job 0 0 3 4 m0034 g0034) :=
ok0028

theorem replay0035 : Checked 0 (job 0 0 3 5 m0035 g0035) :=
ok0029

theorem replay0036 : Checked 0 (job 0 0 3 6 m0036 g0036) :=
ok0030

theorem replay0037 : Checked 0 (job 0 0 3 7 m0037 g0037) :=
ok0031

theorem replay0044 : Checked 0 (job 0 0 4 4 m0044 g0044) :=
ok0032

theorem replay0045 : Checked 0 (job 0 0 4 5 m0045 g0045) :=
ok0033

theorem replay0046 : Checked 0 (job 0 0 4 6 m0046 g0046) :=
ok0034

theorem replay0047 : Checked 0 (job 0 0 4 7 m0047 g0047) :=
ok0035

theorem replay0055 : Checked 0 (job 0 0 5 5 m0055 g0055) :=
ok0036

theorem replay0056 : Checked 0 (job 0 0 5 6 m0056 g0056) :=
ok0037

theorem replay0057 : Checked 0 (job 0 0 5 7 m0057 g0057) :=
ok0038

theorem replay0066 : Checked 0 (job 0 0 6 6 m0066 g0066) :=
(.split .second
ok0039
(.split .first
ok0040
(.split .second
ok0041
ok0042)))

theorem replay0067 : Checked 0 (job 0 0 6 7 m0067 g0067) :=
ok0043

theorem replay0077 : Checked 0 (job 0 0 7 7 m0077 g0077) :=
ok0044

theorem replay0111 : Checked 0 (job 0 1 1 1 m0111 g0111) :=
ok0045

theorem replay0112 : Checked 0 (job 0 1 1 2 m0112 g0112) :=
ok0046

theorem replay0113 : Checked 0 (job 0 1 1 3 m0113 g0113) :=
ok0047

theorem replay0114 : Checked 0 (job 0 1 1 4 m0114 g0114) :=
ok0048

theorem replay0115 : Checked 0 (job 0 1 1 5 m0115 g0115) :=
ok0049

theorem replay0116 : Checked 0 (job 0 1 1 6 m0116 g0116) :=
ok0050

theorem replay0117 : Checked 0 (job 0 1 1 7 m0117 g0117) :=
ok0051

theorem replay0122 : Checked 0 (job 0 1 2 2 m0122 g0122) :=
ok0052

theorem replay0123 : Checked 0 (job 0 1 2 3 m0123 g0123) :=
ok0053

theorem replay0124 : Checked 0 (job 0 1 2 4 m0124 g0124) :=
ok0054

theorem replay0125 : Checked 0 (job 0 1 2 5 m0125 g0125) :=
ok0055

theorem replay0126 : Checked 0 (job 0 1 2 6 m0126 g0126) :=
ok0056

theorem replay0127 : Checked 0 (job 0 1 2 7 m0127 g0127) :=
ok0057

theorem replay0133 : Checked 0 (job 0 1 3 3 m0133 g0133) :=
ok0058

theorem replay0134 : Checked 0 (job 0 1 3 4 m0134 g0134) :=
ok0059

theorem replay0135 : Checked 0 (job 0 1 3 5 m0135 g0135) :=
ok0060

theorem replay0136 : Checked 0 (job 0 1 3 6 m0136 g0136) :=
ok0061

theorem replay0137 : Checked 0 (job 0 1 3 7 m0137 g0137) :=
ok0062

theorem replay0144 : Checked 0 (job 0 1 4 4 m0144 g0144) :=
ok0063

theorem replay0145 : Checked 0 (job 0 1 4 5 m0145 g0145) :=
ok0064

theorem replay0146 : Checked 0 (job 0 1 4 6 m0146 g0146) :=
ok0065

theorem replay0147 : Checked 0 (job 0 1 4 7 m0147 g0147) :=
ok0066

theorem replay0155 : Checked 0 (job 0 1 5 5 m0155 g0155) :=
ok0067

theorem replay0156 : Checked 0 (job 0 1 5 6 m0156 g0156) :=
ok0068

theorem replay0157 : Checked 0 (job 0 1 5 7 m0157 g0157) :=
ok0069

theorem replay0166 : Checked 0 (job 0 1 6 6 m0166 g0166) :=
(.split .second
ok0070
(.split .second
ok0071
(.split .third
ok0072
(.split .first
(.split .second
ok0073
ok0074)
ok0075))))

theorem replay0167 : Checked 0 (job 0 1 6 7 m0167 g0167) :=
ok0076

theorem replay0177 : Checked 0 (job 0 1 7 7 m0177 g0177) :=
ok0077

theorem replay0222 : Checked 0 (job 0 2 2 2 m0222 g0222) :=
ok0078

theorem replay0223 : Checked 0 (job 0 2 2 3 m0223 g0223) :=
ok0079

theorem replay0224 : Checked 0 (job 0 2 2 4 m0224 g0224) :=
ok0080

theorem replay0225 : Checked 0 (job 0 2 2 5 m0225 g0225) :=
ok0081

theorem replay0226 : Checked 0 (job 0 2 2 6 m0226 g0226) :=
ok0082

theorem replay0227 : Checked 0 (job 0 2 2 7 m0227 g0227) :=
ok0083

theorem replay0233 : Checked 0 (job 0 2 3 3 m0233 g0233) :=
ok0084

theorem replay0234 : Checked 0 (job 0 2 3 4 m0234 g0234) :=
ok0085

theorem replay0235 : Checked 0 (job 0 2 3 5 m0235 g0235) :=
ok0086

theorem replay0236 : Checked 0 (job 0 2 3 6 m0236 g0236) :=
ok0087

theorem replay0237 : Checked 0 (job 0 2 3 7 m0237 g0237) :=
ok0088

theorem replay0244 : Checked 0 (job 0 2 4 4 m0244 g0244) :=
ok0089

theorem replay0245 : Checked 0 (job 0 2 4 5 m0245 g0245) :=
ok0090

theorem replay0246 : Checked 0 (job 0 2 4 6 m0246 g0246) :=
ok0091

theorem replay0247 : Checked 0 (job 0 2 4 7 m0247 g0247) :=
ok0092

theorem replay0255 : Checked 0 (job 0 2 5 5 m0255 g0255) :=
ok0093

theorem replay0256 : Checked 0 (job 0 2 5 6 m0256 g0256) :=
ok0094

theorem replay0257 : Checked 0 (job 0 2 5 7 m0257 g0257) :=
ok0095

theorem replay0266 : Checked 0 (job 0 2 6 6 m0266 g0266) :=
ok0096

theorem replay0267 : Checked 0 (job 0 2 6 7 m0267 g0267) :=
ok0097

theorem replay0277 : Checked 0 (job 0 2 7 7 m0277 g0277) :=
ok0098

theorem replay0333 : Checked 0 (job 0 3 3 3 m0333 g0333) :=
ok0099

theorem replay0334 : Checked 0 (job 0 3 3 4 m0334 g0334) :=
ok0100

theorem replay0335 : Checked 0 (job 0 3 3 5 m0335 g0335) :=
ok0101

theorem replay0336 : Checked 0 (job 0 3 3 6 m0336 g0336) :=
ok0102

theorem replay0337 : Checked 0 (job 0 3 3 7 m0337 g0337) :=
ok0103

theorem replay0344 : Checked 0 (job 0 3 4 4 m0344 g0344) :=
ok0104

theorem replay0345 : Checked 0 (job 0 3 4 5 m0345 g0345) :=
ok0105

theorem replay0346 : Checked 0 (job 0 3 4 6 m0346 g0346) :=
ok0106

theorem replay0347 : Checked 0 (job 0 3 4 7 m0347 g0347) :=
ok0107

theorem replay0355 : Checked 0 (job 0 3 5 5 m0355 g0355) :=
ok0108

theorem replay0356 : Checked 0 (job 0 3 5 6 m0356 g0356) :=
ok0109

theorem replay0357 : Checked 0 (job 0 3 5 7 m0357 g0357) :=
ok0110

theorem replay0366 : Checked 0 (job 0 3 6 6 m0366 g0366) :=
ok0111

theorem replay0367 : Checked 0 (job 0 3 6 7 m0367 g0367) :=
ok0112

theorem replay0377 : Checked 0 (job 0 3 7 7 m0377 g0377) :=
ok0113

theorem replay0444 : Checked 0 (job 0 4 4 4 m0444 g0444) :=
ok0114

theorem replay0445 : Checked 0 (job 0 4 4 5 m0445 g0445) :=
ok0115

theorem replay0446 : Checked 0 (job 0 4 4 6 m0446 g0446) :=
ok0116

theorem replay0447 : Checked 0 (job 0 4 4 7 m0447 g0447) :=
ok0117

theorem replay0455 : Checked 0 (job 0 4 5 5 m0455 g0455) :=
ok0118

theorem replay0456 : Checked 0 (job 0 4 5 6 m0456 g0456) :=
ok0119

theorem replay0457 : Checked 0 (job 0 4 5 7 m0457 g0457) :=
ok0120

theorem replay0466 : Checked 0 (job 0 4 6 6 m0466 g0466) :=
ok0121

theorem replay0467 : Checked 0 (job 0 4 6 7 m0467 g0467) :=
ok0122

theorem replay0477 : Checked 0 (job 0 4 7 7 m0477 g0477) :=
ok0123

theorem replay0555 : Checked 0 (job 0 5 5 5 m0555 g0555) :=
ok0124

theorem replay0556 : Checked 0 (job 0 5 5 6 m0556 g0556) :=
ok0125

theorem replay0557 : Checked 0 (job 0 5 5 7 m0557 g0557) :=
ok0126

theorem replay0566 : Checked 0 (job 0 5 6 6 m0566 g0566) :=
ok0127

theorem replay0567 : Checked 0 (job 0 5 6 7 m0567 g0567) :=
ok0128

theorem replay0577 : Checked 0 (job 0 5 7 7 m0577 g0577) :=
ok0129

theorem replay0666 : Checked 0 (job 0 6 6 6 m0666 g0666) :=
(.split .first
ok0130
(.split .second
ok0131
(.split .first
ok0132
(.split .second
ok0133
(.split .third
ok0134
(.split .first
ok0135
(.split .second
ok0136
(.split .third
ok0137
(.split .first
(.split .second
(.split .third
ok0138
(.split .first
ok0139
(.split .second
ok0140
(.split .third
(.split .first
(.split .second
ok0141
(.split .third
ok0142
(.split .first
ok0143
(.split .second
ok0144
(.split .third
ok0145
(.split .first
ok0146
ok0147))))))
(.split .second
ok0148
(.split .third
ok0149
(.split .first
(.split .second
(.split .third
ok0150
(.split .first
(.split .second
ok0151
(.split .third
ok0152
(.split .first
ok0153
(.split .second
ok0154
ok0155))))
(.split .second
ok0156
(.split .third
ok0157
(.split .first
(.split .second
ok0158
(.split .third
ok0159
ok0160))
(.split .second
ok0161
(.split .third
(.split .first
(.split .second
ok0162
ok0163)
ok0164)
(.split .first
(.split .second
ok0165
ok0166)
ok0167))))))))
(.split .third
ok0168
(.split .first
(.split .second
(.split .third
ok0169
(.split .first
(.split .second
ok0170
ok0171)
(.split .second
ok0172
(.split .third
ok0173
ok0174))))
(.split .third
ok0175
(.split .first
ok0176
ok0177)))
(.split .second
(.split .third
ok0178
(.split .first
(.split .second
(.split .third
(.split .first
ok0179
(.split .second
ok0180
ok0181))
(.split .first
ok0182
(.split .second
ok0183
ok0184)))
(.split .third
(.split .first
ok0185
ok0186)
(.split .first
ok0187
(.split .second
ok0188
ok0189))))
(.split .second
(.split .third
(.split .first
(.split .second
ok0190
ok0191)
(.split .second
ok0192
(.split .third
ok0193
ok0194)))
(.split .first
(.split .second
ok0195
ok0196)
(.split .second
ok0197
ok0198)))
(.split .third
(.split .first
ok0199
(.split .second
(.split .third
ok0200
ok0201)
ok0202))
(.split .first
(.split .second
ok0203
ok0204)
(.split .second
ok0205
ok0206))))))
(.split .third
ok0207
(.split .first
(.split .second
(.split .third
ok0208
(.split .first
ok0209
(.split .second
ok0210
ok0211)))
ok0212)
(.split .second
(.split .third
ok0213
(.split .first
(.split .second
ok0214
ok0215)
(.split .second
ok0216
ok0217)))
ok0218)))))))
(.split .second
ok0219
(.split .third
ok0220
(.split .first
(.split .second
(.split .third
ok0221
(.split .first
(.split .second
(.split .third
(.split .first
(.split .second
(.split .third
ok0222
ok0223)
(.split .third
ok0224
(.split .first
ok0225
ok0226)))
(.split .second
ok0227
(.split .third
ok0228
(.split .first
ok0229
ok0230))))
(.split .first
(.split .second
ok0231
(.split .third
ok0232
ok0233))
(.split .second
ok0234
(.split .third
ok0235
ok0236))))
(.split .third
(.split .first
(.split .second
(.split .third
ok0237
(.split .first
ok0238
ok0239))
ok0240)
(.split .second
(.split .third
ok0241
(.split .first
(.split .second
ok0242
ok0243)
(.split .second
ok0244
ok0245)))
(.split .third
ok0246
(.split .first
ok0247
ok0248))))
(.split .first
(.split .second
(.split .third
(.split .first
ok0249
ok0250)
ok0251)
(.split .third
ok0252
ok0253))
(.split .second
(.split .third
(.split .first
ok0254
ok0255)
ok0256)
(.split .third
(.split .first
ok0257
ok0258)
ok0259)))))
(.split .second
ok0260
(.split .third
(.split .first
(.split .second
(.split .third
ok0261
(.split .first
(.split .second
ok0262
ok0263)
ok0264))
(.split .third
ok0265
(.split .first
ok0266
ok0267)))
ok0268)
(.split .first
(.split .second
(.split .third
(.split .first
ok0269
ok0270)
ok0271)
(.split .third
(.split .first
ok0272
ok0273)
ok0274))
(.split .second
ok0275
(.split .third
ok0276
ok0277)))))))
(.split .third
ok0278
(.split .first
(.split .second
(.split .third
ok0279
(.split .first
(.split .second
ok0280
ok0281)
(.split .second
(.split .third
ok0282
ok0283)
ok0284)))
(.split .third
ok0285
(.split .first
ok0286
ok0287)))
(.split .second
(.split .third
ok0288
(.split .first
(.split .second
(.split .third
ok0289
ok0290)
ok0291)
(.split .second
(.split .third
ok0292
ok0293)
ok0294)))
(.split .third
ok0295
(.split .first
ok0296
ok0297))))))
(.split .second
ok0298
(.split .third
ok0299
(.split .first
(.split .second
(.split .third
ok0300
(.split .first
(.split .second
ok0301
ok0302)
ok0303))
(.split .third
ok0304
(.split .first
ok0305
ok0306)))
ok0307))))))))))
(.split .first
(.split .second
ok0308
(.split .third
(.split .first
ok0309
(.split .second
ok0310
(.split .third
(.split .first
ok0311
ok0312)
ok0313)))
ok0314))
(.split .second
ok0315
(.split .third
(.split .first
(.split .second
(.split .third
(.split .first
(.split .second
ok0316
(.split .third
ok0317
ok0318))
(.split .second
ok0319
(.split .third
(.split .first
ok0320
ok0321)
ok0322)))
ok0323)
(.split .third
(.split .first
(.split .second
(.split .third
(.split .first
ok0324
ok0325)
ok0326)
(.split .third
(.split .first
ok0327
ok0328)
ok0329))
(.split .second
(.split .third
(.split .first
(.split .second
ok0330
ok0331)
(.split .second
(.split .third
ok0332
ok0333)
(.split .third
(.split .first
ok0334
ok0335)
ok0336)))
ok0337)
(.split .third
(.split .first
(.split .second
ok0338
ok0339)
(.split .second
(.split .third
ok0340
ok0341)
ok0342))
ok0343)))
ok0344))
(.split .second
ok0345
(.split .third
(.split .first
(.split .second
(.split .third
(.split .first
(.split .second
(.split .third
(.split .first
ok0346
ok0347)
ok0348)
(.split .third
(.split .first
ok0349
ok0350)
ok0351))
(.split .second
ok0352
(.split .third
(.split .first
ok0353
ok0354)
ok0355)))
ok0356)
(.split .third
(.split .first
(.split .second
(.split .third
(.split .first
ok0357
ok0358)
ok0359)
ok0360)
(.split .second
(.split .third
(.split .first
ok0361
ok0362)
ok0363)
ok0364))
ok0365))
(.split .second
ok0366
(.split .third
(.split .first
(.split .second
ok0367
ok0368)
ok0369)
ok0370)))
ok0371)))
ok0372)))))))
(.split .third
ok0373
(.split .first
ok0374
(.split .second
(.split .third
(.split .first
ok0375
(.split .second
(.split .third
ok0376
(.split .first
ok0377
ok0378))
ok0379))
(.split .first
(.split .second
(.split .third
(.split .first
ok0380
(.split .second
ok0381
ok0382))
ok0383)
ok0384)
(.split .second
(.split .third
(.split .first
(.split .second
(.split .third
(.split .first
(.split .second
ok0385
ok0386)
(.split .second
(.split .third
(.split .first
ok0387
ok0388)
ok0389)
ok0390))
ok0391)
ok0392)
(.split .second
(.split .third
(.split .first
(.split .second
(.split .third
(.split .first
ok0393
ok0394)
ok0395)
ok0396)
(.split .second
(.split .third
(.split .first
ok0397
ok0398)
ok0399)
ok0400))
ok0401)
ok0402))
ok0403)
ok0404)))
ok0405))))
(.split .second
ok0406
(.split .third
ok0407
(.split .first
(.split .second
(.split .third
ok0408
(.split .first
(.split .second
(.split .third
(.split .first
(.split .second
(.split .third
(.split .first
(.split .second
(.split .third
ok0409
ok0410)
ok0411)
ok0412)
ok0413)
ok0414)
ok0415)
ok0416)
(.split .third
ok0417
ok0418))
ok0419))
(.split .third
ok0420
(.split .first
ok0421
ok0422)))
(.split .second
ok0423
(.split .third
ok0424
(.split .first
(.split .second
ok0425
ok0426)
(.split .second
ok0427
(.split .third
ok0428
(.split .first
(.split .second
ok0429
ok0430)
(.split .second
ok0431
(.split .third
ok0432
(.split .first
ok0433
(.split .second
ok0434
(.split .third
ok0435
(.split .first
ok0436
(.split .second
ok0437
(.split .third
ok0438
(.split .first
ok0439
(.split .second
ok0440
(.split .third
ok0441
(.split .first
ok0442
(.split .second
ok0443
(.split .third
ok0444
(.split .first
ok0445
ok0446)))))))))))))))))))))))))))))))))

theorem replay0667 : Checked 0 (job 0 6 6 7 m0667 g0667) :=
(.split .first
ok0447
(.split .second
ok0448
(.split .first
ok0449
(.split .second
ok0450
(.split .first
ok0451
(.split .second
ok0452
(.split .first
ok0453
(.split .second
ok0454
(.split .first
ok0455
(.split .second
ok0456
(.split .first
ok0457
(.split .second
ok0458
(.split .first
ok0459
ok0460)))))))))))))

theorem replay0677 : Checked 0 (job 0 6 7 7 m0677 g0677) :=
ok0461

theorem replay0777 : Checked 0 (job 0 7 7 7 m0777 g0777) :=
ok0462

theorem replay1000 : Checked 1 (job 1 0 0 0 m1000 g1000) :=
(.split .first
(.split .second
(.split .first
(.split .second
(.split .third
ok0463
(.split .first
ok0464
(.split .second
ok0465
(.split .third
ok0466
ok0467))))
ok0468)
(.split .second
ok0469
(.split .third
(.split .first
ok0470
ok0471)
(.split .first
ok0472
ok0473))))
(.split .first
(.split .second
(.split .third
ok0474
(.split .first
ok0475
(.split .second
(.split .third
ok0476
(.split .first
ok0477
ok0478))
(.split .third
ok0479
ok0480))))
ok0481)
(.split .second
(.split .third
ok0482
ok0483)
ok0484)))
(.split .second
ok0485
(.split .first
(.split .second
(.split .third
ok0486
(.split .first
(.split .second
ok0487
ok0488)
ok0489))
ok0490)
(.split .second
ok0491
(.split .third
ok0492
(.split .first
ok0493
(.split .second
ok0494
(.split .third
ok0495
(.split .first
ok0496
(.split .second
ok0497
(.split .third
ok0498
(.split .first
ok0499
(.split .second
ok0500
(.split .third
ok0501
(.split .first
(.split .second
(.split .third
ok0502
(.split .first
(.split .second
(.split .third
(.split .first
(.split .second
ok0503
ok0504)
ok0505)
ok0506)
ok0507)
ok0508))
ok0509)
(.split .second
ok0510
(.split .third
ok0511
(.split .first
ok0512
ok0513))))))))))))))))))

theorem replay1001 : Checked 1 (job 1 0 0 1 m1001 g1001) :=
(.split .first
(.split .second
(.split .first
(.split .second
ok0514
(.split .first
(.split .second
(.split .first
ok0515
ok0516)
ok0517)
ok0518))
ok0519)
(.split .first
ok0520
(.split .second
ok0521
(.split .first
(.split .second
ok0522
(.split .first
ok0523
(.split .second
ok0524
(.split .first
ok0525
ok0526))))
ok0527))))
(.split .second
ok0528
(.split .first
ok0529
(.split .second
ok0530
(.split .first
ok0531
(.split .second
ok0532
(.split .first
ok0533
(.split .second
ok0534
(.split .first
ok0535
(.split .second
ok0536
(.split .first
ok0537
(.split .second
ok0538
(.split .third
(.split .first
ok0539
(.split .second
ok0540
(.split .third
(.split .first
ok0541
ok0542)
ok0543)))
ok0544)))))))))))))

theorem replay1011 : Checked 1 (job 1 0 1 1 m1011 g1011) :=
(.split .first
(.split .first
ok0545
(.split .first
(.split .first
ok0546
(.split .first
ok0547
(.split .second
(.split .first
(.split .second
(.split .third
(.split .first
(.split .second
(.split .third
(.split .first
ok0548
ok0549)
ok0550)
ok0551)
ok0552)
ok0553)
ok0554)
ok0555)
ok0556)))
ok0557))
(.split .first
ok0558
(.split .first
ok0559
(.split .first
ok0560
(.split .first
ok0561
(.split .second
(.split .first
ok0562
(.split .second
(.split .third
(.split .first
ok0563
(.split .second
(.split .third
(.split .first
ok0564
(.split .second
(.split .third
(.split .first
ok0565
(.split .second
(.split .third
(.split .first
ok0566
(.split .second
(.split .third
(.split .first
ok0567
(.split .second
ok0568
(.split .third
ok0569
(.split .first
ok0570
ok0571))))
ok0572)
(.split .third
(.split .first
ok0573
(.split .second
(.split .third
ok0574
(.split .first
ok0575
(.split .second
(.split .third
(.split .first
ok0576
(.split .second
ok0577
ok0578))
ok0579)
ok0580)))
ok0581))
ok0582)))
ok0583)
ok0584))
ok0585)
ok0586))
ok0587)
ok0588))
ok0589)
ok0590))
ok0591))))))

theorem replay1111 : Checked 1 (job 1 1 1 1 m1111 g1111) :=
(.split .first
(.split .second
(.split .first
(.split .second
(.split .third
(.split .first
(.split .second
(.split .third
(.split .first
(.split .second
(.split .third
(.split .first
(.split .second
(.split .third
(.split .first
(.split .second
(.split .third
(.split .first
(.split .second
ok0592
ok0593)
ok0594)
ok0595)
(.split .third
(.split .first
(.split .second
(.split .third
ok0596
(.split .first
(.split .second
ok0597
ok0598)
ok0599))
ok0600)
ok0601)
ok0602))
ok0603)
ok0604)
ok0605)
ok0606)
ok0607)
ok0608)
ok0609)
ok0610)
ok0611)
ok0612)
ok0613)
ok0614)
ok0615)
ok0616)
ok0617)

theorem replay2000 : Checked 2 (job 2 0 0 0 m2000 g2000) :=
(.split .first
(.split .second
(.split .first
ok0618
ok0619)
ok0620)
ok0621)

theorem replay2001 : Checked 2 (job 2 0 0 1 m2001 g2001) :=
ok0622

theorem replay2011 : Checked 2 (job 2 0 1 1 m2011 g2011) :=
ok0623

theorem replay2111 : Checked 2 (job 2 1 1 1 m2111 g2111) :=
(.split .first
(.split .second
(.split .first
(.split .second
ok0624
ok0625)
ok0626)
ok0627)
ok0628)

end SpherePacking7.TCheck
