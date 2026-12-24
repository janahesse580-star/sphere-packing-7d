module

public import SpherePacking7.PWork18
public import SpherePacking7.PWork19
public import SpherePacking7.PWork20
public import SpherePacking7.PWork21

/-! Join the locally verified pair comparisons at each root. -/

@[expose] public section

namespace SpherePacking7.PCheck

open Net

set_option Elab.async false
set_option maxRecDepth 50000
set_option maxHeartbeats 0


theorem replay0000 : Checked dim0000 0 init0000 :=
ok0000

theorem replay0001 : Checked dim0001 0 init0001 :=
ok0001

theorem replay0010 : Checked dim0010 1 init0010 :=
ok0002

theorem replay0020 : Checked dim0020 2 init0020 :=
ok0003

theorem replay0030 : Checked dim0030 3 init0030 :=
ok0004

theorem replay0040 : Checked dim0040 4 init0040 :=
(.split .third
ok0005
(.split .third
ok0006
(.split .third
ok0007
(.split .third
(.split .third
ok0008
ok0009)
ok0010))))

theorem replay0041 : Checked dim0041 4 init0041 :=
(.split .third
(.split .third
ok0011
ok0012)
ok0013)

theorem replay0042 : Checked dim0042 4 init0042 :=
ok0014

theorem replay0043 : Checked dim0043 4 init0043 :=
ok0015

theorem replay0044 : Checked dim0044 4 init0044 :=
ok0016

theorem replay0045 : Checked dim0045 4 init0045 :=
ok0017

theorem replay0046 : Checked dim0046 4 init0046 :=
ok0018

theorem replay0100 : Checked dim0100 0 init0100 :=
ok0019

theorem replay0101 : Checked dim0101 0 init0101 :=
(.split .second
(.split .second
ok0020
(.split .second
ok0021
ok0022))
ok0023)

theorem replay0110 : Checked dim0110 1 init0110 :=
ok0024

theorem replay0111 : Checked dim0111 1 init0111 :=
ok0025

theorem replay0120 : Checked dim0120 2 init0120 :=
ok0026

theorem replay0130 : Checked dim0130 3 init0130 :=
ok0027

theorem replay0140 : Checked dim0140 4 init0140 :=
(.split .third
(.split .third
ok0028
(.split .third
(.split .second
(.split .third
ok0029
(.split .second
(.split .third
ok0030
(.split .second
(.split .third
ok0031
ok0032)
(.split .third
ok0033
ok0034)))
(.split .third
ok0035
(.split .second
(.split .third
ok0036
ok0037)
(.split .third
ok0038
ok0039)))))
(.split .third
ok0040
(.split .second
(.split .third
ok0041
(.split .second
ok0042
ok0043))
(.split .third
ok0044
(.split .second
ok0045
ok0046)))))
(.split .second
(.split .third
(.split .second
(.split .third
(.split .second
ok0047
ok0048)
ok0049)
(.split .third
ok0050
ok0051))
ok0052)
(.split .third
(.split .second
(.split .third
ok0053
ok0054)
(.split .third
(.split .second
ok0055
(.split .third
ok0056
ok0057))
ok0058))
ok0059))))
(.split .third
ok0060
(.split .third
(.split .second
ok0061
ok0062)
ok0063)))

theorem replay0200 : Checked dim0200 0 init0200 :=
(.split .second
ok0064
ok0065)

theorem replay0210 : Checked dim0210 1 init0210 :=
ok0066

theorem replay0211 : Checked dim0211 1 init0211 :=
ok0067

theorem replay0220 : Checked dim0220 2 init0220 :=
ok0068

theorem replay0221 : Checked dim0221 2 init0221 :=
ok0069

theorem replay0230 : Checked dim0230 3 init0230 :=
ok0070

theorem replay0240 : Checked dim0240 4 init0240 :=
(.split .third
(.split .third
ok0071
(.split .second
(.split .third
(.split .second
(.split .third
ok0072
(.split .second
(.split .third
ok0073
(.split .second
ok0074
ok0075))
ok0076))
ok0077)
ok0078)
(.split .third
(.split .second
ok0079
(.split .third
ok0080
(.split .second
ok0081
(.split .third
ok0082
(.split .second
ok0083
ok0084)))))
(.split .second
ok0085
(.split .third
(.split .second
ok0086
(.split .third
ok0087
ok0088))
ok0089)))))
ok0090)

theorem replay0300 : Checked dim0300 0 init0300 :=
(.split .second
ok0091
(.split .second
(.split .second
ok0092
ok0093)
ok0094))

theorem replay0310 : Checked dim0310 1 init0310 :=
ok0095

theorem replay0320 : Checked dim0320 2 init0320 :=
ok0096

theorem replay0321 : Checked dim0321 2 init0321 :=
ok0097

theorem replay0330 : Checked dim0330 3 init0330 :=
ok0098

theorem replay0340 : Checked dim0340 4 init0340 :=
(.split .third
(.split .third
(.split .second
ok0099
(.split .third
(.split .second
ok0100
(.split .third
(.split .second
ok0101
(.split .third
(.split .second
ok0102
ok0103)
ok0104))
ok0105))
ok0106))
(.split .second
ok0107
(.split .third
(.split .second
ok0108
(.split .third
ok0109
(.split .second
(.split .third
ok0110
(.split .second
ok0111
(.split .third
ok0112
(.split .second
ok0113
ok0114))))
(.split .third
ok0115
(.split .second
(.split .third
ok0116
(.split .second
ok0117
ok0118))
ok0119)))))
(.split .second
ok0120
(.split .third
(.split .second
(.split .third
(.split .second
ok0121
ok0122)
ok0123)
(.split .third
(.split .second
(.split .third
(.split .second
ok0124
ok0125)
ok0126)
(.split .third
(.split .second
ok0127
ok0128)
(.split .second
ok0129
ok0130)))
(.split .second
ok0131
(.split .third
(.split .second
ok0132
ok0133)
ok0134))))
(.split .second
ok0135
(.split .third
(.split .second
ok0136
ok0137)
(.split .second
ok0138
ok0139))))))))
(.split .third
(.split .second
(.split .third
ok0140
(.split .second
(.split .third
ok0141
(.split .second
ok0142
ok0143))
(.split .third
ok0144
(.split .second
ok0145
(.split .third
ok0146
ok0147)))))
(.split .third
(.split .second
ok0148
(.split .third
(.split .second
ok0149
(.split .third
ok0150
ok0151))
(.split .second
ok0152
(.split .third
ok0153
ok0154))))
(.split .second
(.split .third
ok0155
(.split .second
(.split .third
ok0156
(.split .second
(.split .third
ok0157
ok0158)
(.split .third
ok0159
ok0160)))
(.split .third
ok0161
(.split .second
(.split .third
ok0162
ok0163)
(.split .third
ok0164
(.split .second
ok0165
ok0166))))))
(.split .third
(.split .second
ok0167
(.split .third
ok0168
ok0169))
(.split .second
(.split .third
ok0170
(.split .second
(.split .third
ok0171
(.split .second
ok0172
ok0173))
(.split .third
ok0174
(.split .second
ok0175
ok0176))))
(.split .third
(.split .second
ok0177
ok0178)
(.split .second
(.split .third
ok0179
ok0180)
ok0181)))))))
(.split .second
ok0182
(.split .third
(.split .second
ok0183
(.split .third
(.split .second
ok0184
ok0185)
ok0186))
ok0187))))

theorem replay1100 : Checked dim1100 0 init1100 :=
(.split .first
(.split .second
(.split .first
(.split .second
ok0188
ok0189)
ok0190)
ok0191)
(.split .second
ok0192
(.split .first
ok0193
(.split .second
ok0194
ok0195))))

theorem replay1110 : Checked dim1110 1 init1110 :=
ok0196

theorem replay1111 : Checked dim1111 1 init1111 :=
(.split .first
(.split .second
(.split .first
ok0197
ok0198)
ok0199)
(.split .second
ok0200
(.split .first
ok0201
ok0202)))

theorem replay1120 : Checked dim1120 2 init1120 :=
ok0203

theorem replay1130 : Checked dim1130 3 init1130 :=
ok0204

theorem replay1140 : Checked dim1140 4 init1140 :=
ok0205

theorem replay1200 : Checked dim1200 0 init1200 :=
ok0206

theorem replay1210 : Checked dim1210 1 init1210 :=
ok0207

theorem replay1211 : Checked dim1211 1 init1211 :=
ok0208

theorem replay1220 : Checked dim1220 2 init1220 :=
ok0209

theorem replay1221 : Checked dim1221 2 init1221 :=
ok0210

theorem replay1230 : Checked dim1230 3 init1230 :=
ok0211

theorem replay1240 : Checked dim1240 4 init1240 :=
ok0212

theorem replay1300 : Checked dim1300 0 init1300 :=
ok0213

theorem replay1310 : Checked dim1310 1 init1310 :=
ok0214

theorem replay1320 : Checked dim1320 2 init1320 :=
ok0215

theorem replay1321 : Checked dim1321 2 init1321 :=
ok0216

theorem replay1330 : Checked dim1330 3 init1330 :=
ok0217

theorem replay1331 : Checked dim1331 3 init1331 :=
ok0218

theorem replay1340 : Checked dim1340 4 init1340 :=
ok0219

theorem replay2200 : Checked dim2200 0 init2200 :=
ok0220

theorem replay2210 : Checked dim2210 1 init2210 :=
ok0221

theorem replay2220 : Checked dim2220 2 init2220 :=
ok0222

theorem replay2221 : Checked dim2221 2 init2221 :=
ok0223

theorem replay2230 : Checked dim2230 3 init2230 :=
ok0224

theorem replay2240 : Checked dim2240 4 init2240 :=
(.split .third
(.split .third
ok0225
(.split .first
ok0226
ok0227))
ok0228)

theorem replay2300 : Checked dim2300 0 init2300 :=
ok0229

theorem replay2310 : Checked dim2310 1 init2310 :=
ok0230

theorem replay2320 : Checked dim2320 2 init2320 :=
ok0231

theorem replay2321 : Checked dim2321 2 init2321 :=
ok0232

theorem replay2330 : Checked dim2330 3 init2330 :=
(.split .first
(.split .second
ok0233
(.split .first
(.split .second
ok0234
(.split .third
(.split .first
ok0235
ok0236)
ok0237))
(.split .second
ok0238
(.split .third
ok0239
(.split .first
ok0240
(.split .second
ok0241
(.split .third
(.split .first
ok0242
ok0243)
ok0244)))))))
(.split .second
ok0245
(.split .first
(.split .second
ok0246
(.split .third
ok0247
(.split .first
(.split .second
ok0248
(.split .third
(.split .first
ok0249
(.split .second
ok0250
(.split .third
(.split .first
ok0251
ok0252)
ok0253)))
ok0254))
(.split .second
ok0255
(.split .third
(.split .first
(.split .second
ok0256
(.split .third
(.split .first
ok0257
ok0258)
ok0259))
(.split .second
ok0260
(.split .third
ok0261
(.split .first
ok0262
(.split .second
ok0263
(.split .third
ok0264
ok0265))))))
ok0266)))))
(.split .second
ok0267
(.split .third
ok0268
(.split .first
(.split .second
ok0269
(.split .third
(.split .first
(.split .second
ok0270
(.split .third
ok0271
(.split .first
(.split .second
ok0272
(.split .third
(.split .first
ok0273
ok0274)
ok0275))
(.split .second
ok0276
(.split .third
(.split .first
ok0277
ok0278)
ok0279)))))
(.split .second
ok0280
(.split .third
ok0281
(.split .first
ok0282
ok0283))))
ok0284))
(.split .second
ok0285
(.split .third
(.split .first
(.split .second
ok0286
(.split .third
ok0287
(.split .first
ok0288
ok0289)))
(.split .second
ok0290
(.split .third
ok0291
(.split .first
ok0292
ok0293))))
ok0294))))))))

theorem replay2331 : Checked dim2331 3 init2331 :=
ok0295

theorem replay2340 : Checked dim2340 4 init2340 :=
(.split .third
ok0296
ok0297)

theorem replay3300 : Checked dim3300 0 init3300 :=
ok0298

theorem replay3310 : Checked dim3310 1 init3310 :=
ok0299

theorem replay3320 : Checked dim3320 2 init3320 :=
(.split .first
ok0300
(.split .second
ok0301
ok0302))

theorem replay3330 : Checked dim3330 3 init3330 :=
(.split .first
ok0303
(.split .second
ok0304
(.split .first
ok0305
(.split .second
ok0306
(.split .first
ok0307
ok0308)))))

theorem replay3331 : Checked dim3331 3 init3331 :=
ok0309

theorem replay3340 : Checked dim3340 4 init3340 :=
ok0310

end SpherePacking7.PCheck
