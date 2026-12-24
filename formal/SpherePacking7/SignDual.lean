module

public import SpherePacking7.Strips
public import SpherePacking7.LagData

/-! Exact sign on a closed half-line. Small strips share their endpoints.
On [64,∞) all the translated coefficients are strictly positive. -/

@[expose] public section
namespace SpherePacking7.Spectral
open IntPoly
set_option maxRecDepth 6000
set_option maxHeartbeats 8000000

def certDual := dual

private theorem part0 : Good certDual 262144 0 1114112 :=
  verify (by decide) [524288, 262144, 131072, 131072, 65536] (by decide +kernel)

private theorem part1 : Good certDual 262144 1114112 1253376 :=
  verify (by decide) [65536, 32768, 16384, 16384, 8192] (by decide +kernel)

private theorem part2 : Good certDual 262144 1253376 1270784 :=
  verify (by decide) [8192, 4096, 2048, 2048, 1024] (by decide +kernel)

private theorem part3 : Good certDual 262144 1270784 1272256 :=
  verify (by decide) [512, 512, 256, 128, 64] (by decide +kernel)

private theorem part4 : Good certDual 262144 1272256 1310720 :=
  verify (by decide) [64, 512, 1024, 4096, 32768] (by decide +kernel)

private theorem part5 : Good certDual 262144 1310720 2555904 :=
  verify (by decide) [262144, 524288, 262144, 131072, 65536] (by decide +kernel)

private theorem part6 : Good certDual 262144 2555904 2621440 :=
  verify (by decide) [32768, 16384, 8192, 4096, 4096] (by decide +kernel)

private theorem part7 : Good certDual 262144 2621440 2626304 :=
  verify (by decide) [2048, 1024, 1024, 512, 256] (by decide +kernel)

private theorem part8 : Good certDual 262144 2626304 2627584 :=
  verify (by decide) [128, 128, 256, 256, 512] (by decide +kernel)

private theorem part9 : Good certDual 262144 2627584 2752512 :=
  verify (by decide) [2048, 8192, 16384, 32768, 65536] (by decide +kernel)

private theorem part10 : Good certDual 262144 2752512 3866624 :=
  verify (by decide) [131072, 262144, 524288, 131072, 65536] (by decide +kernel)

private theorem part11 : Good certDual 262144 3866624 3930112 :=
  verify (by decide) [32768, 16384, 8192, 4096, 2048] (by decide +kernel)

private theorem part12 : Good certDual 262144 3930112 3940352 :=
  verify (by decide) [2048, 1024, 1024, 2048, 4096] (by decide +kernel)

private theorem part13 : Good certDual 262144 3940352 4194304 :=
  verify (by decide) [8192, 16384, 32768, 65536, 131072] (by decide +kernel)

private theorem part14 : Good certDual 262144 4194304 5341184 :=
  verify (by decide) [524288, 262144, 262144, 65536, 32768] (by decide +kernel)

private theorem part15 : Good certDual 262144 5341184 5376000 :=
  verify (by decide) [16384, 8192, 4096, 4096, 2048] (by decide +kernel)

private theorem part16 : Good certDual 262144 5376000 5406720 :=
  verify (by decide) [2048, 2048, 2048, 8192, 16384] (by decide +kernel)

private theorem part17 : Good certDual 262144 5406720 6553600 :=
  verify (by decide) [32768, 65536, 262144, 524288, 262144] (by decide +kernel)

private theorem part18 : Good certDual 262144 6553600 6946816 :=
  verify (by decide) [262144, 65536, 32768, 16384, 16384] (by decide +kernel)

private theorem part19 : Good certDual 262144 6946816 7012352 :=
  verify (by decide) [8192, 4096, 4096, 16384, 32768] (by decide +kernel)

private theorem part20 : Good certDual 262144 7012352 8650752 :=
  verify (by decide) [65536, 262144, 1048576, 131072, 131072] (by decide +kernel)

private theorem part21 : Good certDual 262144 8650752 8749056 :=
  verify (by decide) [32768, 16384, 16384, 16384, 16384] (by decide +kernel)

private theorem part22 : Good certDual 262144 8749056 11010048 :=
  verify (by decide) [32768, 131072, 524288, 1048576, 524288] (by decide +kernel)

private theorem part23 : Good certDual 262144 11010048 11534336 :=
  verify (by decide) [131072, 65536, 32768, 32768, 262144] (by decide +kernel)

private theorem part24 : Good certDual 262144 11534336 16777216 :=
  verify (by decide) [1048576, 4194304] (by decide +kernel)

private theorem bounded : Good certDual 262144 0 16777216 :=
  join part0 (join part1 (join part2 (join part3 (join part4 (join part5 (join part6 (join part7 (join part8 (join part9 (join part10 (join part11 (join part12 (join part13 (join part14 (join part15 (join part16 (join part17 (join part18 (join part19 (join part20 (join part21 (join part22 (join part23 (part24))))))))))))))))))))))))

theorem signDual (x : ℝ) (hx : 0 ≤ x) : 0 < value certDual x := by
  rcases le_total x 64 with h|h
  · apply bounded
    · push_cast
      linarith
    · push_cast
      linarith
  · exact ray (a:=64) (by decide +kernel) (by decide +kernel) x (by push_cast; exact h)

end SpherePacking7.Spectral
