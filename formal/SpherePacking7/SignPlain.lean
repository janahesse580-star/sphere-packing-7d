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

def certPlain := IntPoly.scale (-1) plain

private theorem part0 : Good certPlain 1638400 18579456 24140352 :=
  verify (by decide) [2696192, 1348096, 674048, 674048, 168512] (by decide +kernel)

private theorem part1 : Good certPlain 1638400 24140352 24519504 :=
  verify (by decide) [168512, 84256, 84256, 21064, 21064] (by decide +kernel)

private theorem part2 : Good certPlain 1638400 24519504 24553733 :=
  verify (by decide) [10532, 10532, 5266, 5266, 2633] (by decide +kernel)

private theorem part3 : Good certPlain 1638400 24553733 25319936 :=
  verify (by decide) [2633, 2633, 2633, 84256, 674048] (by decide +kernel)

private theorem part4 : Good certPlain 1638400 25319936 36441728 :=
  verify (by decide) [1348096, 2696192, 5392384, 1348096, 337024] (by decide +kernel)

private theorem part5 : Good certPlain 1638400 36441728 37052584 :=
  verify (by decide) [337024, 168512, 42128, 42128, 21064] (by decide +kernel)

private theorem part6 : Good certPlain 1638400 37052584 37105244 :=
  verify (by decide) [21064, 10532, 5266, 5266, 10532] (by decide +kernel)

private theorem part7 : Good certPlain 1638400 37105244 48237568 :=
  verify (by decide) [10532, 337024, 2696192, 5392384, 2696192] (by decide +kernel)

private theorem part8 : Good certPlain 1638400 48237568 50259712 :=
  verify (by decide) [1348096, 337024, 168512, 84256, 84256] (by decide +kernel)

private theorem part9 : Good certPlain 1638400 50259712 50386096 :=
  verify (by decide) [42128, 21064, 21064, 21064, 21064] (by decide +kernel)

private theorem part10 : Good certPlain 1638400 50386096 64414720 :=
  verify (by decide) [42128, 168512, 337024, 10784768, 2696192] (by decide +kernel)

private theorem part11 : Good certPlain 1638400 64414720 66689632 :=
  verify (by decide) [1348096, 337024, 337024, 168512, 84256] (by decide +kernel)

private theorem part12 : Good certPlain 1638400 66689632 83288064 :=
  verify (by decide) [42128, 42128, 337024, 5392384, 10784768] (by decide +kernel)

private theorem part13 : Good certPlain 1638400 83288064 104857600 :=
  verify (by decide) [21569536] (by decide +kernel)

private theorem bounded : Good certPlain 1638400 18579456 104857600 :=
  join part0 (join part1 (join part2 (join part3 (join part4 (join part5 (join part6 (join part7 (join part8 (join part9 (join part10 (join part11 (join part12 (part13)))))))))))))

theorem signPlain (x : ℝ) (hx : 567/50 ≤ x) : 0 < value certPlain x := by
  rcases le_total x 64 with h|h
  · apply bounded
    · push_cast
      linarith
    · push_cast
      linarith
  · exact ray (a:=64) (by decide +kernel) (by decide +kernel) x (by push_cast; exact h)

end SpherePacking7.Spectral
