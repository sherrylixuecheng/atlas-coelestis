import Coelestis.SoftMatter.PercusYevickCoreMoment

open Coelestis.SoftMatter

example (r : ℝ) : percusYevickCore 0 r = -1 := by norm_num [percusYevickCore]

example : (1 : ℝ) - 24 * (1 / 2) * (∫ r in (0 : ℝ)..1, r^2 * percusYevickCore (1 / 2) r) = 64 := by
  convert percusYevick_inverse_compressibility (1 / 2) (by norm_num) using 1 <;> norm_num
