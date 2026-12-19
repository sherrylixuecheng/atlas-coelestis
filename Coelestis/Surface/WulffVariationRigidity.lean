import Mathlib

/-!
# SF-09 · From first-variation equality to Brunn–Minkowski equality

For a volume-matched convex competitor, assume the cube root of outer
parallel volume is concave in the offset and lies above its
Brunn–Minkowski affine lower bound. Its one-sided derivative is the
same as that lower bound exactly in the equality case. Concavity then
forces equality at every positive offset. The geometric
Brunn–Minkowski equality theorem and its hypotheses remain separate.
-/

set_option autoImplicit false

namespace Coelestis.Surface

open Set Filter Topology
/-- Concavity converts matching initial slope to equality at each positive offset. -/
theorem wulff_variation_rigidity (f : ℝ → ℝ) (m : ℝ)
    (hConc : ConcaveOn ℝ (Ici 0) f)
    (hDeriv : HasDerivWithinAt f m (Ici 0) 0)
    (hLower : ∀ t > 0, f 0 + m * t ≤ f t) (t : ℝ) (ht : 0 < t) :
    f t = f 0 + m * t := by
  let q := (f t - f 0) / t
  have hSlope := hasDerivWithinAt_iff_tendsto_slope.mp
    (hDeriv.mono (show Ioo 0 t ⊆ Ici 0 from fun _ hs => hs.1.le))
  have hSet : Ioo 0 t \ {(0 : ℝ)} = Ioo 0 t := by
    ext s
    constructor
    · exact fun hs => hs.1
    · exact fun hs => ⟨hs, by simpa using hs.1.ne'⟩
  rw [hSet] at hSlope
  have hUpper : q ≤ m := by
    letI : NeBot (𝓝[Ioo (0 : ℝ) t] 0) := by
      rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ioo ht.ne]
      exact ⟨le_rfl, ht.le⟩
    refine ge_of_tendsto hSlope ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hratio0 : 0 ≤ s / t := div_nonneg hs.1.le ht.le
    have hratio1 : s / t ≤ 1 := (div_le_iff₀ ht).2 (by simpa using hs.2.le)
    have h := hConc.2 (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl)
      (show t ∈ Ici 0 from ht.le) (sub_nonneg.mpr hratio1) hratio0
      (sub_add_cancel 1 (s / t))
    simp only [smul_eq_mul, mul_zero, zero_add, div_mul_cancel₀ _ ht.ne'] at h
    rw [slope_def_field, sub_zero]
    apply (le_div_iff₀ hs.1).2
    dsimp [q]
    rw [show (f t - f 0) / t * s =
        (1 - s / t) * f 0 + (s / t) * f t - f 0 by ring]
    exact sub_le_sub_right h (f 0)
  have hUpper' := (div_le_iff₀ ht).1 hUpper
  linarith [hLower t ht]

end Coelestis.Surface
