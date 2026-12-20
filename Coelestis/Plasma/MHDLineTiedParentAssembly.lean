import Coelestis.Plasma.MHDLineTiedCoercivity
set_option autoImplicit false
namespace Coelestis.Plasma
/-- PL-10 parent-level line-tied coercivity assembly. -/
theorem mhd_line_tied_parent_assembly (L T₀ : ℝ) (hL : 0 < L) (hT₀ : 0 < T₀)
    (u du T : ℝ → ℝ) (hu : ∀ x, HasDerivAt u (du x) x)
    (hdu : Continuous du) (hT : Continuous T) (h0 : u 0 = 0)
    (hTmin : ∀ x ∈ Set.Icc 0 L, T₀ ≤ T x) :
    T₀ * (∫ x in (0 : ℝ)..L, u x ^ 2) ≤
      L ^ 2 * ∫ x in (0 : ℝ)..L, T x * du x ^ 2 :=
  mhd_line_tied_coercivity L T₀ hL hT₀ u du T hu hdu hT h0 hTmin
end Coelestis.Plasma
