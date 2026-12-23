import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Unique Fermi level from nondegenerate carrier neutrality (MR-25)

In the fully ionized nondegenerate model, electron and hole densities are
nᵢ exp((E−Eᵢ)/θ) and nᵢ exp((Eᵢ−E)/θ), with θ = kBT > 0. Here N is
the donor density minus the acceptor density. Their difference is strictly
increasing. The positive quadratic root for the electron density gives an
explicit unique neutrality level in this model. Arbitrary N need not lie
in the physical nondegenerate, fully ionized regime.
-/

set_option autoImplicit false

namespace Coelestis.MaterialsResponse

/-- With Boltzmann carrier populations and fixed net doping, the neutral level is unique. -/
theorem boltzmann_neutrality_fermi_level (Ei N : ℝ) {ni θ : ℝ}
    (hni : 0 < ni) (hθ : 0 < θ) :
    let n := fun E => ni * Real.exp ((E - Ei) / θ)
    let p := fun E => ni * Real.exp (-(E - Ei) / θ)
    let root := (N + Real.sqrt (N ^ 2 + 4 * ni ^ 2)) / 2
    let EF := Ei + θ * Real.log (root / ni)
    n EF - p EF = N ∧ ∀ E, n E - p E = N → E = EF := by
  let D := Real.sqrt (N ^ 2 + 4 * ni ^ 2)
  let r := (N + D) / 2
  let EF := Ei + θ * Real.log (r / ni)
  let n := fun E => ni * Real.exp ((E - Ei) / θ)
  let p := fun E => ni * Real.exp (-(E - Ei) / θ)
  have hD : D ^ 2 = N ^ 2 + 4 * ni ^ 2 := Real.sq_sqrt (by positivity)
  have hDpos : 0 ≤ D := Real.sqrt_nonneg _
  have hniSq : 0 < ni ^ 2 := sq_pos_of_pos hni
  have hR : 0 < r := by
    dsimp [r]
    by_contra! h
    have hle : D ≤ -N := by linarith
    have hs := pow_le_pow_left₀ hDpos hle 2
    nlinarith
  have hLevel : (EF - Ei) / θ = Real.log (r / ni) := by
    dsimp [EF]
    field_simp
    ring
  have hNP : n EF - p EF = N := by
    dsimp only [n, p]
    rw [hLevel, show -(EF - Ei) / θ = -((EF - Ei) / θ) by ring, hLevel, Real.exp_neg,
      Real.exp_log (div_pos hR hni)]
    have hQuad : r ^ 2 - N * r - ni ^ 2 = 0 := by
      dsimp only [r]
      linear_combination hD / 4
    field_simp [hR.ne', hni.ne']
    nlinarith
  change n EF - p EF = N ∧ ∀ E, n E - p E = N → E = EF
  refine ⟨hNP, ?_⟩
  have hMono : StrictMono (fun E => n E - p E) := by
    intro x y hxy
    have hn : n x < n y := mul_lt_mul_of_pos_left
      (Real.exp_strictMono ((div_lt_div_iff_of_pos_right hθ).mpr (sub_lt_sub_right hxy _))) hni
    have hp : p y < p x := mul_lt_mul_of_pos_left
      (Real.exp_strictMono ((div_lt_div_iff_of_pos_right hθ).mpr
        (neg_lt_neg (sub_lt_sub_right hxy _)))) hni
    exact sub_lt_sub hn hp
  exact fun E hE => hMono.injective (hE.trans hNP.symm)

end Coelestis.MaterialsResponse
