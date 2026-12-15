import BoltzmannGaussian.HardSphereMatching
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Winding selection with a vanishing high-output correction

This file formalizes the Track X selection mechanism after the external high-output
modulus `η(R) → 0` has been supplied.
-/

open Filter Topology

namespace BoltzmannGaussian

/-- The winding radii diverge for fixed positive `ε` and fast time `θ`. -/
theorem windingRadiiTendsto {ε θ δ : ℝ} (hε : 0 < ε) (hθ : 0 < θ) :
    Tendsto (fun m : ℕ => ((m : ℝ) + δ) / (ε * θ)) atTop atTop := by
  have hnum : Tendsto (fun m : ℕ => (m : ℝ) + δ) atTop atTop :=
    tendsto_atTop_add_const_right atTop δ tendsto_natCast_atTop_atTop
  exact hnum.atTop_div_const (mul_pos hε hθ)

/-- A high-output modulus tending to zero also tends to zero along half of the winding
radii used in the Duhamel correction estimate. -/
theorem highOutputModulusAlongWinding {ε θ δ : ℝ} (hε : 0 < ε) (hθ : 0 < θ)
    {η : ℝ → ℝ} (hη : Tendsto η atTop (𝓝 0)) :
    Tendsto (fun m : ℕ => η ((((m : ℝ) + δ) / (ε * θ)) / 2)) atTop (𝓝 0) := by
  exact hη.comp ((windingRadiiTendsto hε hθ).atTop_div_const (by norm_num))

/-- One can choose a winding index satisfying any eventual auxiliary conditions and a
prescribed correction threshold. -/
theorem existsWindingIndexWithSmallModulus {ε θ δ : ℝ} (hε : 0 < ε) (hθ : 0 < θ)
    {η : ℝ → ℝ} (hη : Tendsto η atTop (𝓝 0)) {q : ℝ} (hq : 0 < q)
    {Q : ℕ → Prop} (hQ : ∀ᶠ m in atTop, Q m) :
    ∃ m : ℕ, Q m ∧ η ((((m : ℝ) + δ) / (ε * θ)) / 2) ≤ q := by
  have heta : ∀ᶠ m : ℕ in atTop,
      η ((((m : ℝ) + δ) / (ε * θ)) / 2) < q :=
    (highOutputModulusAlongWinding hε hθ hη).eventually (Iio_mem_nhds hq)
  exact ((hQ.and (heta.mono fun _m hm => le_of_lt hm))).exists

/-- Abstract Track X lower-bound mechanism: exact torus winding, an arbitrary finite
collection of eventual side conditions, and two corrections controlled by `η` can be
satisfied at one high-output index. -/
theorem windingCorrectionLowerBound {E : Type*} [SeminormedAddCommGroup E]
    {ε θ δ : ℝ} (hε : 0 < ε) (hθ : 0 < θ)
    {η : ℝ → ℝ} (hη : Tendsto η atTop (𝓝 0))
    {transport correction₁ correction₂ : ℕ → E} {signal : ℝ} (hsignal : 0 < signal)
    (htransport : ∀ᶠ m : ℕ in atTop, signal ≤ ‖transport m‖)
    (hcorrection₁ : ∀ m, ‖correction₁ m‖ ≤
      η (((((m : ℝ) + δ) / (ε * θ))) / 2))
    (hcorrection₂ : ∀ m, ‖correction₂ m‖ ≤
      η (((((m : ℝ) + δ) / (ε * θ))) / 2))
    {Q : ℕ → Prop} (hQ : ∀ᶠ m : ℕ in atTop, Q m) :
    ∃ m : ℕ, Q m ∧
      ((((ε * θ * (((m : ℝ) + δ) / (ε * θ))) : ℝ) : AddCircle (1 : ℝ)) =
        ((δ : ℝ) : AddCircle (1 : ℝ))) ∧
      signal / 2 ≤ ‖transport m + correction₁ m + correction₂ m‖ := by
  have hquarter : 0 < signal / 4 := by positivity
  obtain ⟨m, hQm, hetam⟩ :=
    existsWindingIndexWithSmallModulus hε hθ hη hquarter (hQ.and htransport)
  refine ⟨m, hQm.1, ?_, ?_⟩
  · exact windingOnUnitTorus m (ne_of_gt hε) (ne_of_gt hθ)
  · exact twoCorrectionLowerBound (le_of_lt hsignal) hQm.2
      ((hcorrection₁ m).trans hetam) ((hcorrection₂ m).trans hetam)

end BoltzmannGaussian
