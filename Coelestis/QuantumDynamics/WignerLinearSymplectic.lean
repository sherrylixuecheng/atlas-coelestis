import Coelestis.QuantumDynamics.WignerFreeTransport

/-!
# QD-14 · Exact linear symplectic covariance of the continuum Wigner function

For one position and one momentum, any real matrix with determinant one is a
linear symplectic transformation. Factor it into physical momentum shears
and free drifts, using a preliminary unit drift when the upper-right entry
vanishes. The corresponding composition of quadratic phases and free
Schrödinger evolution implements the inverse phase-space pullback on the
Wigner function of every Schwartz state, for positive ħ and mass. The same
composition has a native Hilbert-space unitary extension.

This constructs an implementer for each matrix. A projective group action and
general Weyl-operator covariance are outside the statement.

Catalogue id: QD-14. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

noncomputable section

open QuantumMechanics SchwartzMap

namespace Coelestis.QuantumDynamics

/-- The actual Schwartz implementer of the matrix with rows `(a,b)` and
`(c,d)`. A free drift by `s` uses physical time `m*s`. -/
def continuumLinearSymplecticCore (ħ m a b c d : ℝ) :
    𝓢(ℝ, ℂ) →L[ℂ] 𝓢(ℝ, ℂ) :=
  let r : ℝ := if b = 0 then 1 else 0
  let B := b + a * r
  let D := d + c * r
  (continuumShearKick ħ ((D - 1) / B)).comp
    ((freeFlow ħ m (m * B)).comp
      ((continuumShearKick ħ ((a - 1) / B)).comp (freeFlow ħ m (m * (-r)))))

/-- Exact pointwise Wigner pullback by the inverse of the specified real
linear symplectic transformation, on every native Schwartz state. -/
theorem continuum_linear_symplectic_wigner (ħ m a b c d : ℝ)
    (hħ : 0 < ħ) (hm : 0 < m) (hDet : a * d - b * c = 1)
    (ψ : 𝓢(ℝ, ℂ)) (x p : ℝ) :
    wigner ħ (continuumLinearSymplecticCore ħ m a b c d ψ) x p =
      wigner ħ ψ (d * x - b * p) (a * p - c * x) := by
  let r : ℝ := if b = 0 then 1 else 0
  let B := b + a * r
  let D := d + c * r
  let k := (D - 1) / B
  let l := (a - 1) / B
  have hB : B ≠ 0 := by
    by_cases hb : b = 0
    · have ha : a ≠ 0 := by
        intro ha
        rw [ha, hb] at hDet
        norm_num at hDet
      simpa [B, r, hb] using ha
    · simpa [B, r, hb] using hb
  have hShift : a * D - B * c = 1 := by
    dsimp only [B, D]
    linear_combination hDet
  have hBK : B * k = D - 1 := by
    dsimp only [k]
    field_simp [hB] <;> ring
  have hBL : B * l = a - 1 := by
    dsimp only [l]
    field_simp [hB] <;> ring
  have hCoeff : k + l * D = c := by
    calc
      k + l * D = (a * D - 1) / B := by
        dsimp only [k, l]
        field_simp [hB] <;> ring
      _ = c := (div_eq_iff hB).mpr (by linear_combination hShift)
  have hX1 : x - B * (p - k * x) = D * x - B * p := by
    calc
      x - B * (p - k * x) = (1 + B * k) * x - B * p := by ring
      _ = _ := by rw [hBK]; ring
  have hP : p - k * x - l * (D * x - B * p) = a * p - c * x := by
    calc
      p - k * x - l * (D * x - B * p) =
          (1 + B * l) * p - (k + l * D) * x := by ring
      _ = _ := by rw [hBL, hCoeff]; ring
  have hX2 : D * x - B * p - (-r) * (a * p - c * x) = d * x - b * p := by
    dsimp only [B, D]
    ring
  have hScale (q s : ℝ) : q / m * (m * s) = s * q := by
    field_simp [hm.ne'] <;> ring
  change wigner ħ (continuumShearKick ħ k (freeFlow ħ m (m * B)
      (continuumShearKick ħ l (freeFlow ħ m (m * (-r)) ψ)))) x p = _
  rw [egorov_continuum_shear_wigner ħ k hħ, wigner_free_flow_transport ħ m hħ hm,
    egorov_continuum_shear_wigner ħ l hħ, wigner_free_flow_transport ħ m hħ hm]
  simp only [hScale, hX1, hP, hX2]

/-- The same concrete core implementer acts unitarily on the full native
one-dimensional Hilbert space, with the same Wigner pullback on its
embedded Schwartz wavefunctions. -/
theorem continuum_linear_symplectic_unitary (ħ m a b c d : ℝ)
    (hħ : 0 < ħ) (hm : 0 < m) (hDet : a * d - b * c = 1) :
    ∃ U : OneDimension.HilbertSpace ≃ₗᵢ[ℂ] OneDimension.HilbertSpace,
      (∀ ψ : 𝓢(ℝ, ℂ), U (OneDimension.HilbertSpace.schwartzIncl ψ) =
        OneDimension.HilbertSpace.schwartzIncl (continuumLinearSymplecticCore ħ m a b c d ψ)) ∧
      ∀ (ψ : 𝓢(ℝ, ℂ)) (x p : ℝ),
        wigner ħ (continuumLinearSymplecticCore ħ m a b c d ψ) x p =
          wigner ħ ψ (d * x - b * p) (a * p - c * x) := by
  let r : ℝ := if b = 0 then 1 else 0
  let B := b + a * r
  let D := d + c * r
  let k := (D - 1) / B
  let l := (a - 1) / B
  obtain ⟨F, hF, _⟩ := free_flow_native_unitary_group ħ m hħ hm
  obtain ⟨_, L, hL, _⟩ := egorov_continuum_shear_unitary ħ l
  obtain ⟨_, K, hK, _⟩ := egorov_continuum_shear_unitary ħ k
  refine ⟨(((F (m * (-r))).trans L).trans (F (m * B))).trans K, ?_,
    continuum_linear_symplectic_wigner ħ m a b c d hħ hm hDet⟩
  intro ψ
  let J := OneDimension.HilbertSpace.schwartzIncl
  change K (F (m * B) (L (F (m * (-r)) (J ψ)))) =
    J (continuumShearKick ħ k (freeFlow ħ m (m * B)
      (continuumShearKick ħ l (freeFlow ħ m (m * (-r)) ψ))))
  rw [hF, hL, hF, hK]

end Coelestis.QuantumDynamics
