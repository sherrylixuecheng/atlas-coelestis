import CoelestisStatements.AMOPhysics.FanoGeneralDrive
import CoelestisStatements.AMOPhysics.FanoSeveralContinua

/-!
# AM-28 · Normalized Fano absorption on a finite band

The parent gathers the one-continuum general-drive derivation and the finite family of
continua coupled to one discrete state. At an interior energy, continuous real couplings
and drives, bounded secant slopes of the three summed spectral functions, and a nonzero
coupling–drive overlap give a positive resonance half-width and interference scale.
Subtracting the nonnegative, non-interfering background and dividing by that scale gives
the normalized Fano absorption as the regulator approaches zero from above.

Proof sketch: take the driven amplitudes and absorption limit from the several-continua
band theorem. Cauchy–Schwarz bounds the background, and the nonzero overlap implies a
positive squared coupling norm. Pass the constant subtraction and division through the
limit. Both the asymmetry and the subtracted background may depend on observation energy.
The model covers real couplings, a common finite band, and a nonzero overlap at the
observation energy.

Catalogue: AM-28. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false
open Complex Filter MeasureTheory Set
open scoped Topology

namespace Coelestis.AMOPhysics

/-- With nonzero on-shell overlap, the driven multi-channel absorption above its non-interfering
background, normalized by its positive interference scale, tends to the Fano ratio. -/
theorem fano_several_continua_normalized_band_profile {n : ℕ}
    (a b E d x L : ℝ) (c τ : Fin n → ℝ → ℝ)
    (ha : a < x) (hb : x < b)
    (hc : ∀ j, Continuous (c j)) (hτ : ∀ j, Continuous (τ j))
    (hK : ∑ j, c j x * τ j x ≠ 0) (hL : 0 ≤ L)
    (hscc : ∀ u ∈ Icc a b, |∑ j, c j u ^ 2 - ∑ j, c j x ^ 2| ≤ L * |x - u|)
    (hsct : ∀ u ∈ Icc a b, |∑ j, c j u * τ j u - ∑ j, c j x * τ j x| ≤ L * |x - u|)
    (hstt : ∀ u ∈ Icc a b, |∑ j, τ j u ^ 2 - ∑ j, τ j x ^ 2| ≤ L * |x - u|) :
    let C2 := ∑ j, c j x ^ 2
    let K := ∑ j, c j x * τ j x
    let T2 := ∑ j, τ j x ^ 2
    let Δ := fanoBandShift a b x (fun u => ∑ j, c j u ^ 2)
    let Γ := Real.pi * C2
    let ε := (x - E - Δ) / Γ
    let q := (d + fanoBandShift a b x (fun u => ∑ j, c j u * τ j u)) / (Real.pi * K)
    let σa := Real.pi * K ^ 2 / C2
    let σb := Real.pi * (T2 - K ^ 2 / C2)
    0 < Γ ∧ 0 < σa ∧ 0 ≤ σb ∧
      ∃ (A : ℝ → ℂ) (ψ : ℝ → Fin n → ℝ → ℂ),
        (∀ r : ℝ, 0 < r → (∀ j, Continuous (ψ r j)) ∧
          ((x : ℂ) + (r : ℂ) * I - E) * A r - (∑ j, ∫ u in a..b, (c j u : ℂ) * ψ r j u) = d ∧
          ∀ j (u : ℝ), ((x : ℂ) + (r : ℂ) * I - u) * ψ r j u = (c j u : ℂ) * A r + τ j u) ∧
        Tendsto (fun r => (-(((d : ℂ) * A r + ∑ j, ∫ u in a..b, (τ j u : ℂ) * ψ r j u).im) -
          σb) / σa) (𝓝[>] 0) (𝓝 ((q + ε) ^ 2 / (1 + ε ^ 2))) := by
  sorry

end Coelestis.AMOPhysics
