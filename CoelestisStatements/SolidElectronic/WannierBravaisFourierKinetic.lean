import CoelestisStatements.SolidElectronic.WannierL2PotentialRelativeBound

/-!
# BS-15 · Reciprocal Fourier kinetic energy on a Bravais lattice

An arbitrary invertible reciprocal basis sends the integer frequency
coordinates to physical momenta. Its inverse norm supplies quadratic
coercivity, and the complex symbol is a polynomial in the Bloch
momentum. The normalized Fourier charts keep the same weighted domain.

Reference: Brouder et al., *Exponential Localization of Wannier Functions in
Insulators*, Phys. Rev. Lett. 98 (2007), 046402, Eqs. (1)–(3), for the Bravais
lattice and reciprocal Floquet convention, doi:10.1103/PhysRevLett.98.046402.
Catalogue parent BS-15. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.SolidElectronic

open Complex Set
open scoped Classical Topology

/-- The Bloch kinetic energy in physical Cartesian momentum coordinates. -/
noncomputable def wannierBravaisEnergy {d : ℕ}
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (k : Fin d → ℝ) (n : Fin d → ℤ) : ℝ :=
  ∑ j, (wannierBravaisReciprocal B n j + k j)^2

/-- Holomorphic extension of the quadratic symbol by ordinary complex
squares rather than absolute-value squares. -/
noncomputable def wannierBravaisSymbol {d : ℕ}
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (z : Fin d → ℂ) (n : Fin d → ℤ) : ℂ :=
  ∑ j, ((wannierBravaisReciprocal B n j : ℂ) + z j)^2

/-- Inclusion of a Bravais Fourier graph parametrized by the shifted
kinetic operator. -/
noncomputable def wannierBravaisFreeInclusion {d : ℕ}
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (k : Fin d → ℝ) (m : ℝ) (hm : 0 < m) :
    lp (fun _ : Fin d → ℤ => ℂ) 2 →L[ℂ] lp (fun _ : Fin d → ℤ => ℂ) 2 :=
  wannierFourierDiagonal (fun n => ((m + wannierBravaisEnergy B k n)⁻¹ : ℝ))
    m⁻¹ (inv_nonneg.mpr hm.le) (fun n => by
      have h : 0 ≤ wannierBravaisEnergy B k n := Finset.sum_nonneg fun j _ => sq_nonneg _
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith))]
      exact inv_anti₀ hm (by linarith))

/-- At each real shift the same kinetic weight is controlled. -/
theorem wannier_bravais_energy_growth {d : ℕ}
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (k : Fin d → ℝ) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ n : Fin d → ℤ,
      κ * wannierKineticWeight n ≤ 1 + wannierBravaisEnergy B k n := by
  sorry

/-- The complex symbol agrees with the real energy on real momentum. -/
theorem wannier_bravais_symbol_real {d : ℕ}
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (k : Fin d → ℝ) (n : Fin d → ℤ) :
    wannierBravaisSymbol B (fun j => (k j : ℂ)) n = (wannierBravaisEnergy B k n : ℂ) := by
  sorry

/-- The reciprocal shift in momentum and the integer shift of mode carry
the same kinetic symbol for all complex momenta, including real fibers. -/
theorem wannier_bravais_symbol_reciprocal {d : ℕ}
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (z : Fin d → ℂ) (n g : Fin d → ℤ) :
    wannierBravaisSymbol B (z + fun j => (wannierBravaisReciprocal B g j : ℂ)) n =
      wannierBravaisSymbol B z (n + g) := by
  sorry

/-- The complex dispersion is an entire finite polynomial. -/
theorem wannier_bravais_symbol_analytic {d : ℕ}
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (n : Fin d → ℤ) (z : Fin d → ℂ) :
    AnalyticAt ℂ (fun k => wannierBravaisSymbol B k n) z := by
  sorry

/-- The free diagonal chart is the coordinatewise resolvent multiplier. -/
theorem wannier_bravais_free_inclusion_apply {d : ℕ}
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (k : Fin d → ℝ) (m : ℝ) (hm : 0 < m)
    (f : lp (fun _ : Fin d → ℤ => ℂ) 2) (n : Fin d → ℤ) :
    wannierBravaisFreeInclusion B k m hm f n =
      (((m + wannierBravaisEnergy B k n)⁻¹ : ℝ) : ℂ) * f n := by
  sorry

/-- The free Bravais reference inclusion is compact in dimensions up to
three, with the same square-summable reference bound as the Cartesian chart. -/
theorem wannier_bravais_free_inclusion_compact {d : ℕ} (hd : d ≤ 3)
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (k : Fin d → ℝ) (m : ℝ) (hm : 1 ≤ m) :
    IsCompactOperator (wannierBravaisFreeInclusion B k m (zero_lt_one.trans_le hm)) := by
  sorry

/-- The image of every shifted inverse chart is exactly the fixed weighted
spectral domain. In particular, this domain is independent of Bloch
momentum and of the positive resolvent shift. -/
theorem wannier_bravais_common_weighted_domain {d : ℕ}
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (k : Fin d → ℝ) (m : ℝ) (hm : 0 < m)
    (f : lp (fun _ : Fin d → ℤ => ℂ) 2) :
    f ∈ Set.range (wannierBravaisFreeInclusion B k m hm) ↔
      Memℓp (fun n => (wannierKineticWeight n : ℂ) * f n) 2 := by
  sorry

/-- Lattice translation on the fixed weighted Fourier chart is bounded
and invertible. The ratio comes from conjugating the unweighted frequency
shift by the fixed kinetic weight. -/
theorem wannier_weighted_fourier_reindex {d : ℕ} (g : Fin d → ℤ) :
    let E := lp (fun _ : Fin d → ℤ => ℂ) 2
    ∃ S : E ≃L[ℂ] E, ∀ f n,
      S f n = ((wannierKineticWeight n / wannierKineticWeight (n + g) : ℝ) : ℂ) * f (n + g) := by
  sorry

/-- On the fixed chart (u_n=f_n/(1+|n|^2)), the complex Bravais kinetic
operator is an analytic polynomial with values in bounded graph operators. -/
theorem wannier_bravais_weighted_kinetic_family {d : ℕ}
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) :
    let E := lp (fun _ : Fin d → ℤ => ℂ) 2
    ∃ H : (Fin d → ℂ) → E →L[ℂ] E, (∀ z, AnalyticAt ℂ H z) ∧
      ∀ z f n, H z f n =
        (wannierBravaisSymbol B z n / (wannierKineticWeight n : ℂ)) * f n := by
  sorry

end Coelestis.SolidElectronic
