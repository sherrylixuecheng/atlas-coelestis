import Coelestis.SolidElectronic.WannierL2PotentialRelativeBound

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
  obtain ⟨c, hc, hLower⟩ := wannier_bravais_reciprocal_coercive B
  obtain ⟨κ, hκ, h⟩ := wannier_shifted_quadratic_symbol_growth (wannierBravaisReciprocal B)
    c (∑ j, (k j)^2) hc (Finset.sum_nonneg fun j _ => sq_nonneg _) hLower
  exact ⟨κ, hκ, h k le_rfl⟩

/-- The complex symbol agrees with the real energy on real momentum. -/
theorem wannier_bravais_symbol_real {d : ℕ}
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (k : Fin d → ℝ) (n : Fin d → ℤ) :
    wannierBravaisSymbol B (fun j => (k j : ℂ)) n = (wannierBravaisEnergy B k n : ℂ) := by
  unfold wannierBravaisSymbol wannierBravaisEnergy
  push_cast <;> rfl

/-- The reciprocal shift in momentum and the integer shift of mode carry
the same kinetic symbol for all complex momenta, including real fibers. -/
theorem wannier_bravais_symbol_reciprocal {d : ℕ}
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (z : Fin d → ℂ) (n g : Fin d → ℤ) :
    wannierBravaisSymbol B (z + fun j => (wannierBravaisReciprocal B g j : ℂ)) n =
      wannierBravaisSymbol B z (n + g) := by
  have he : wannierBravaisReciprocal B (n + g) =
      wannierBravaisReciprocal B n + wannierBravaisReciprocal B g := by
    unfold wannierBravaisReciprocal
    have hCast : (fun j => (((n + g) j : ℤ) : ℝ)) =
        ((fun j => (n j : ℝ)) + fun j => (g j : ℝ)) := by
      funext j
      exact Int.cast_add (R := ℝ) (n j) (g j)
    rw [hCast, map_add]
  unfold wannierBravaisSymbol
  apply Finset.sum_congr rfl
  intro j _
  simp only [he, Pi.add_apply, Complex.ofReal_add]
  ring

/-- The complex dispersion is an entire finite polynomial. -/
theorem wannier_bravais_symbol_analytic {d : ℕ}
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (n : Fin d → ℤ) (z : Fin d → ℂ) :
    AnalyticAt ℂ (fun k => wannierBravaisSymbol B k n) z := by
  unfold wannierBravaisSymbol
  apply Finset.analyticAt_fun_sum
  intro j _
  have hj := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j).analyticAt z
  exact ((analyticAt_const (v := (wannierBravaisReciprocal B n j : ℂ))).add hj).pow 2

private lemma bravais_energy_nonneg {d : ℕ}
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (k : Fin d → ℝ) (n : Fin d → ℤ) :
    0 ≤ wannierBravaisEnergy B k n := Finset.sum_nonneg fun j _ => sq_nonneg _

/-- The free diagonal chart is the coordinatewise resolvent multiplier. -/
theorem wannier_bravais_free_inclusion_apply {d : ℕ}
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (k : Fin d → ℝ) (m : ℝ) (hm : 0 < m)
    (f : lp (fun _ : Fin d → ℤ => ℂ) 2) (n : Fin d → ℤ) :
    wannierBravaisFreeInclusion B k m hm f n =
      (((m + wannierBravaisEnergy B k n)⁻¹ : ℝ) : ℂ) * f n := by
  rfl

/-- The free Bravais reference inclusion is compact in dimensions up to
three, with the same square-summable reference bound as the Cartesian chart. -/
theorem wannier_bravais_free_inclusion_compact {d : ℕ} (hd : d ≤ 3)
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (k : Fin d → ℝ) (m : ℝ) (hm : 1 ≤ m) :
    IsCompactOperator (wannierBravaisFreeInclusion B k m (zero_lt_one.trans_le hm)) := by
  obtain ⟨κ, hκ, hGrowth⟩ := wannier_bravais_energy_growth B k
  unfold wannierBravaisFreeInclusion
  apply wannier_fourier_diagonal_compact
  intro ε hε
  have ha : Summable (fun n : Fin d → ℤ => ‖(((m + wannierBravaisEnergy B k n)⁻¹ : ℝ) : ℂ)‖^2) := by
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using
      wannier_kinetic_resolvent_square_summable hd (wannierBravaisEnergy B k)
        (bravais_energy_nonneg B k) κ hκ hGrowth m hm
  have he := ha.tendsto_cofinite_zero.eventually (gt_mem_nhds (sq_pos_of_pos hε))
  apply (Filter.mem_cofinite.mp he).subset
  intro n hn
  change ¬ ‖(((m + wannierBravaisEnergy B k n)⁻¹ : ℝ) : ℂ)‖^2 < ε^2
  exact not_lt_of_ge ((sq_le_sq₀ hε.le (norm_nonneg _)).mpr hn)

private lemma bravais_shifted_upper {d : ℕ}
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (k : Fin d → ℝ) (m : ℝ) (hm : 0 < m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : Fin d → ℤ, m + wannierBravaisEnergy B k n ≤ C * wannierKineticWeight n := by
  let D : ℝ := (d : ℝ) * ‖B.toContinuousLinearMap‖^2
  let K : ℝ := ∑ j, (k j)^2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hK : 0 ≤ K := Finset.sum_nonneg fun j _ => sq_nonneg _
  refine ⟨2 * D + (m + 2 * K), by positivity, ?_⟩
  intro n
  have hw : 1 ≤ wannierKineticWeight n := by
    unfold wannierKineticWeight
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have he : wannierBravaisEnergy B k n ≤ 2 * (∑ j, (wannierBravaisReciprocal B n j)^2) + 2 * K := by
    calc
      _ ≤ ∑ j, (2 * (wannierBravaisReciprocal B n j)^2 + 2 * (k j)^2) := by
        apply Finset.sum_le_sum
        intro j _
        nlinarith [sq_nonneg (wannierBravaisReciprocal B n j - k j)]
      _ = _ := by simp [K, Finset.sum_add_distrib, Finset.mul_sum]
  have h1 := mul_le_mul_of_nonneg_left (wannier_bravais_reciprocal_upper B n) (show (0 : ℝ) ≤ 2 by norm_num)
  have h2 := mul_le_mul_of_nonneg_left hw (show 0 ≤ m + 2 * K by positivity)
  change 2 * (∑ j, (wannierBravaisReciprocal B n j)^2) ≤ 2 * (D * wannierKineticWeight n) at h1
  rw [add_mul]
  linarith

/-- The image of every shifted inverse chart is exactly the fixed weighted
spectral domain. In particular, this domain is independent of Bloch
momentum and of the positive resolvent shift. -/
theorem wannier_bravais_common_weighted_domain {d : ℕ}
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) (k : Fin d → ℝ) (m : ℝ) (hm : 0 < m)
    (f : lp (fun _ : Fin d → ℤ => ℂ) 2) :
    f ∈ Set.range (wannierBravaisFreeInclusion B k m hm) ↔
      Memℓp (fun n => (wannierKineticWeight n : ℂ) * f n) 2 := by
  let D (n : Fin d → ℤ) := m + wannierBravaisEnergy B k n
  have hD (n : Fin d → ℤ) : 0 < D n := hm.trans_le (le_add_of_nonneg_right (bravais_energy_nonneg B k n))
  obtain ⟨C, hC, hUpper⟩ := bravais_shifted_upper B k m hm
  obtain ⟨κ, hκ, hκ'⟩ := wannier_bravais_energy_growth B k
  let v := min 1 m
  let c := v * κ
  have hv : 0 < v := lt_min zero_lt_one hm
  have hc : 0 < c := mul_pos hv hκ
  have hLower (n : Fin d → ℤ) : c * wannierKineticWeight n ≤ D n := by
    have h := mul_le_mul_of_nonneg_left (hκ' n) hv.le
    have h1 : v ≤ 1 := min_le_left _ _
    have h2 : v ≤ m := min_le_right _ _
    have h3 := mul_le_mul_of_nonneg_right h1 (bravais_energy_nonneg B k n)
    change (v * κ) * wannierKineticWeight n ≤ m + wannierBravaisEnergy B k n
    rw [mul_assoc]
    rw [mul_add, mul_one] at h
    linarith
  have hw (n : Fin d → ℤ) : 0 ≤ wannierKineticWeight n := by unfold wannierKineticWeight; positivity
  constructor
  · rintro ⟨g, rfl⟩
    apply (lp.memℓp ((c⁻¹ : ℂ) • g)).mono'
    intro n
    rw [wannier_bravais_free_inclusion_apply]
    simp only [← mul_assoc, norm_mul, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (hw n)]
    apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
    change wannierKineticWeight n * |(D n)⁻¹| ≤ ‖(c : ℂ)⁻¹‖
    rw [abs_of_pos (inv_pos.mpr (hD n)), ← Complex.ofReal_inv, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hc)]
    rw [← div_eq_mul_inv, div_le_iff₀ (hD n), ← div_eq_inv_mul, le_div_iff₀ hc]
    simpa [mul_comm] using hLower n
  · intro h
    let g : lp (fun _ : Fin d → ℤ => ℂ) 2 :=
      ⟨fun n => (D n : ℂ) * f n, (h.const_smul (C : ℂ)).mono' (fun n => by
        simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hD n),
          abs_of_nonneg hC, abs_of_nonneg (hw n), Pi.smul_apply, smul_eq_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (hUpper n) (norm_nonneg _))⟩
    refine ⟨g, ?_⟩
    apply lp.ext
    funext n
    rw [wannier_bravais_free_inclusion_apply]
    change (((D n)⁻¹ : ℝ) : ℂ) * ((D n : ℂ) * f n) = f n
    rw [← mul_assoc, Complex.ofReal_inv, inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (hD n).ne'), one_mul]

/-- Lattice translation on the fixed weighted Fourier chart is bounded
and invertible. The ratio comes from conjugating the unweighted frequency
shift by the fixed kinetic weight. -/
theorem wannier_weighted_fourier_reindex {d : ℕ} (g : Fin d → ℤ) :
    let E := lp (fun _ : Fin d → ℤ => ℂ) 2
    ∃ S : E ≃L[ℂ] E, ∀ f n,
      S f n = ((wannierKineticWeight n / wannierKineticWeight (n + g) : ℝ) : ℂ) * f (n + g) := by
  intro E
  let b : HilbertBasis (Fin d → ℤ) ℂ E := HilbertBasis.ofRepr (LinearIsometryEquiv.refl ℂ E)
  let T (h : Fin d → ℤ) : E ≃ₗᵢ[ℂ] E := (b.reindex (Equiv.addRight h).symm).repr
  have hT (h : Fin d → ℤ) (f : E) (n : Fin d → ℤ) : T h f n = f (n + h) := by
    change (b.reindex (Equiv.addRight h).symm).repr f n = _
    rw [HilbertBasis.repr_apply_apply, HilbertBasis.reindex_apply]
    exact (b.repr_apply_apply f (n + h)).symm
  have hW (n : Fin d → ℤ) : 0 < wannierKineticWeight n := by
    unfold wannierKineticWeight
    positivity
  have hRatio (h : Fin d → ℤ) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ n : Fin d → ℤ,
        ‖((wannierKineticWeight n / wannierKineticWeight (n + h) : ℝ) : ℂ)‖ ≤ C := by
    obtain ⟨κ, hκ, hGrowth⟩ := wannier_shifted_quadratic_symbol_growth
      (fun n : Fin d → ℤ => fun j => (n j : ℝ)) 1
      (∑ j, (h j : ℝ)^2) zero_lt_one (Finset.sum_nonneg fun j _ => sq_nonneg _) (by simp)
    refine ⟨κ⁻¹, inv_nonneg.mpr hκ.le, fun n => ?_⟩
    have hK : κ * wannierKineticWeight n ≤ wannierKineticWeight (n + h) := by
      simpa [wannierKineticWeight, Pi.add_apply, Int.cast_add] using
        hGrowth (fun j => (h j : ℝ)) le_rfl n
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hW _).le (hW _).le)]
    rw [div_le_iff₀ (hW _), ← div_eq_inv_mul, le_div_iff₀ hκ]
    simpa [mul_comm] using hK
  choose M hM hBound using hRatio
  let A (h : Fin d → ℤ) : E →L[ℂ] E :=
    wannierFourierDiagonal (fun n => ((wannierKineticWeight n / wannierKineticWeight (n + h) : ℝ) : ℂ))
      (M h) (hM h) (hBound h) ∘L (T h).toContinuousLinearEquiv.toContinuousLinearMap
  have hA (h : Fin d → ℤ) (f : E) (n : Fin d → ℤ) :
      A h f n = ((wannierKineticWeight n / wannierKineticWeight (n + h) : ℝ) : ℂ) * f (n + h) := by
    change wannierFourierDiagonal _ (M h) (hM h) (hBound h) (T h f) n = _
    rw [wannier_fourier_diagonal_apply, hT]
  have hBack (h : Fin d → ℤ) (f : E) : A h (A (-h) f) = f := by
    apply lp.ext
    funext n
    rw [hA, hA]
    simp only [add_neg_cancel_right, Complex.ofReal_div, ← mul_assoc]
    rw [div_mul_div_comm, mul_comm (wannierKineticWeight (n + h) : ℂ), div_self, one_mul]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (hW _).ne') (Complex.ofReal_ne_zero.mpr (hW _).ne')
  have hLeft (f : E) : A (-g) (A g f) = f := by
    simpa only [neg_neg] using hBack (-g) f
  let S : E ≃L[ℂ] E :=
    { toFun := A g
      invFun := A (-g)
      left_inv := hLeft
      right_inv := hBack g
      map_add' := map_add (A g)
      map_smul' := map_smul (A g)
      continuous_toFun := (A g).continuous
      continuous_invFun := (A (-g)).continuous }
  exact ⟨S, hA g⟩


/-- On the fixed chart (u_n=f_n/(1+|n|^2)), the complex Bravais kinetic
operator is an analytic polynomial with values in bounded graph operators. -/
theorem wannier_bravais_weighted_kinetic_family {d : ℕ}
    (B : (Fin d → ℝ) ≃L[ℝ] (Fin d → ℝ)) :
    let E := lp (fun _ : Fin d → ℤ => ℂ) 2
    ∃ H : (Fin d → ℂ) → E →L[ℂ] E, (∀ z, AnalyticAt ℂ H z) ∧
      ∀ z f n, H z f n =
        (wannierBravaisSymbol B z n / (wannierKineticWeight n : ℂ)) * f n := by
  intro E
  let D : ℝ := (d : ℝ) * ‖B.toContinuousLinearMap‖^2
  have hD : 0 ≤ D := by dsimp [D]; positivity
  let W := wannierKineticWeight (d := d)
  have hW (n : Fin d → ℤ) : 1 ≤ W n := by
    unfold W wannierKineticWeight
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => sq_nonneg _)
  have hWp (n : Fin d → ℤ) : 0 < W n := zero_lt_one.trans_le (hW n)
  let F := wannierBravaisReciprocal B
  let K (n : Fin d → ℤ) := ∑ j, (F n j)^2
  have hKn (n : Fin d → ℤ) : 0 ≤ K n := Finset.sum_nonneg fun j _ => sq_nonneg _
  have hK (n : Fin d → ℤ) : K n ≤ D * W n := wannier_bravais_reciprocal_upper B n
  have hF (j : Fin d) (n : Fin d → ℤ) : |F n j| ≤ (1 + D) * W n := by
    have he : |F n j| ≤ 1 + (F n j)^2 := by
      nlinarith [sq_nonneg (|F n j| - 1), sq_abs (F n j)]
    have hsq : (F n j)^2 ≤ K n :=
      Finset.single_le_sum (fun i _ => sq_nonneg (F n i)) (Finset.mem_univ j)
    calc
      _ ≤ 1 + (F n j)^2 := he
      _ ≤ W n + D * W n := add_le_add (hW n) (hsq.trans (hK n))
      _ = _ := by ring
  let I : E →L[ℂ] E := wannierFourierDiagonal (fun n => ((W n)⁻¹ : ℝ)) 1 zero_le_one
    (fun n => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (hWp n))]
      exact (inv_le_one₀ (hWp n)).mpr (hW n))
  let K₀ : E →L[ℂ] E := wannierFourierDiagonal (fun n => ((K n / W n : ℝ) : ℂ)) D hD
    (fun n => by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hKn n) (hWp n).le)]
      exact (div_le_iff₀ (hWp n)).mpr (hK n))
  let M (j : Fin d) : E →L[ℂ] E :=
    wannierFourierDiagonal (fun n => ((F n j / W n : ℝ) : ℂ)) (1 + D) (by positivity)
      (fun n => by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos (hWp n)]
        exact (div_le_iff₀ (hWp n)).mpr (hF j n))
  let H (z : Fin d → ℂ) := K₀ + ∑ j, ((2 * z j) • M j + (z j)^2 • I)
  have hAnal (z : Fin d → ℂ) : AnalyticAt ℂ H z := by
    apply analyticAt_const.add
    apply Finset.analyticAt_fun_sum
    intro j _
    have hj := (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin d => ℂ) j).analyticAt z
    exact ((analyticAt_const.mul hj).smul analyticAt_const).add
      ((hj.pow 2).smul analyticAt_const)
  refine ⟨H, hAnal, fun z f n => ?_⟩
  have hSym : wannierBravaisSymbol B z n =
      (K n : ℂ) + ∑ j, (2 * z j * (F n j : ℂ) + (z j)^2) := by
    unfold wannierBravaisSymbol
    simp only [K, Complex.ofReal_sum, Complex.ofReal_pow, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  let terms (j : Fin d) : E := (2 * z j) • M j f + (z j)^2 • I f
  have hApply : H z f = K₀ f + ∑ j, terms j := by
    simp only [H, terms, add_apply, sum_apply, smul_apply]
  rw [hApply]
  change K₀ f n + (∑ j, terms j : E) n = _
  rw [lp.coeFn_sum, Finset.sum_apply]
  have hTerms (j : Fin d) : terms j n =
      (2 * z j * (F n j : ℂ) + z j ^ 2) / (W n : ℂ) * f n := by
    change (2 * z j) * (((F n j / W n : ℝ) : ℂ) * f n) +
      (z j)^2 * ((((W n)⁻¹ : ℝ) : ℂ) * f n) = _
    simp only [Complex.ofReal_inv, Complex.ofReal_div]
    ring
  have hK₀ : K₀ f n = ((K n / W n : ℝ) : ℂ) * f n := rfl
  rw [hK₀]
  simp only [Complex.ofReal_div, hTerms, hSym, add_div, add_mul, Finset.sum_div, Finset.sum_mul, W]

end Coelestis.SolidElectronic
