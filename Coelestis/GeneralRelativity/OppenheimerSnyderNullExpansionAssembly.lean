import Coelestis.GeneralRelativity.OppenheimerSnyder

/-!
# GR-26 · Oppenheimer–Snyder interior null expansions at collapse

The Oppenheimer–Snyder dust boundary has areal radius (R) and conserved exterior mass
(M). At the Cartesian representative of the comoving sphere, use the unit comoving time
direction and the outward unit spatial normal. Their sum and difference give the
future null normals, with time component normalized to one.

The angular trace of the actual null second form is (2(R' pm coschi_0)/R).
On the collapsing branch the inward expansion stays negative. The outward expansion
changes from positive to zero to negative at the unique radius crossing (R=2M).
The representative-point formulas use the angular frame of the interior junction
calculation. The Cartesian tangential second-form identity transports the expansion
to every point of the round comoving sphere.

Catalogue id: GR-26. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix Real Set Lightlike Lightlike.Cosmology

namespace Coelestis.GeneralRelativity

/-- Normal covector of the future null direction, with `σ = 1` outward and
`σ = -1` inward, in the comoving Cartesian frame at the representative. -/
noncomputable def osBoundaryNullCovector (am rc t σ : ℝ) : Fin 4 → ℝ :=
  ![-1, σ * osScale am t / (1 + rc ^ 2 / 4), 0, 0]

/-- Angular trace of the actual null second form on the dust boundary. -/
noncomputable def osBoundaryNullExpansion (am rc t σ : ℝ) : ℝ :=
  let metric := flrwMetric (osScale am) 1
  let point := osInPoint rc t
  let frame := osInFrame rc
  let form := secondForm metric point (osBoundaryNullCovector am rc t σ) frame (osInAcc rc)
  let angularMetric := inducedMetric metric point frame
  form 1 1 / angularMetric 1 1 + form 2 2 / angularMetric 2 2

/-- The two normalized null covectors and the angular trace computed from the actual interior
metric and Christoffel symbols at the dust boundary's Cartesian representative. -/
theorem os_boundary_null_expansion_formula {am rc t σ : ℝ}
    (ham : 0 < am) (hrc : 0 < rc) (ht : t ∈ osInterval am) (hσ : σ ^ 2 = 1) :
    let metric := flrwMetric (osScale am) 1
    let point := osInPoint rc t
    let normal := osBoundaryNullCovector am rc t σ
    covectorNormSq metric point normal = 0 ∧ normal 0 = -1 ∧
    covectorPairing normal (osInFrame rc 1) = 0 ∧
    covectorPairing normal (osInFrame rc 2) = 0 ∧
    osBoundaryNullExpansion am rc t σ =
      2 * (deriv (osRadius am rc) t + σ * osCosChi rc) / osRadius am rc t := by
  intro metric point normal
  let R := osRadius am rc t
  have hR : 0 < R := osRadius_pos ham hrc ht
  have ha : 0 < osScale am t := osScale_pos ham ht
  have hD : 0 < 1 + rc ^ 2 / 4 := by positivity
  have hSpatial : spatialNormSq (osInPoint rc t) = rc ^ 2 := by
    simp [spatialNormSq, osInPoint, Fin.sum_univ_three]
  have hDiag : metric point = Matrix.diagonal
      (fun μ => if μ = 0 then -1 else (osScale am t / (1 + rc ^ 2 / 4)) ^ 2) := by
    change flrwMetric (osScale am) 1 (osInPoint rc t) = _
    simp [flrwMetric, osInPoint, show spatialNormSq ![t, rc, 0, 0] = rc ^ 2 from hSpatial]
  have hNorm : covectorNormSq metric point normal = 0 := by
    rw [covectorNormSq, hDiag, Lightlike.inv_diagonal_of_ne
      (fun i => by split_ifs <;> positivity)]
    calc
      _ = σ ^ 2 - 1 := by
        simp [normal, osBoundaryNullCovector, Fin.sum_univ_four, Matrix.diagonal_apply]
        field_simp [ha.ne', hD.ne'] <;> ring
      _ = 0 := by rw [hσ, sub_self]
  have hRadiusDeriv :
      deriv (osRadius am rc) t = deriv (osScale am) t * osSinChi rc := by
    change deriv (fun s => osScale am s * osSinChi rc) t = _
    exact deriv_mul_const_field _
  have hForms (j : Fin 2) :
      secondForm metric point normal (osInFrame rc) (osInAcc rc) j.succ j.succ =
        R * (deriv (osRadius am rc) t + σ * osCosChi rc) := by
    change secondForm (flrwMetric (osScale am) 1) (osInPoint rc t)
      (osBoundaryNullCovector am rc t σ) (osInFrame rc) (osInAcc rc) j.succ j.succ = _
    rw [hRadiusDeriv]
    simp only [secondForm, osIn_christoffel ham ht]
    fin_cases j <;>
      simp [Γf, Lf, Sf, Dn, F0, Hf, Fin.sum_univ_four, osInPoint, osInFrame, osInAcc,
        osBoundaryNullCovector, R, osRadius, osSinChi, osCosChi,
        show spatialNormSq ![t, rc, 0, 0] = rc ^ 2 from hSpatial] <;>
      field_simp [ha.ne', hD.ne'] <;> ring
  have hAngular (j : Fin 2) :
      inducedMetric metric point (osInFrame rc) j.succ j.succ = R ^ 2 := by
    change inducedMetric (flrwMetric (osScale am) 1) (osInPoint rc t) (osInFrame rc)
      j.succ j.succ = _
    rw [osIn_inducedMetric]
    fin_cases j <;> rfl
  refine ⟨hNorm, rfl, ?_, ?_, ?_⟩
  · simp [covectorPairing, normal, osBoundaryNullCovector, osInFrame, Fin.sum_univ_four]
  · simp [covectorPairing, normal, osBoundaryNullCovector, osInFrame, Fin.sum_univ_four]
  · change secondForm metric point normal (osInFrame rc) (osInAcc rc) (0 : Fin 2).succ
        (0 : Fin 2).succ / inducedMetric metric point (osInFrame rc) (0 : Fin 2).succ (0 : Fin 2).succ +
      secondForm metric point normal (osInFrame rc) (osInAcc rc) (1 : Fin 2).succ
        (1 : Fin 2).succ / inducedMetric metric point (osInFrame rc) (1 : Fin 2).succ (1 : Fin 2).succ =
      2 * (deriv (osRadius am rc) t + σ * osCosChi rc) / R
    rw [hForms 0, hForms 1, hAngular 0, hAngular 1]
    field_simp [hR.ne'] <;> ring

/-- At every Cartesian point of the round comoving sphere, the actual null second form
on an angular curve jet is the induced metric times one half of the two-dimensional
expansion. The two spatial dot-product identities are the tangent and acceleration
conditions obtained by differentiating the fixed Euclidean-radius equation. -/
theorem os_round_sphere_null_second_form {am rc σ : ℝ}
    (ham : 0 < am) (hrc : 0 < rc) (hσ : σ ^ 2 = 1) (x v b : Fin 4 → ℝ)
    (ht : x 0 ∈ osInterval am) (hSphere : spatialNormSq x = rc ^ 2)
    (hSpatial : v 0 = 0) (hSpatialAccel : b 0 = 0)
    (hTangent : x 1 * v 1 + x 2 * v 2 + x 3 * v 3 = 0)
    (hAccel : x 1 * b 1 + x 2 * b 2 + x 3 * b 3 =
      -(v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2)) :
    let g := flrwMetric (osScale am) 1
    let spatialScale := osScale am (x 0) / (1 + rc ^ 2 / 4)
    let normal (μ : Fin 4) := if μ = 0 then -1 else σ * spatialScale * x μ / rc
    let form := -∑ μ, normal μ *
      (b μ + ∑ ν, ∑ ρ, christoffel g μ ν ρ x * v ν * v ρ)
    covectorNormSq g x normal = 0 ∧ covectorPairing normal v = 0 ∧
    form = (osBoundaryNullExpansion am rc (x 0) σ / 2) * metricPair g x v v := by
  intro g spatialScale normal form
  let A := osScale am (x 0)
  let Aderiv := deriv (osScale am) (x 0)
  let D := 1 + rc ^ 2 / 4
  let V := v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2
  let R := osRadius am rc (x 0)
  have hA : 0 < A := osScale_pos ham ht
  have hD : 0 < D := by dsimp [D]; positivity
  have hScale : 0 < spatialScale := div_pos hA hD
  have hR : 0 < R := osRadius_pos ham hrc ht
  have hCoords : x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = rc ^ 2 := by
    simpa [spatialNormSq, Fin.sum_univ_three] using hSphere
  have hDn : Dn 1 x = D := by
    simp [Dn, D, hSphere]
  have hΓ (μ ν ρ : Fin 4) : christoffel g μ ν ρ x = Γf (osScale am) 1 μ ν ρ x :=
    christoffel_flrw (osScale_hasDerivAt ham ht).differentiableAt hA.ne'
      (by rw [hDn]; exact hD.ne') μ ν ρ
  have hL (i : Fin 4) : Lf 1 i x = -x i / (2 * D) := by
    rw [Lf, Sf, hDn]
    field_simp [hD.ne'] <;> ring
  have hLv : Lf 1 1 x * v 1 + Lf 1 2 x * v 2 + Lf 1 3 x * v 3 = 0 := by
    rw [hL, hL, hL]
    field_simp [hD.ne']
    linear_combination -hTangent
  have hTime : (∑ ν, ∑ ρ, christoffel g 0 ν ρ x * v ν * v ρ) =
      A * Aderiv / D ^ 2 * V := by
    simp only [hΓ]
    simp [Fin.sum_univ_four, Γf, F0, Sf, hDn, hSpatial, A, Aderiv, V, div_eq_mul_inv]
    <;> ring
  have hSpace (i : Fin 4) (hi : i ≠ 0) :
      (∑ ν, ∑ ρ, christoffel g i ν ρ x * v ν * v ρ) = x i / (2 * D) * V := by
    have hContract : (∑ ν, ∑ ρ, christoffel g i ν ρ x * v ν * v ρ) =
        2 * v i * (Lf 1 1 x * v 1 + Lf 1 2 x * v 2 + Lf 1 3 x * v 3) - Lf 1 i x * V := by
      simp only [hΓ]
      fin_cases i
      · exact False.elim (hi rfl)
      all_goals simp [Fin.sum_univ_four, Γf, hSpatial, V] <;> ring
    rw [hContract, hLv, hL]
    ring
  have hMetric : g x = Matrix.diagonal (fun μ => if μ = 0 then -1 else spatialScale ^ 2) := by
    simp [g, flrwMetric, hSphere, spatialScale]
  have hMetricV : metricPair g x v v = spatialScale ^ 2 * V := by
    rw [metricPair, hMetric]
    simp [Matrix.diagonal_apply, Fin.sum_univ_four, hSpatial, V] <;> ring
  have hNull : covectorNormSq g x normal = 0 := by
    rw [covectorNormSq, hMetric, Lightlike.inv_diagonal_of_ne
      (fun i => by split_ifs <;> positivity)]
    calc
      _ = σ ^ 2 * (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) / rc ^ 2 - 1 := by
        simp [normal, Matrix.diagonal_apply, Fin.sum_univ_four]
        <;> field_simp [hScale.ne', hrc.ne'] <;> ring
      _ = 0 := by rw [hCoords, hσ]; field_simp [hrc.ne'] <;> ring
  have hPair : covectorPairing normal v = 0 := by
    calc
      _ = σ * spatialScale / rc * (x 1 * v 1 + x 2 * v 2 + x 3 * v 3) := by
        simp [covectorPairing, normal, Fin.sum_univ_four, hSpatial] <;> ring
      _ = 0 := by rw [hTangent, mul_zero]
  have hForm :
      form = A * Aderiv / D ^ 2 * V + σ * spatialScale / rc * (1 - rc ^ 2 / (2 * D)) * V := by
    calc
      _ = A * Aderiv / D ^ 2 * V - σ * spatialScale / rc *
          (x 1 * b 1 + x 2 * b 2 + x 3 * b 3 +
            (x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2) / (2 * D) * V) := by
        unfold form
        rw [Fin.sum_univ_four, hTime, hSpace 1 (by decide), hSpace 2 (by decide),
          hSpace 3 (by decide)]
        simp [normal, hSpatialAccel] <;> ring
      _ = _ := by
        rw [hCoords, hAccel]
        change A * Aderiv / D ^ 2 * V - σ * spatialScale / rc *
            (-V + rc ^ 2 / (2 * D) * V) = _
        ring
  have hRadiusDeriv : deriv (osRadius am rc) (x 0) = Aderiv * osSinChi rc := by
    change deriv (fun s => osScale am s * osSinChi rc) (x 0) = _
    exact deriv_mul_const_field _
  have hTrace :=
    (os_boundary_null_expansion_formula ham hrc ht hσ).2.2.2.2
  refine ⟨hNull, hPair, ?_⟩
  rw [hForm, hTrace, hMetricV, hRadiusDeriv]
  change A * Aderiv / D ^ 2 * V + σ * spatialScale / rc * (1 - rc ^ 2 / (2 * D)) * V =
    (2 * (Aderiv * osSinChi rc + σ * osCosChi rc) / R / 2) * (spatialScale ^ 2 * V)
  have hScaleDef : spatialScale = A / D := by rfl
  have hRDef : R = A * (rc / D) := by
    simp [R, osRadius, osSinChi, A, D]
  rw [hScaleDef, hRDef]
  unfold osSinChi osCosChi
  change _ = 2 * (Aderiv * (rc / D) + σ * ((1 - rc ^ 2 / 4) / D)) /
    (A * (rc / D)) / 2 * ((A / D) ^ 2 * V)
  field_simp [hD.ne',hA.ne',hrc.ne']
  dsimp [D]
  ring

/-- The inward expansion remains strictly negative, and the outward expansion vanishes
exactly at the unique radius crossing along the regular collapsing branch. -/
theorem os_boundary_null_expansion_horizon_crossing {am rc : ℝ}
    (ham : 0 < am) (hrc : 0 < rc) (hrc₂ : rc < 2) :
    ∃ τH ∈ Ioo 0 (osCollapseTime am),
      osRadius am rc τH = 2 * osMass am rc ∧
      (∀ t ∈ Ico 0 (osCollapseTime am), osBoundaryNullExpansion am rc t (-1) < 0) ∧
      (∀ t ∈ Ico 0 τH, 0 < osBoundaryNullExpansion am rc t 1) ∧
      osBoundaryNullExpansion am rc τH 1 = 0 ∧
      (∀ t ∈ Ioo τH (osCollapseTime am), osBoundaryNullExpansion am rc t 1 < 0) := by
  let T := osCollapseTime am
  let R := osRadius am rc
  let C := osCosChi rc
  let M := osMass am rc
  have hT : 0 < T := by dsimp [T, osCollapseTime]; positivity
  have hC : 0 < C := osCosChi_pos hrc₂ hrc
  have hTime (t : ℝ) (ht : t ∈ Ico 0 T) : t ∈ osInterval am := by
    change -T < t ∧ t < T
    exact ⟨(neg_lt_zero.mpr hT).trans_le ht.1, ht.2⟩
  have hRadialNonpos (t : ℝ) (ht : t ∈ Ico 0 T) : deriv R t ≤ 0 := by
    have htClosed : t ∈ Icc 0 T := ⟨ht.1, ht.2.le⟩
    have hD : DifferentiableAt ℝ R t := (osRadius_hasDerivAt (rc := rc) ham (hTime t ht)).differentiableAt
    have hWithin : derivWithin R (Icc 0 T) t = deriv R t :=
      hD.hasDerivAt.hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hT t htClosed)
    rw [← hWithin]
    exact (osRadius_strictAntiOn ham hrc).antitoneOn.derivWithin_nonpos
  have hProduct (t : ℝ) (ht : t ∈ Ico 0 T) :
      (deriv R t + C) * (deriv R t - C) = 2 * M / R t - 1 := by
    have hRadial := (os_boundary_radial ham hrc (hTime t ht)).1
    have hEnergy := (os_mass ham hrc hrc₂).2.2.2.1
    change deriv R t ^ 2 = 2 * M / R t - 2 * M / R 0 at hRadial
    change C ^ 2 = 1 - 2 * M / R 0 at hEnergy
    linear_combination hRadial - hEnergy
  have hExpand (t σ : ℝ) (ht : t ∈ Ico 0 T) (hσ : σ ^ 2 = 1) :
      osBoundaryNullExpansion am rc t σ = 2 * (deriv R t + σ * C) / R t :=
    (os_boundary_null_expansion_formula ham hrc (hTime t ht) hσ).2.2.2.2
  have hInNeg (t : ℝ) (ht : t ∈ Ico 0 T) : deriv R t - C < 0 := by
    linarith [hRadialNonpos t ht]
  have hPositiveR (t : ℝ) (ht : t ∈ Ico 0 T) : 0 < R t :=
    osRadius_pos ham hrc (hTime t ht)
  obtain ⟨τH, hτH, hAt, hBefore, hAfter⟩ := os_horizon_crossing ham hrc hrc₂
  have hH : τH ∈ Ico 0 T := ⟨hτH.1.le, hτH.2⟩
  refine ⟨τH, hτH, hAt, ?_, ?_, ?_, ?_⟩
  · intro t ht
    rw [hExpand t (-1) ht (by norm_num)]
    apply div_neg_of_neg_of_pos _ (hPositiveR t ht)
    have h := hInNeg t ht
    linarith
  · intro t ht
    have hDomain : t ∈ Ico 0 T := ⟨ht.1, ht.2.trans hτH.2⟩
    have hProd : (deriv R t + C) * (deriv R t - C) < 0 := by
      rw [hProduct t hDomain]
      have hs := (div_lt_one (hPositiveR t hDomain)).mpr (hBefore t ht)
      linarith
    have hOut : 0 < deriv R t + C := by
      by_contra! hn
      exact (not_le_of_gt hProd) (mul_nonneg_of_nonpos_of_nonpos hn (hInNeg t hDomain).le)
    rw [hExpand t 1 hDomain (by norm_num), one_mul]
    exact div_pos (mul_pos (by norm_num) hOut) (hPositiveR t hDomain)
  · have hZero : (deriv R τH + C) * (deriv R τH - C) = 0 := by
      rw [hProduct τH hH]
      change 2 * M / R τH - 1 = 0
      have hAt' : R τH = 2 * M := hAt
      rw [← hAt', div_self (hPositiveR τH hH).ne', sub_self]
    have hOut : deriv R τH + C = 0 := (mul_eq_zero.mp hZero).resolve_right (hInNeg τH hH).ne
    rw [hExpand τH 1 hH (by norm_num), one_mul, hOut, mul_zero, zero_div]
  · intro t ht
    have hDomain : t ∈ Ico 0 T := ⟨hτH.1.le.trans ht.1.le, ht.2⟩
    have hProd : 0 < (deriv R t + C) * (deriv R t - C) := by
      rw [hProduct t hDomain]
      have hs := (one_lt_div (hPositiveR t hDomain)).mpr (hAfter t ⟨ht.1, ht.2.le⟩)
      linarith
    have hOut : deriv R t + C < 0 := by
      by_contra! hn
      exact (not_le_of_gt hProd) (mul_nonpos_of_nonneg_of_nonpos hn (hInNeg t hDomain).le)
    rw [hExpand t 1 hDomain (by norm_num), one_mul]
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num) hOut)
      (hPositiveR t hDomain)

end Coelestis.GeneralRelativity
