import Coelestis.Microstructure.AllenCahnRadialAnnulusConjugation

/-!
# MK-14 · Nonlinear forcing bounds for the conjugated radial equation

Clamp the physical Allen–Cahn field to a bounded interval only inside
the cubic reaction. The clipped source and the original source agree
whenever the physical field lies in that interval. The positive
radial weight cancels in the difference of reaction terms, giving a
uniform Lipschitz estimate in the conjugated unknown away from the
origin. The corresponding amplitude bound controls the source on a
supremum-norm ball. A pure constant phase near a positive endpoint
gives zero source there when the conjugated unknown vanishes.

These bounds concern the forcing term for a prospective Dirichlet heat
integral equation. The interval heat construction and subsequent
existence and regularity arguments are separate. The radial
sharp-interface setting is that of Evans, Soner and Souganidis (1992),
`evans1992phase`, doi:10.1002/cpa.3160450903.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open scoped Topology

namespace Coelestis.Microstructure

/-- The conjugated source with the physical field clipped only in its cubic reaction. -/
noncomputable def allenCahnAnnulusClippedSource (ε m M : ℝ) (f : ℝ → ℝ)
    (x z : ℝ) : ℝ :=
  let w := x ^ (-m / 2)
  let u := max (-M) (min M (f x + w * z))
  m * (2 - m) / (4 * x ^ 2) * z +
    (deriv (deriv f) x + m / x * deriv f x + 1 / ε ^ 2 * (u - u ^ 3)) / w

private theorem annulus_clamp_abs_le {M : ℝ} (hM : 0 ≤ M) (x : ℝ) :
    |max (-M) (min M x)| ≤ M := by
  exact abs_le.mpr ⟨le_max_left _ _,
    max_le (by linarith) (min_le_left _ _)⟩

private theorem annulus_clamp_nonexpansive (M u v : ℝ) :
    |max (-M) (min M u) - max (-M) (min M v)| ≤ |u - v| := by
  have hMax := abs_max_sub_max_le_max (-M) (min M u) (-M) (min M v)
  have hMin := abs_min_sub_min_le_max M u M v
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg (min M u - min M v))] at hMax
  rw [sub_self, abs_zero, max_eq_right (abs_nonneg (u - v))] at hMin
  exact hMax.trans hMin

private theorem annulus_cubic_lipschitz {M u v : ℝ} (hM : 0 ≤ M)
    (hu : |u| ≤ M) (hv : |v| ≤ M) :
    |(u - u ^ 3) - (v - v ^ 3)| ≤ max 1 (3 * M ^ 2 - 1) * |u - v| := by
  have hU : u ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hM])
  have hV : v ^ 2 ≤ M ^ 2 := sq_le_sq.mpr (by rwa [abs_of_nonneg hM])
  have hUV : u * v ≤ M ^ 2 := calc
    u * v ≤ |u * v| := le_abs_self _
    _ = |u| * |v| := abs_mul _ _
    _ ≤ M ^ 2 := by simpa only [pow_two] using mul_le_mul hu hv (abs_nonneg v) hM
  have hSum : 0 ≤ u ^ 2 + u * v + v ^ 2 := by
    nlinarith only [sq_nonneg (u + v), sq_nonneg u, sq_nonneg v]
  have hCoefficient : |1 - (u ^ 2 + u * v + v ^ 2)| ≤ max 1 (3 * M ^ 2 - 1) := by
    apply abs_le.mpr
    exact ⟨by linarith only [hU, hV, hUV, le_max_right 1 (3 * M ^ 2 - 1)],
      by linarith only [hSum, le_max_left 1 (3 * M ^ 2 - 1)]⟩
  rw [show (u - u ^ 3) - (v - v ^ 3) = (1 - (u ^ 2 + u * v + v ^ 2)) * (u - v)
    by ring, abs_mul]
  exact mul_le_mul_of_nonneg_right hCoefficient (abs_nonneg _)

/-- Clipping has no effect in the physical interval where the untruncated
source is evaluated. -/
theorem allenCahn_annulus_clipped_source_eq (ε m M : ℝ) (f : ℝ → ℝ) (x z : ℝ)
    (hRange : |f x + x ^ (-m / 2) * z| ≤ M) :
    allenCahnAnnulusClippedSource ε m M f x z = allenCahnAnnulusLiftSource ε m f x z := by
  obtain ⟨hLower, hUpper⟩ := abs_le.mp hRange
  simp only [allenCahnAnnulusClippedSource, allenCahnAnnulusLiftSource,
    min_eq_right hUpper, max_eq_right hLower]

set_option maxHeartbeats 900000 in
/-- A single constant bounds source differences at every radius
at least `a`. The magnitude bound supplies the source estimate on
a supremum-norm ball about zero. -/
theorem allenCahn_annulus_clipped_source_bounds (ε m M a : ℝ) (f : ℝ → ℝ)
    (ha : 0 < a) (hM : 0 ≤ M) (hε : 0 < ε) :
    let L := |m * (2 - m)| / (4 * a ^ 2) + max 1 (3 * M ^ 2 - 1) / ε ^ 2
    (∀ x ≥ a, ∀ z z', |allenCahnAnnulusClippedSource ε m M f x z -
        allenCahnAnnulusClippedSource ε m M f x z'| ≤ L * |z - z'|) ∧
    ∀ x ≥ a, ∀ z, |allenCahnAnnulusClippedSource ε m M f x z| ≤
      |allenCahnAnnulusClippedSource ε m M f x 0| + L * |z| := by
  let L := |m * (2 - m)| / (4 * a ^ 2) + max 1 (3 * M ^ 2 - 1) / ε ^ 2
  let F := allenCahnAnnulusClippedSource ε m M f
  have hLip (x : ℝ) (hax : a ≤ x) (z z' : ℝ) : |F x z - F x z'| ≤ L * |z - z'| := by
    have hx : 0 < x := ha.trans_le hax
    let w := x ^ (-m / 2)
    let P := m * (2 - m) / (4 * x ^ 2)
    let K := max 1 (3 * M ^ 2 - 1)
    let B := deriv (deriv f) x + m / x * deriv f x
    let c := 1 / ε ^ 2
    let C := fun q : ℝ => max (-M) (min M (f x + w * q))
    have hw : 0 < w := Real.rpow_pos_of_pos hx _
    have hK : 0 ≤ K := (by norm_num : (0 : ℝ) ≤ 1).trans (le_max_left _ _)
    have hc : 0 ≤ c := by unfold c; positivity
    have hP : |P| ≤ |m * (2 - m)| / (4 * a ^ 2) := by
      have hDen : 0 < 4 * x ^ 2 := by positivity
      have hSquare : a ^ 2 ≤ x ^ 2 := by
        nlinarith only [mul_nonneg (sub_nonneg.mpr hax) (show 0 ≤ x + a by positivity)]
      change |m * (2 - m) / (4 * x ^ 2)| ≤ _
      rw [abs_div, abs_of_pos hDen]
      exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) (by linarith)
    have hC : |C z - C z'| ≤ w * |z - z'| := by
      refine (annulus_clamp_nonexpansive M (f x + w * z) (f x + w * z')).trans_eq ?_
      rw [show f x + w * z - (f x + w * z') = w * (z - z') by ring, abs_mul, abs_of_pos hw]
    let D := (C z - C z ^ 3) - (C z' - C z' ^ 3)
    have hD : |D| ≤ K * (w * |z - z'|) :=
      (annulus_cubic_lipschitz hM (annulus_clamp_abs_le hM _) (annulus_clamp_abs_le hM _)).trans
        (mul_le_mul_of_nonneg_left hC hK)
    have hCubic : |c * D / w| ≤ (K / ε ^ 2) * |z - z'| := calc
      |c * D / w| = c * |D| / w := by rw [abs_div, abs_mul, abs_of_nonneg hc, abs_of_pos hw]
      _ ≤ c * (K * (w * |z - z'|)) / w :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD hc) hw.le
      _ = (K / ε ^ 2) * |z - z'| := by dsimp only [c]; field_simp [hw.ne']
    have hDifference : F x z - F x z' = P * (z - z') + c * D / w := by
      change (P * z + (B + c * (C z - C z ^ 3)) / w) -
        (P * z' + (B + c * (C z' - C z' ^ 3)) / w) = _
      dsimp only [D]
      ring
    calc
      |F x z - F x z'| = |P * (z - z') + c * D / w| := by rw [hDifference]
      _ ≤ |P| * |z - z'| + |c * D / w| := by
        rw [← abs_mul]
        exact abs_add_le _ _
      _ ≤ L * |z - z'| := by
        unfold L
        rw [add_mul]
        exact add_le_add (mul_le_mul_of_nonneg_right hP (abs_nonneg _)) hCubic
  refine ⟨hLip, ?_⟩
  intro x hax z
  calc
    |F x z| = |(F x z - F x 0) + F x 0| := by rw [sub_add_cancel]
    _ ≤ |F x z - F x 0| + |F x 0| := abs_add_le _ _
    _ ≤ |F x 0| + L * |z| := by
      rw [add_comm |F x 0|]
      exact add_le_add (by simpa only [sub_zero] using hLip x hax z 0) le_rfl

/-- At a pure phase whose lift is constant in a neighborhood, the clipped
forcing vanishes for zero conjugated Dirichlet value. -/
theorem allenCahn_annulus_clipped_source_pure_endpoint (ε m M : ℝ) (f : ℝ → ℝ)
    (x σ : ℝ) (hM : 1 ≤ M) (hσ : σ = -1 ∨ σ = 1)
    (hPhase : f =ᶠ[𝓝 x] (fun _ => σ)) :
    allenCahnAnnulusClippedSource ε m M f x 0 = 0 := by
  have hValue : f x = σ := hPhase.eq_of_nhds
  have hD : deriv f =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [hPhase.eventuallyEq_nhds] with y hy
    simpa using hy.deriv_eq
  have hFirst : deriv f x = 0 := hD.eq_of_nhds
  have hSecond : deriv (deriv f) x = 0 := by simpa using hD.deriv_eq
  have hAbs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hCubic : σ - σ ^ 3 = 0 := by rcases hσ with rfl | rfl <;> norm_num
  rw [allenCahn_annulus_clipped_source_eq ε m M f x 0 (by simpa [hValue, hAbs] using hM)]
  simp [allenCahnAnnulusLiftSource, hValue, hFirst, hSecond, hCubic]

end Coelestis.Microstructure
