import Coelestis.Microstructure.MullinsSekerkaContinuousTangentialFlux
import Coelestis.Microstructure.MullinsSekerkaSectoralModes

/-!
# MK-12 · Sharp instability threshold for actual exterior sectoral velocities

The one-sided quasistatic sectoral calculation follows Mullins and Sekerka
(1963), `mullins1963morphological`, doi:10.1063/1.1702607.

The shape is a real sectoral eigenmode normalized to one at the chart
centre. For each nearby shifted radius, the exterior field is the
radial base plus the decaying harmonic extension of the capillary
trace correction at that point. The exact chart curvature imposes
Gibbs–Thomson there. The exterior derivative supplies the radial
component of the physical normal velocity.

Each degree has a strict negative, zero or positive velocity variation
as its capillary radius is crossed. The lowest shape threshold is
14Γ/Δ. At that radius only the quadrupole is marginal, and every higher
degree still has negative variation. This is local in shape and uses a
frozen reference radius.

Local proof author: GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Filter Matrix Set
open scoped Matrix Topology

namespace Coelestis.Microstructure

/-- Quasistatic exterior sectoral disturbance with amplitude determined by
the exact radial-graph Gibbs–Thomson trace at the chart centre. -/
noncomputable def mullinsSekerkaSectoralExteriorField (m : ℕ) (Δ Γ R e r x y : ℝ) : ℝ :=
  let Y := mullinsSekerkaSectoral m
  let s := R + e * Y 0 0
  let A := Γ * mullinsSekerkaRadialChartCurvature (fun x' y' => R + e * Y x' y') -
    mullinsSekerkaRadialField Δ Γ R s
  mullinsSekerkaRadialField Δ Γ R r + A * (s / r) ^ (m + 2) * Y x y

private theorem sectoralConstantChartCurvature (R : ℝ) (hR : 0 < R) :
    mullinsSekerkaRadialChartCurvature (fun _ _ => R) = 2 / R := by
  let D (n : ℕ) (x y : ℝ) (i : Fin 3) := iteratedDeriv n
    (fun v => mullinsSekerkaRadialChartLine (fun _ => R) x y v i) 0
  have hJets (x y : ℝ) :
      D 1 x y = ![R * x, R * y, 0] ∧ D 2 x y = ![0, 0, -(R * (x ^ 2 + y ^ 2))] := by
    simpa [D, iteratedDeriv_const] using mullinsSekerka_radial_chart_line_jets
      (fun _ => R) x y contDiffAt_const
  obtain ⟨hx, hxx⟩ := hJets 1 0
  obtain ⟨hy, hyy⟩ := hJets 0 1
  have hxy := (hJets 1 1).2
  change mullinsSekerkaSurfaceJetCurvature (D 1 1 0) (D 1 0 1) (D 2 1 0)
    (fun i => (D 2 1 1 i - D 2 1 0 i - D 2 0 1 i) / 2) (D 2 0 1) = _
  rw [hx, hy, hxx, hyy, hxy]
  have hmixed : (fun i => ((![0, 0, -(R * ((1 : ℝ) ^ 2 + 1 ^ 2))] : Fin 3 → ℝ) i -
      (![0, 0, -(R * (1 ^ 2 + 0 ^ 2))]) i - (![0, 0, -(R * (0 ^ 2 + 1 ^ 2))]) i) / 2) =
      ![0, 0, 0] := by
    funext i
    fin_cases i <;> norm_num
    ring
  rw [hmixed]
  have hJet : mullinsSekerkaRadialJetCurvature R 0 0 0 0 0 = 2 / R := by
    rw [mullinsSekerka_radial_jet_curvature_eq R 0 0 0 0 0 hR]
    simp [Real.sqrt_sq hR.le]
    field_simp [hR.ne']
    ring
  simpa [mullinsSekerkaRadialJetCurvature] using hJet

private theorem sectoralEquatorJet (m : ℕ) (hm : 0 < m)
    (hX : ContDiffAt ℝ 2 (fun x => mullinsSekerkaSectoral m x 0) 0) :
    iteratedDeriv 2 (fun x => mullinsSekerkaSectoral m x 0) 0 +
      iteratedDeriv 2 (mullinsSekerkaSectoral m 0) 0 =
      -(((m : ℝ) + 1) * ((m : ℝ) + 2)) * mullinsSekerkaSectoral m 0 0 := by
  let Y := mullinsSekerkaSectoral m
  have hAngular := mullinsSekerka_sectoral_eigenvalue m hm 0 0 (by norm_num)
  change mullinsSekerkaAngularLaplace Y 0 0 =
    -((m : ℝ) + 1) * ((m : ℝ) + 2) * Y 0 0 at hAngular
  have hDX := ((hX.derivWithin (m := 1) (by decide)).differentiableAt (by decide)).hasDerivAt
  have hWeight : HasDerivAt (fun x : ℝ => 1 - x ^ 2) 0 0 := by
    simpa [Pi.pow_apply] using (((hasDerivAt_id' (0 : ℝ)).pow 2).const_sub 1)
  have heq : mullinsSekerkaAngularLaplace Y 0 0 =
      deriv (deriv (fun x => Y x 0)) 0 + deriv (deriv (Y 0)) 0 := by
    unfold mullinsSekerkaAngularLaplace
    rw [(hWeight.fun_mul hDX).deriv]
    norm_num [Y]
  rw [heq] at hAngular
  have hSecond (f : ℝ → ℝ) : iteratedDeriv 2 f = deriv (deriv f) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  simpa only [hSecond, neg_mul] using hAngular

set_option maxHeartbeats 600000 in
/-- The actual sectoral exterior field realizes the mode exponent as the
first variation of its normal velocity at the sphere. -/
theorem mullinsSekerka_sectoral_exterior_velocity_deriv
    (m : ℕ) (Δ Γ R M : ℝ) (hm : 0 < m) (hR : 0 < R) :
    HasDerivAt (mullinsSekerkaMovingExteriorVelocity R M (mullinsSekerkaSectoral m)
      (mullinsSekerkaSectoralExteriorField m Δ Γ R)) (mullinsSekerkaModeGrowth m Δ Γ R M) 0 := by
  let Y := mullinsSekerkaSectoral m
  let s (e : ℝ) := R + e * Y 0 0
  let κ (e : ℝ) := mullinsSekerkaRadialChartCurvature (fun x y => R + e * Y x y)
  let A (e : ℝ) := Γ * κ e - mullinsSekerkaRadialField Δ Γ R (s e)
  let F (e r : ℝ) := A e * (s e / r) ^ (m + 2)
  let u := mullinsSekerkaSectoralExteriorField m Δ Γ R
  have hNorm : Y 0 0 = 1 := (mullinsSekerka_sectoral_periodic_normalized m).2
  have hs0 : s 0 = R := by simp [s]
  have hs : ContinuousAt s 0 := by unfold s; fun_prop
  have hsPos : ∀ᶠ e in 𝓝 (0 : ℝ), 0 < s e :=
    continuousAt_const.eventually_lt hs (by simpa only [hs0] using hR)
  have hSmooth : ContDiffAt ℝ 2 (Function.uncurry Y) (0, 0) := by
    have hPolar : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => 1 - z.1 ^ 2) (0, 0) := by fun_prop
    have hPolar0 : (fun z : ℝ × ℝ => 1 - z.1 ^ 2) (0, 0) ≠ 0 := by norm_num
    exact (hPolar.rpow_const_of_ne hPolar0).mul
      (show ContDiffAt ℝ 2 (fun z : ℝ × ℝ => Real.cos (((m : ℝ) + 1) * z.2)) (0, 0)
        by fun_prop)
  have hX : ContDiffAt ℝ 2 (fun x => Y x 0) 0 := by
    change ContDiffAt ℝ 2 (Function.uncurry Y ∘ fun x : ℝ => (x, (0 : ℝ))) 0
    exact hSmooth.comp (f := fun x : ℝ => (x, (0 : ℝ))) 0 (by fun_prop)
  have hY : ContDiffAt ℝ 2 (Y 0) 0 := by
    change ContDiffAt ℝ 2 (Function.uncurry Y ∘ fun y : ℝ => ((0 : ℝ), y)) 0
    exact hSmooth.comp (f := fun y : ℝ => ((0 : ℝ), y)) 0 (by fun_prop)
  have hAngular := mullinsSekerka_sectoral_eigenvalue m hm 0 0 (by norm_num)
  change mullinsSekerkaAngularLaplace Y 0 0 =
    -((m : ℝ) + 1) * ((m : ℝ) + 2) * Y 0 0 at hAngular
  have hMode := sectoralEquatorJet m hm hX
  have hTrace : ∀ᶠ e in 𝓝 (0 : ℝ), u e (s e) 0 0 = Γ * κ e := by
    filter_upwards [hsPos] with e he
    change mullinsSekerkaRadialField Δ Γ R (s e) + F e (s e) * Y 0 0 = Γ * κ e
    simp [F, he.ne', hNorm, A]
  have hBaseValue : mullinsSekerkaRadialField Δ Γ R R = 2 * Γ / R := by
    unfold mullinsSekerkaRadialField
    field_simp [hR.ne']
    <;> ring
  have hA0 : A 0 = 0 := by
    simp only [A, κ, zero_mul, add_zero, hs0, sectoralConstantChartCurvature R hR, hBaseValue]
    ring
  have hBase (x y : ℝ) : u 0 R x y = 2 * Γ / R := by
    change mullinsSekerkaRadialField Δ Γ R R + F 0 R * Y x y = 2 * Γ / R
    simp [F, hA0, hBaseValue]
  have hExterior : ∀ᶠ e in 𝓝 (0 : ℝ),
      (∀ r ≥ s e, u e r 0 0 = mullinsSekerkaRadialField Δ Γ R r + F e r * Y 0 0) ∧
      (∀ r > s e, DifferentiableAt ℝ (F e) r) ∧
      (∀ r > s e, DifferentiableAt ℝ (deriv (F e)) r) ∧
      (∀ r > s e,
        r ^ 2 * deriv (deriv fun t => F e t * Y 0 0) r +
          2 * r * deriv (fun t => F e t * Y 0 0) r +
          mullinsSekerkaAngularLaplace (fun x y => F e r * Y x y) 0 0 = 0) ∧
      Tendsto (F e) atTop (𝓝 0) ∧ ContinuousWithinAt (F e) (Ici (s e)) (s e) := by
    filter_upwards [hsPos] with e hse
    have hF (r : ℝ) (hr : 0 < r) : ContDiffAt ℝ 2 (F e) r := by
      have hr0 := hr.ne'
      unfold F
      fun_prop
    refine ⟨fun _ _ => rfl, fun r hr => (hF r (hse.trans hr)).differentiableAt (by decide),
      fun r hr => ((hF r (hse.trans hr)).derivWithin (m := 1) (by decide)).differentiableAt
        (by decide), ?_, ?_, (hF (s e) hse).continuousAt.continuousWithinAt⟩
    · intro r hr
      let P (t : ℝ) := (s e / t) ^ (m + 2)
      have hLap := mullinsSekerka_sectoral_exterior_harmonic m hm (s e) r 0 0 (hse.trans hr)
        (by norm_num)
      change r ^ 2 * deriv (deriv fun t => P t * Y 0 0) r +
        2 * r * deriv (fun t => P t * Y 0 0) r +
        mullinsSekerkaAngularLaplace (fun x y => P r * Y x y) 0 0 = 0 at hLap
      rw [mullinsSekerka_separated_laplace_reduce] at hLap ⊢
      have hF' : deriv (F e) = fun t => A e * deriv P t := deriv_const_mul_field' _
      have hF'' : deriv (deriv (F e)) r = A e * deriv (deriv P) r := by
        rw [hF', deriv_const_mul_field]
      rw [hF'', hF']
      change (r ^ 2 * (A e * deriv (deriv P) r) + 2 * r * (A e * deriv P r)) * Y 0 0 +
        (A e * P r) * mullinsSekerkaAngularLaplace Y 0 0 = 0
      linear_combination A e * hLap
    · have hLim := ((tendsto_inv_atTop_zero.const_mul (s e)).pow (m + 2)).const_mul (A e)
      change Tendsto (fun r => A e * (s e / r) ^ (m + 2)) atTop (𝓝 0)
      simpa [div_eq_mul_inv] using hLim
  have hAc : ContinuousAt A 0 := by
    have hCurv := (mullinsSekerka_radial_chart_curvature_deriv R Y hR hSmooth).continuousAt
    have hRad : ContinuousAt (mullinsSekerkaRadialField Δ Γ R) (s 0) :=
      (mullinsSekerka_radialField_hasDerivAt Δ Γ R (s 0) (by simpa [hs0] using hR.ne')).continuousAt
    exact (hCurv.const_mul Γ).sub (hRad.comp hs)
  have hFc : ContinuousAt (fun e => F e (s e)) 0 := by
    have hNear : (fun e => F e (s e)) =ᶠ[𝓝 (0 : ℝ)] A := by
      filter_upwards [hsPos] with e he
      simp [F, he.ne']
    exact hAc.congr hNear.symm
  have hT₁eq (e : ℝ) :
      mullinsSekerkaChartGradient u e (s e) 0 = F e (s e) * deriv (fun x => Y x 0) 0 / s e := by
    change deriv (fun x => mullinsSekerkaRadialField Δ Γ R (s e) + F e (s e) * Y x 0) 0 / s e = _
    rw [((hX.differentiableAt (by decide)).hasDerivAt.const_mul (F e (s e)) |>.const_add
      (mullinsSekerkaRadialField Δ Γ R (s e))).deriv]
  have hT₂eq (e : ℝ) :
      mullinsSekerkaChartGradient u e (s e) 1 = F e (s e) * deriv (Y 0) 0 / s e := by
    change deriv (fun y => mullinsSekerkaRadialField Δ Γ R (s e) + F e (s e) * Y 0 y) 0 / s e = _
    rw [((hY.differentiableAt (by decide)).hasDerivAt.const_mul (F e (s e)) |>.const_add
      (mullinsSekerkaRadialField Δ Γ R (s e))).deriv]
  have hsNe : s 0 ≠ 0 := by simpa only [hs0] using hR.ne'
  have hT₁ : ContinuousAt (fun e => mullinsSekerkaChartGradient u e (s e) 0) 0 := by
    simpa only [hT₁eq] using (hFc.mul_const (deriv (fun x => Y x 0) 0)).div₀ hs hsNe
  have hT₂ : ContinuousAt (fun e => mullinsSekerkaChartGradient u e (s e) 1) 0 := by
    simpa only [hT₂eq] using (hFc.mul_const (deriv (Y 0) 0)).div₀ hs hsNe
  simpa only [hNorm, one_mul] using mullinsSekerka_moving_exterior_velocity_mode_deriv_of_continuous
    m Δ Γ R M Y u F Y 0 0 hR hSmooth hMode hAngular (by rw [hNorm]; norm_num)
    hExterior hTrace hBase hT₁ hT₂

/-- For the sectoral exterior velocity, all three mode signs follow from
the capillary radius. The quadrupole is the first growing mode and the only
marginal shape degree at the first threshold. -/
theorem mullinsSekerka_sectoral_exterior_instability_threshold
    (Δ Γ R M : ℝ) (hΔ : 0 < Δ) (hΓ : 0 ≤ Γ) (hR : 0 < R) (hM : 0 < M) :
    let d := fun m => deriv (mullinsSekerkaMovingExteriorVelocity R M (mullinsSekerkaSectoral m)
      (mullinsSekerkaSectoralExteriorField m Δ Γ R)) 0
    (∀ m > 0,
      (d m < 0 ↔ R < Γ * mullinsSekerkaModeFactor m / Δ) ∧
      (d m = 0 ↔ R = Γ * mullinsSekerkaModeFactor m / Δ) ∧
      (0 < d m ↔ Γ * mullinsSekerkaModeFactor m / Δ < R)) ∧
    ((∃ m > 0, 0 < d m) ↔ 14 * Γ / Δ < R) ∧
    (0 < d 1 ↔ 14 * Γ / Δ < R) ∧
    (R = 14 * Γ / Δ → d 1 = 0 ∧ ∀ m > 1, d m < 0) := by
  let d := fun m => deriv (mullinsSekerkaMovingExteriorVelocity R M (mullinsSekerkaSectoral m)
    (mullinsSekerkaSectoralExteriorField m Δ Γ R)) 0
  have hd (m : ℕ) (hm : 0 < m) : d m = mullinsSekerkaModeGrowth m Δ Γ R M :=
    (mullinsSekerka_sectoral_exterior_velocity_deriv m Δ Γ R M hm hR).deriv
  have hSigns (m : ℕ) (hm : 0 < m) :
      (d m < 0 ↔ R < Γ * mullinsSekerkaModeFactor m / Δ) ∧
      (d m = 0 ↔ R = Γ * mullinsSekerkaModeFactor m / Δ) ∧
      (0 < d m ↔ Γ * mullinsSekerkaModeFactor m / Δ < R) := by
    have hmR : (0 : ℝ) < m := by exact_mod_cast hm
    have hScale : 0 < M * (m : ℝ) / R ^ 3 := by positivity
    rw [hd m hm, mullinsSekerkaModeGrowth_factor m Δ Γ R M hR]
    rw [mul_neg_iff, mul_eq_zero_iff_left hScale.ne',
      mul_pos_iff_of_pos_left hScale, sub_neg, sub_eq_zero, sub_pos,
      lt_div_iff₀ hΔ, eq_div_iff hΔ.ne', div_lt_iff₀ hΔ]
    simp [hScale, not_lt_of_ge hScale.le, mul_comm R Δ]
  have hQuadFactor : Γ * mullinsSekerkaModeFactor 1 / Δ = 14 * Γ / Δ := by
    norm_num [mullinsSekerkaModeFactor, mul_comm]
  have hQuadPos : 0 < d 1 ↔ 14 * Γ / Δ < R := by
    simpa only [hQuadFactor] using (hSigns 1 (by norm_num)).2.2
  refine ⟨hSigns, ?_, hQuadPos, ?_⟩
  · constructor
    · rintro ⟨m, hm, hg⟩
      exact (mullinsSekerka_shape_instability Δ Γ R M hΔ hΓ hR hM).mp
        ⟨m, hm, (hd m hm) ▸ hg⟩
    · intro hg
      exact ⟨1, by norm_num, hQuadPos.mpr hg⟩
  · intro hFirst
    have hFirstEq : R * Δ = 14 * Γ := (eq_div_iff hΔ.ne').mp hFirst
    have hΓpos : 0 < Γ := by
      have hProduct := mul_pos hR hΔ
      linarith
    refine ⟨(hSigns 1 (by norm_num)).2.1.mpr (hFirst.trans hQuadFactor.symm), ?_⟩
    intro m hm
    have hmR : (1 : ℝ) < m := by exact_mod_cast hm
    have hFactor : 14 < mullinsSekerkaModeFactor m := by
      unfold mullinsSekerkaModeFactor
      nlinarith [mul_pos (sub_pos.mpr hmR) (show 0 < (m : ℝ) + 6 by linarith)]
    apply (hSigns m (by omega)).1.mpr
    rw [lt_div_iff₀ hΔ, hFirstEq]
    nlinarith [mul_lt_mul_of_pos_left hFactor hΓpos]

end Coelestis.Microstructure
