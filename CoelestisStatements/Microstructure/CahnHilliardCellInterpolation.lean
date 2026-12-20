import CoelestisStatements.Microstructure.CahnHilliardPrimitiveLength

/-!
# MK-15 · Spatial interpolation on a one-dimensional periodic cell

Use total energy with W(u) = (1-u²)² and gradient coefficient κ = 2.
For mean-zero profiles below energy density 1/4, the squared concentration
mass M is at least D/3. Integration by parts against either primitive
gives M² ≤ E ∫P². The primitive based at zero has ∫P² ≤ D² M,
so E D² ≥ M. The centered primitive consequently satisfies (E L)² ≥ D/27.
This uses unnormalized integrals and is not a bound for arbitrary potentials.
-/

set_option autoImplicit false
open MeasureTheory Set
open Coelestis.PhaseTransformations
namespace Coelestis.Microstructure

noncomputable def chQuarticWell (z : ℝ) : ℝ := (1 - z ^ 2) ^ 2

theorem ch_cell_projection {D B : ℝ} (hD : 0 ≤ D) (hB : 0 < B)
    (j g : ℝ → ℝ) (hj : Continuous j) (hg : Continuous g)
    (hgB : (∫ x in (0 : ℝ)..D, g x ^ 2) ≤ B) :
    (∫ x in (0 : ℝ)..D, j x * g x) ^ 2 ≤ B * ∫ x in (0 : ℝ)..D, j x ^ 2 := by
  let q : ℝ := ∫ x in (0 : ℝ)..D, j x * g x
  let c : ℝ := q / B
  have hq : c * B = q := div_mul_cancel₀ q hB.ne'
  have hJ : IntervalIntegrable (fun x => j x^2) volume 0 D := (hj.pow 2).intervalIntegrable 0 D
  have hG : IntervalIntegrable (fun x => g x^2) volume 0 D := (hg.pow 2).intervalIntegrable 0 D
  have hJG : IntervalIntegrable (fun x => j x*g x) volume 0 D := (hj.mul hg).intervalIntegrable 0 D
  have quadratic :
      0 ≤ ∫ x in (0 : ℝ)..D, j x ^ 2 + c ^ 2 * g x ^ 2 - (2*c) * (j x * g x) := by
    apply intervalIntegral.integral_nonneg_of_forall hD
    intro x
    calc
      0 ≤ (j x - c * g x)^2 := sq_nonneg _
      _ = _ := by ring
  rw [intervalIntegral.integral_sub (hJ.add (hG.const_mul _)) (hJG.const_mul _),
    intervalIntegral.integral_add hJ (hG.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at quadratic
  change 0 ≤ (∫ x in (0 : ℝ)..D, j x ^ 2) +
    c ^ 2 * (∫ x in (0 : ℝ)..D, g x ^ 2) - 2*c*q at quadratic
  have htop := mul_le_mul_of_nonneg_left hgB (sq_nonneg c)
  have hsmall : c * q ≤ ∫ x in (0 : ℝ)..D, j x ^ 2 := by
    calc
      c*q = 2*c*q - c^2*B := by linear_combination c * hq
      _ ≤ _ := by linarith only [quadratic, htop]
  calc
    q^2 = (c*q)*B := by linear_combination -(q) * hq
    _ ≤ (∫ x in (0 : ℝ)..D, j x ^ 2)*B := mul_le_mul_of_nonneg_right hsmall hB.le
    _ = _ := mul_comm _ _

theorem ch_cell_primitive_mass {D : ℝ} (hD : 0 < D)
    (u : ℝ → ℝ) (hu : Continuous u) :
    (∫ x in (0 : ℝ)..D, (∫ y in (0 : ℝ)..x, u y) ^ 2) ≤
      D ^ 2 * ∫ x in (0 : ℝ)..D, u x ^ 2 := by
  let I (g : ℝ → ℝ) (a : ℝ) := ∫ x in (0 : ℝ)..a, g x
  have p_le (x : ℝ) (hx : x ∈ Set.Icc 0 D) : I u x ^ 2 ≤ D * I (fun z => u z ^ 2) D := by
    have hgBound : (∫ _ in (0 : ℝ)..x, (1 : ℝ) ^ 2) ≤ D := by
      simpa using hx.2
    have prefix_bound := ch_cell_projection hx.1 hD u (fun _ => 1) hu continuous_const hgBound
    have prefix_square :
        I (fun z => u z ^ 2) x ≤ I (fun z => u z ^ 2) D :=
      intervalIntegral.integral_mono_interval le_rfl hx.1 hx.2
        (Filter.Eventually.of_forall fun z => sq_nonneg (u z))
        ((hu.pow 2).intervalIntegrable 0 D)
    have h := prefix_bound.trans (mul_le_mul_of_nonneg_left prefix_square hD.le)
    simpa [I] using h
  have primitive_cont : Continuous (I u) := by
    apply continuous_iff_continuousAt.mpr
    intro x
    exact (intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable 0 x)
      hu.stronglyMeasurable.stronglyMeasurableAtFilter hu.continuousAt).continuousAt
  change I (fun x => I u x ^ 2) D ≤ _
  calc
    _ ≤ I (fun _ => D * I (fun z => u z ^ 2) D) D :=
      intervalIntegral.integral_mono_on hD.le ((primitive_cont.pow 2).intervalIntegrable 0 D)
        (continuous_const.intervalIntegrable 0 D) p_le
    _ = _ := by
      simp only [I, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      ring

theorem ch_cell_interpolation_arithmetic {D E M L : ℝ} (hD : 27 ≤ D) (hE : 0 < E)
    (hL : 0 ≤ L) (hm : D / 3 ≤ M)
    (hr : M ^ 2 ≤ E * (D ^ 2 * M)) (hc : M ^ 2 ≤ E * L ^ 2) :
    1 ≤ E * L := by
  have hDp : 0 < D := by linarith
  have hMp : 0 < M := by linarith
  have mass_le : M ≤ E * D ^ 2 := by
    apply le_of_mul_le_mul_right _ hMp
    simpa [pow_two, mul_assoc] using hr
  have scale : 1 ≤ 3 * E * D := by
    apply le_of_mul_le_mul_right _ hDp
    nlinarith only [hm, mass_le]
  have mass_square : (D / 3) ^ 2 ≤ M ^ 2 :=
    pow_le_pow_left₀ (by positivity) hm 2
  have e_mass : 1 ≤ E * M ^ 2 := by
    calc
      (1 : ℝ) ≤ D / 27 := by linarith
      _ = 1 * (D / 27) := (one_mul _).symm
      _ ≤ (3 * E * D) * (D / 27) := mul_le_mul_of_nonneg_right scale (by positivity)
      _ = E * (D / 3)^2 := by ring
      _ ≤ E * M^2 := mul_le_mul_of_nonneg_left mass_square hE.le
  apply le_of_pow_le_pow_left₀ (n := 2) (by norm_num) (by positivity : 0 ≤ E * L)
  have h := e_mass.trans (mul_le_mul_of_nonneg_left hc hE.le)
  convert h using 1 <;> ring

theorem ch_quartic_cell_interpolation {D : ℝ} (hD : 27 ≤ D)
    (c : ℝ → ℝ → ℝ) (t : ℝ) (hu : ContDiff ℝ 1 (c t))
    (hper : c t D = c t 0) (hmean : (∫ x in (0 : ℝ)..D, c t x) = 0)
    (hsmall : cahnHilliardEnergy chQuarticWell 2 D c t ≤ D / 4) :
    0 < cahnHilliardEnergy chQuarticWell 2 D c t ∧
      1 ≤ cahnHilliardEnergy chQuarticWell 2 D c t * chPrimitiveLength D c t := by
  let u := c t
  let E := cahnHilliardEnergy chQuarticWell 2 D c t
  let P := chPrimitive c t
  let M := ∫ x in (0 : ℝ)..D, u x ^ 2
  let energy : ℝ → ℝ := fun x => chQuarticWell (u x) + 2 * deriv u x ^ 2 / 2
  have hDp : 0 < D := by linarith
  have huc : Continuous u := hu.continuous
  have hud : Continuous (deriv u) := hu.continuous_deriv le_rfl
  have henergy : Continuous energy := by unfold energy chQuarticWell; fun_prop
  have hrange : ∫ x in (0 : ℝ)..D, deriv u x ^ 2 ≤ E := by
    apply intervalIntegral.integral_mono_on hDp.le ((hud.pow 2).intervalIntegrable 0 D)
      (henergy.intervalIntegrable 0 D)
    intro x _
    change deriv u x ^ 2 ≤ chQuarticWell (u x) + 2 * deriv u x ^ 2 / 2
    simpa [chQuarticWell] using (show 0 ≤ (1 - u x^2)^2 by positivity)
  have mass : D/3 ≤ M := by
    have hpoint (x : ℝ) : (1 : ℝ) ≤ energy x + 2 * u x^2 := by
      have : energy x + 2 * u x^2 = 1 + (u x^2)^2 + deriv u x^2 := by
        unfold energy chQuarticWell
        ring
      rw [this]
      linarith only [sq_nonneg (u x^2), sq_nonneg (deriv u x)]
    have hu2 : IntervalIntegrable (fun x => u x ^ 2) volume 0 D :=
      (huc.pow 2).intervalIntegrable 0 D
    have hM := hu2.const_mul 2
    have hi := intervalIntegral.integral_mono_on hDp.le
      (continuous_const.intervalIntegrable 0 D)
      ((henergy.intervalIntegrable 0 D).add hM) (fun x _ => hpoint x)
    have lower : D ≤ E + 2 * M := by
      change D ≤ (∫ x in (0 : ℝ)..D, energy x) + 2 * M
      simpa [intervalIntegral.integral_add (henergy.intervalIntegrable 0 D) hM,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const, M]
        using hi
    change E ≤ D/4 at hsmall
    linarith only [lower, hsmall, hDp]
  have hMpos : 0 < M := by linarith
  have prim_deriv (x : ℝ) : HasDerivAt P (u x) x :=
    intervalIntegral.integral_hasDerivAt_right (huc.intervalIntegrable 0 x)
      huc.stronglyMeasurable.stronglyMeasurableAtFilter huc.continuousAt
  have hP : Continuous P := continuous_iff_continuousAt.mpr fun x => (prim_deriv x).continuousAt
  have projection (a : ℝ) {B : ℝ} (hB : 0 < B) (hBE : E ≤ B) :
      M^2 ≤ B * ∫ x in (0 : ℝ)..D, (P x - a)^2 := by
    let F : ℝ → ℝ := fun x => P x - a
    have hf (x : ℝ) : HasDerivAt F (u x) x := (prim_deriv x).sub_const a
    have heq : F D * u D - F 0 * u 0 = 0 := by
      have hPD : P D = 0 := hmean
      have hP0 : P 0 = 0 := by simp [P, chPrimitive]
      have huD : u D = u 0 := hper
      simp [F, hPD, hP0, huD]
    have parts := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (a := (0 : ℝ)) (b := D) (fun x _ => hf x)
      (fun x _ => (hu.differentiable one_ne_zero x).hasDerivAt)
      (huc.intervalIntegrable 0 D) (hud.intervalIntegrable 0 D)
    change (∫ x in (0 : ℝ)..D, F x * deriv u x) = F D * u D - F 0 * u 0 -
      ∫ x in (0 : ℝ)..D, u x * u x at parts
    simp only [← pow_two] at parts
    rw [heq, zero_sub] at parts
    have projected := ch_cell_projection hDp.le hB F (deriv u) (hP.sub continuous_const)
      hud (hrange.trans hBE)
    rw [parts, neg_sq] at projected
    exact projected
  have raw_bound {B : ℝ} (hB : 0 < B) (hc : E ≤ B) : M^2 ≤ B * (D^2 * M) := by
    have integral_bound : ∫ x in (0 : ℝ)..D, P x ^ 2 ≤ D^2 * M :=
      ch_cell_primitive_mass hDp u huc
    have hp := projection 0 hB hc
    simp only [sub_zero] at hp
    exact hp.trans (mul_le_mul_of_nonneg_left integral_bound hB.le)
  have positive : 0 < E := by
    by_contra! hn
    have hd2 : D^2 ≠ 0 := pow_ne_zero 2 hDp.ne'
    have bound := raw_bound (B := M / D^2 / 2) (by positivity)
      (hn.trans (by positivity))
    have rescale : M / D^2 / 2 * (D^2 * M) = M^2 / 2 := by
      field_simp
      <;> ring
    rw [rescale] at bound
    nlinarith only [bound, sq_pos_of_pos hMpos]
  refine ⟨positive, ch_cell_interpolation_arithmetic hD positive (Real.sqrt_nonneg _)
    mass (raw_bound positive le_rfl) ?_⟩
  let average := (∫ x in (0 : ℝ)..D, P x) / D
  have variance : 0 ≤ ∫ x in (0 : ℝ)..D, (P x - average)^2 :=
    intervalIntegral.integral_nonneg_of_forall hDp.le fun _ => sq_nonneg _
  change M^2 ≤ E * (Real.sqrt (∫ x in (0 : ℝ)..D, (P x - average)^2))^2
  rw [Real.sq_sqrt variance]
  exact projection average positive le_rfl

end Coelestis.Microstructure
