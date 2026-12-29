import Coelestis.ContinuumMechanics.RayleighBenardContinuousPlateAssembly
import Coelestis.ContinuumMechanics.RayleighBenardContinuousVerticalAssembly

/-!
# FL-20 · Continuous horizontal positive-mode trajectories on the layer

Inverse mixed Plancherel constructs the Cartesian velocity, temperature and
pressure on the horizontally infinite reflected layer from arbitrary
positive-mode L² data. The velocity and temperature parities are encoded
by the normalized sine and cosine modes. The vertical constant transverse
sector has its own scalar heat evolution.

Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open MeasureTheory AddCircle
open scoped BigOperators ENNReal Matrix NNReal lp

namespace Coelestis.ContinuumMechanics

/-- Reconstruct actual continuous-horizontal velocity, temperature and pressure
on the doubled layer from arbitrary kinetic positive-mode data. The first two
velocity components and pressure are even. Vertical velocity and temperature
are odd. This construction is the positive vertical sector. -/
theorem rayleigh_continuous_positive_layer (Pr Ra : ℝ) (hPr : 0 ≤ Pr)
    (u₀ : Fin 3 → Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2) :
    letI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
    let Vertical := Lp ℂ 2 (haarAddCircle (T := (2 : ℝ)))
    let Layer := Lp (α := RayleighHorizontalFrequency) Vertical 2
    let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
    let LayerFourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency Vertical
    let ρ : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    ∃ v : ℝ≥0 → Fin 5 → Layer, Continuous v ∧ ∀ t : ℝ≥0,
      ∀ᵐ ξ ∂(volume : Measure RayleighHorizontalFrequency), ∀ i : Fin 5,
        let c := (AddCircle.fourierBasis (T := (2 : ℝ))).repr (LayerFourier (v t i) ξ)
        let mode (n : ℕ) := rayleighPositiveUnpack
          (rayleighContinuousMultiplier Pr Ra (t : ℝ) ((2 * Real.pi) • ξ, n)
            (rayleighPositivePack (fun k => Fourier (u₀ k) ξ n)))
        let a (n : ℕ) := ∑ j : Fin 3, rayleighContinuousPlateSymbols Pr Ra (ξ, n) i j * mode n j
        c 0 = 0 ∧ ∀ n : ℕ,
          c ((n : ℤ) + 1) = (if i = 2 ∨ i = 3 then -Complex.I * ρ else ρ) * a n ∧
          c (-((n : ℤ) + 1)) = (if i = 2 ∨ i = 3 then Complex.I * ρ else ρ) * a n := by
  letI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
  let Vertical := Lp ℂ 2 (haarAddCircle (T := (2 : ℝ)))
  let Layer := Lp (α := RayleighHorizontalFrequency) Vertical 2
  let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
  let LayerFourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency Vertical
  let ρ : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  let μ : Measure RayleighHorizontalFrequency := volume
  obtain ⟨u, hu, _, hU⟩ := rayleigh_continuous_positive_coefficients_unpacked Pr Ra hPr u₀
  obtain ⟨w, hw, hW⟩ := rayleigh_continuous_positive_plate_reconstruction Pr Ra u hu
  have hLift (i : Fin 5) : ∃ v : ℝ≥0 → Layer, Continuous v ∧ ∀ t : ℝ≥0, ∀ᵐ ξ ∂μ,
      let c := (AddCircle.fourierBasis (T := (2 : ℝ))).repr (LayerFourier (v t) ξ)
      c 0 = 0 ∧ ∀ n : ℕ,
        c ((n : ℤ) + 1) = (if i = 2 ∨ i = 3 then -Complex.I * ρ else ρ) * Fourier (w t i) ξ n ∧
        c (-((n : ℤ) + 1)) = (if i = 2 ∨ i = 3 then Complex.I * ρ else ρ) * Fourier (w t i) ξ n := by
    have hCont : Continuous (fun t => w t i) := (continuous_apply i).comp hw
    by_cases hi : i = 2 ∨ i = 3
    · simpa only [ite_eq_left hi] using rayleigh_continuous_odd_vertical_reconstruction (fun t => w t i) hCont
    · simpa only [ite_eq_right hi] using rayleigh_continuous_positive_cosine_reconstruction (fun t => w t i) hCont
  choose v hV hCoeff using hLift
  refine ⟨fun t i => v i t, continuous_pi hV, fun t => ?_⟩
  have hAll := ae_all_iff.2 (fun i => hCoeff i t)
  filter_upwards [hU t, hW t, hAll] with ξ hUξ hWξ hξ
  intro i
  dsimp only
  obtain ⟨hZero, hSides⟩ := hξ i
  refine ⟨hZero, fun n => ?_⟩
  have hPhysical : Fourier (w t i) ξ n = _ := hWξ n i
  have hSum : (∑ j : Fin 3, rayleighContinuousPlateSymbols Pr Ra (ξ, n) i j * Fourier (u t j) ξ n) =
      ∑ j : Fin 3, rayleighContinuousPlateSymbols Pr Ra (ξ, n) i j *
        rayleighPositiveUnpack
          (rayleighContinuousMultiplier Pr Ra (t : ℝ) ((2 * Real.pi) • ξ, n)
            (rayleighPositivePack fun k => Fourier (u₀ k) ξ n)) j := by
    refine Finset.sum_congr rfl (fun j _ => ?_)
    exact congrArg (fun a => rayleighContinuousPlateSymbols Pr Ra (ξ, n) i j * a) (hUξ n j)
  have hCoeffs := hSides n
  rw [hPhysical, hSum] at hCoeffs
  exact hCoeffs

set_option maxHeartbeats 1500000 in
/-- Cartesian initial values in the continuous horizontal layer are attained
by a strongly continuous Fourier evolution. Initial compatibility is expressed
in terms of the mixed Plancherel coefficients: horizontal velocities are even,
vertical velocity and temperature are odd, and velocity is solenoidal. -/
theorem rayleigh_continuous_cartesian_layer_initial_value (Pr Ra : ℝ) (hPr : 0 ≤ Pr) :
    letI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
    let Vertical := Lp ℂ 2 (haarAddCircle (T := (2 : ℝ)))
    let Layer := Lp (α := RayleighHorizontalFrequency) Vertical 2
    let H := Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2
    let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
    let LayerFourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency Vertical
    let ρ : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    ∀ v₀ : Fin 4 → Layer,
      (∀ᵐ η ∂(volume : Measure RayleighHorizontalFrequency),
        let c (i : Fin 4) := (AddCircle.fourierBasis (T := (2 : ℝ))).repr (LayerFourier (v₀ i) η)
        let ξ : RayleighHorizontalFrequency := (2 * Real.pi) • η
        ∀ j : ℤ,
          (∀ i : Fin 4, c i (-j) = if i = 2 ∨ i = 3 then -c i j else c i j) ∧
          (ξ 0 : ℂ) * c 0 j + (ξ 1 : ℂ) * c 1 j + (((j : ℝ) * Real.pi : ℝ) : ℂ) * c 2 j = 0) →
      ∃ (u₀ : Fin 3 → H) (v : ℝ≥0 → Fin 5 → Layer), Continuous v ∧
        (∀ i : Fin 4, v 0 i.castSucc = v₀ i) ∧ ∀ t : ℝ≥0,
        ∀ᵐ η ∂(volume : Measure RayleighHorizontalFrequency), ∀ i : Fin 5,
          let c := (AddCircle.fourierBasis (T := (2 : ℝ))).repr (LayerFourier (v t i) η)
          let mode (n : ℕ) := rayleighPositiveUnpack
            (rayleighContinuousMultiplier Pr Ra (t : ℝ) ((2 * Real.pi) • η, n)
              (rayleighPositivePack (fun k => Fourier (u₀ k) η n)))
          let a (n : ℕ) := ∑ j : Fin 3, rayleighContinuousPlateSymbols Pr Ra (η, n) i j * mode n j
          (c 0 = if h : i.val < 2 then
            rayleighContinuousTransverseZero (Pr * (2 * Real.pi) ^ 2) (t : ℝ) η
              ((AddCircle.fourierBasis (T := (2 : ℝ))).repr
                (LayerFourier (v₀ ⟨i.val, h.trans (by decide)⟩) η) 0)
              else 0) ∧
          ∀ n : ℕ,
            c ((n : ℤ) + 1) = (if i = 2 ∨ i = 3 then -Complex.I * ρ else ρ) * a n ∧
            c (-((n : ℤ) + 1)) = (if i = 2 ∨ i = 3 then Complex.I * ρ else ρ) * a n := by
  letI : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
  let Vertical := Lp ℂ 2 (haarAddCircle (T := (2 : ℝ)))
  let Layer := Lp (α := RayleighHorizontalFrequency) Vertical 2
  let H := Lp (α := RayleighHorizontalFrequency) (ℓ²(ℕ, ℂ)) 2
  let μ : Measure RayleighHorizontalFrequency := volume
  let H₀ := Lp ℂ 2 μ
  let Fourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency (ℓ²(ℕ, ℂ))
  let Fourier₀ := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency ℂ
  let LayerFourier := Lp.fourierTransformₗᵢ RayleighHorizontalFrequency Vertical
  let basis := AddCircle.fourierBasis (T := (2 : ℝ))
  let ρ : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  dsimp only
  intro v₀ hComp
  let c₀ (i : Fin 4) (η : RayleighHorizontalFrequency) := basis.repr (LayerFourier (v₀ i) η)
  have hDecode (i : Fin 4) : ∃ (u : H) (u₀ : H₀), ∀ᵐ η ∂μ,
      c₀ i η 0 = Fourier₀ u₀ η ∧ ∀ n : ℕ,
        c₀ i η ((n : ℤ) + 1) = (if i = 2 ∨ i = 3 then -Complex.I * ρ else ρ) * Fourier u η n ∧
        c₀ i η (-((n : ℤ) + 1)) = (if i = 2 ∨ i = 3 then Complex.I * ρ else ρ) * Fourier u η n := by
    by_cases hi : i = 2 ∨ i = 3
    · have hOdd : ∀ᵐ η ∂μ, ∀ j : ℤ, c₀ i η (-j) = -c₀ i η j := by
        filter_upwards [hComp] with η hη
        exact fun j => by simpa only [ite_eq_left hi] using (hη j).1 i
      obtain ⟨u, hu⟩ := rayleigh_continuous_decode_odd_vertical (v₀ i) hOdd
      refine ⟨u, 0, ?_⟩
      rw [map_zero]
      filter_upwards [hu, Lp.coeFn_zero ℂ 2 μ] with η hη hZero
      change (0 : H₀) η = 0 at hZero
      refine ⟨hη.1.trans hZero.symm, fun n => ?_⟩
      simpa only [ite_eq_left hi] using hη.2 n
    · have hEven : ∀ᵐ η ∂μ, ∀ j : ℤ, c₀ i η (-j) = c₀ i η j := by
        filter_upwards [hComp] with η hη
        exact fun j => by simpa only [ite_eq_right hi] using (hη j).1 i
      obtain ⟨u, u₀, hE⟩ := rayleigh_continuous_decode_even_sectors (v₀ i) hEven
      exact ⟨u, u₀, by simpa only [ite_eq_right hi] using hE⟩
  choose w₀ z₀ hData using hDecode
  have hDataAll : ∀ᵐ η ∂μ, ∀ i : Fin 4,
      c₀ i η 0 = Fourier₀ (z₀ i) η ∧ ∀ n : ℕ,
        c₀ i η ((n : ℤ) + 1) = (if i = 2 ∨ i = 3 then -Complex.I * ρ else ρ) * Fourier (w₀ i) η n ∧
        c₀ i η (-((n : ℤ) + 1)) = (if i = 2 ∨ i = 3 then Complex.I * ρ else ρ) * Fourier (w₀ i) η n :=
    ae_all_iff.2 hData
  have hDiv : ∀ᵐ η ∂μ, ∀ n : ℕ,
      let ξ : RayleighHorizontalFrequency := (2 * Real.pi) • η
      let z := ((n : ℝ) + 1) * Real.pi
      Complex.I * (ξ 0 : ℂ) * Fourier (w₀ 0) η n + Complex.I * (ξ 1 : ℂ) * Fourier (w₀ 1) η n +
        (z : ℂ) * Fourier (w₀ 2) η n = 0 := by
    filter_upwards [hDataAll, hComp] with η hD hη
    intro n
    let ξ : RayleighHorizontalFrequency := (2 * Real.pi) • η
    let z := ((n : ℝ) + 1) * Real.pi
    let U := Fourier (w₀ 0) η n
    let V := Fourier (w₀ 1) η n
    let W := Fourier (w₀ 2) η n
    have h₀ : c₀ 0 η ((n : ℤ) + 1) = ρ * U := by simpa [U] using ((hD 0).2 n).1
    have h₁ : c₀ 1 η ((n : ℤ) + 1) = ρ * V := by simpa [V] using ((hD 1).2 n).1
    have h₂ : c₀ 2 η ((n : ℤ) + 1) = (-Complex.I * ρ) * W := by simpa [W] using ((hD 2).2 n).1
    have h := (hη ((n : ℤ) + 1)).2
    have hz : ((((n : ℤ) + 1 : ℤ) : ℝ) * Real.pi : ℝ) = z := by push_cast; rfl
    change (ξ 0 : ℂ) * c₀ 0 η ((n : ℤ) + 1) + (ξ 1 : ℂ) * c₀ 1 η ((n : ℤ) + 1) +
      (((((n : ℤ) + 1 : ℤ) : ℝ) * Real.pi : ℝ) : ℂ) * c₀ 2 η ((n : ℤ) + 1) = 0 at h
    rw [hz, h₀, h₁, h₂] at h
    have hm : ρ ≠ 0 := Complex.ofReal_ne_zero.mpr (inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num)))
    change Complex.I * (ξ 0 : ℂ) * U + Complex.I * (ξ 1 : ℂ) * V + (z : ℂ) * W = 0
    apply (mul_eq_zero.mp ?_).resolve_left hm
    linear_combination Complex.I * h + ρ * (z : ℂ) * W * Complex.I_mul_I
  obtain ⟨u₀, w, hw, hw₀, hEvolution⟩ :=
    rayleigh_continuous_positive_cartesian_initial_value Pr Ra hPr w₀ hDiv
  have hPositive (i : Fin 5) : ∃ v : ℝ≥0 → Layer, Continuous v ∧ ∀ t : ℝ≥0, ∀ᵐ η ∂μ,
      let c := basis.repr (LayerFourier (v t) η)
      c 0 = 0 ∧ ∀ n : ℕ,
        c ((n : ℤ) + 1) = (if i = 2 ∨ i = 3 then -Complex.I * ρ else ρ) * Fourier (w t i) η n ∧
        c (-((n : ℤ) + 1)) = (if i = 2 ∨ i = 3 then Complex.I * ρ else ρ) * Fourier (w t i) η n := by
    have hCont : Continuous (fun t => w t i) := (continuous_apply i).comp hw
    by_cases hi : i = 2 ∨ i = 3
    · simpa only [ite_eq_left hi] using rayleigh_continuous_odd_vertical_reconstruction (fun t => w t i) hCont
    · simpa only [ite_eq_right hi] using rayleigh_continuous_positive_cosine_reconstruction (fun t => w t i) hCont
  choose p hP hPCoeff using hPositive
  have hZero (i : Fin 5) : ∃ v : ℝ≥0 → Layer, Continuous v ∧ ∀ t : ℝ≥0, ∀ᵐ η ∂μ,
      let c := basis.repr (LayerFourier (v t) η)
      (c 0 = if h : i.val < 2 then
        rayleighContinuousTransverseZero (Pr * (2 * Real.pi) ^ 2) (t : ℝ) η
          (c₀ ⟨i.val, h.trans (by decide)⟩ η 0) else 0) ∧ ∀ j : ℤ, j ≠ 0 → c j = 0 := by
    by_cases hi : i.val < 2
    · let i' : Fin 4 := ⟨i.val, hi.trans (by decide)⟩
      obtain ⟨s, hs, _, hsHeat⟩ := rayleigh_continuous_transverse_zero_physical Pr hPr (z₀ i')
      obtain ⟨v, hv, hV⟩ := rayleigh_continuous_constant_vertical_reconstruction s hs
      refine ⟨v, hv, fun t => ?_⟩
      filter_upwards [hV t, hsHeat t, hData i'] with η hvη hsη hDη
      dsimp only at hvη hsη hDη ⊢
      rw [dite_eq_left hi]
      exact ⟨hvη.1.trans (hsη.trans (congrArg _ hDη.1.symm)), hvη.2⟩
    · refine ⟨fun _ => 0, continuous_const, fun t => ?_⟩
      rw [map_zero]
      filter_upwards [Lp.coeFn_zero Vertical 2 μ] with η hη
      change (0 : Layer) η = 0 at hη
      have hNo : ¬ i.val ≤ 1 := by omega
      simp [hNo]
  choose z hZ hZCoeff using hZero
  let v (t : ℝ≥0) (i : Fin 5) := p i t + z i t
  have hv : Continuous v := continuous_pi (fun i => (hP i).add (hZ i))
  have hZP (t : ℝ≥0) (i : Fin 5) : ∀ᵐ η ∂μ,
      basis.repr (LayerFourier (v t i) η) =
        basis.repr (LayerFourier (p i t) η) + basis.repr (LayerFourier (z i t) η) := by
    have hAdd : LayerFourier (v t i) = LayerFourier (p i t) + LayerFourier (z i t) := map_add _ _ _
    filter_upwards [Lp.coeFn_add (LayerFourier (p i t)) (LayerFourier (z i t))] with η hη
    rw [hAdd, hη]
    exact map_add _ _ _
  have hSpec (t : ℝ≥0) : ∀ᵐ η ∂μ, ∀ i : Fin 5,
      let c := basis.repr (LayerFourier (v t i) η)
      (c 0 = if h : i.val < 2 then
        rayleighContinuousTransverseZero (Pr * (2 * Real.pi) ^ 2) (t : ℝ) η
          (c₀ ⟨i.val, h.trans (by decide)⟩ η 0) else 0) ∧ ∀ n : ℕ,
        c ((n : ℤ) + 1) = (if i = 2 ∨ i = 3 then -Complex.I * ρ else ρ) * Fourier (w t i) η n ∧
        c (-((n : ℤ) + 1)) = (if i = 2 ∨ i = 3 then Complex.I * ρ else ρ) * Fourier (w t i) η n := by
    have hMode (i : Fin 5) := (hPCoeff i t).and ((hZCoeff i t).and (hZP t i))
    refine ae_all_iff.2 (fun i => ?_)
    filter_upwards [hMode i] with η hη
    obtain ⟨hp, hz, hAdd⟩ := hη
    dsimp only at hp hz ⊢
    rw [hAdd]
    refine ⟨by simpa only [lp.coeFn_add, Pi.add_apply, hp.1, zero_add] using hz.1, fun n => ?_⟩
    have hp' := hp.2 n
    have hn : ((n : ℤ) + 1) ≠ 0 := by omega
    simpa only [lp.coeFn_add, Pi.add_apply, hz.2 _ hn, hz.2 _ (neg_ne_zero.mpr hn), add_zero] using hp'
  refine ⟨u₀, v, hv, ?_, ?_⟩
  · intro i
    apply LayerFourier.injective
    apply Lp.ext
    filter_upwards [hSpec 0, hDataAll, hComp] with η hS hD hC
    apply basis.repr.injective
    apply Subtype.ext
    funext j
    change basis.repr (LayerFourier (v 0 i.castSucc) η) j = c₀ i η j
    have hwEq := hw₀ i
    have hip : i.castSucc = 2 ∨ i.castSucc = 3 ↔ i = 2 ∨ i = 3 := by fin_cases i <;> decide
    obtain ⟨hZero, hNz⟩ := hS i.castSucc
    obtain ⟨_, hDataNz⟩ := hD i
    cases j with
    | ofNat n =>
      cases n with
      | zero =>
        change basis.repr (LayerFourier (v 0 i.castSucc) η) 0 = c₀ i η 0
        rw [hZero]
        fin_cases i
        · simp [c₀, rayleighContinuousTransverseZero]
        · simp [c₀, rayleighContinuousTransverseZero]
        · have hParity := (hC 0).1 (2 : Fin 4)
          simp [c₀] at hParity ⊢
          linear_combination -(1/2 : ℂ) * hParity
        · have hParity := (hC 0).1 (3 : Fin 4)
          simp [c₀] at hParity ⊢
          linear_combination -(1/2 : ℂ) * hParity
      | succ n =>
        have hEq : (Int.ofNat (n + 1)) = (n : ℤ) + 1 := by norm_cast
        rw [hEq, (hNz n).1, (hDataNz n).1, hwEq]
        by_cases hi : i = 2 ∨ i = 3
        · simp only [ite_eq_left hi, ite_eq_left (hip.2 hi)]
        · simp only [ite_eq_right hi, ite_eq_right (mt hip.1 hi)]
    | negSucc n =>
      have hEq : Int.negSucc n = -((n : ℤ) + 1) := by omega
      rw [hEq, (hNz n).2, (hDataNz n).2, hwEq]
      by_cases hi : i = 2 ∨ i = 3
      · simp only [ite_eq_left hi, ite_eq_left (hip.2 hi)]
      · simp only [ite_eq_right hi, ite_eq_right (mt hip.1 hi)]
  · intro t
    filter_upwards [hSpec t, hEvolution t] with η hS hE
    intro i
    obtain ⟨h₀, hPos⟩ := hS i
    refine ⟨h₀, fun n => ?_⟩
    have hEval : Fourier (w t i) η n = _ := hE n i
    have hComps := hPos n
    rw [hEval] at hComps
    exact hComps

end Coelestis.ContinuumMechanics
