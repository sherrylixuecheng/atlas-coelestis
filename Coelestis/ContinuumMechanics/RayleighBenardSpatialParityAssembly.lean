import Coelestis.ContinuumMechanics.RayleighBenardThreeDimensionalTorus
import Coelestis.ContinuumMechanics.RayleighBenardTorusParity

/-!
# FL-20 · Real spatial fields and free-slip parity

For the three-dimensional horizontally periodic layer, vertical reflection
makes the longitudinal and temperature amplitudes odd and the transverse
amplitude even. Under full wavevector reversal the transverse polarization
changes sign. Its scalar amplitude therefore has the negative conjugation
symmetry that produces real Cartesian velocity.

The signed polarizations and pressure multiplier convert these modal symmetries
into the even horizontal velocities and pressure, odd vertical velocity and
temperature, and real fields in the full nonzero-horizontal reconstruction.
Strong plate traces follow for continuous representatives with the required
vertical differentiability.
-/

set_option autoImplicit false
open MeasureTheory Set UnitAddTorus
open scoped ComplexConjugate NNReal ENNReal

namespace Coelestis.ContinuumMechanics

local notation "Spatialμ" => Measure.pi (fun _ : Fin 3 => AddCircle.haarAddCircle (T := (1 : ℝ)))
local notation "SpatialLayer" => Lp ℂ 2 Spatialμ
local notation "Zmask" => (fun i : Fin 3 => decide (i = 2))
local notation "Rz" => rayleighTorusReflect Zmask

private noncomputable def spatialMode (Pr Ra x y z : ℝ) (A B T : ℂ) : Fin 5 → ℂ :=
  let l := rayleighLongitudinalPolarization x y z
  let r := rayleighTransversePolarization x y
  let q := x ^ 2 + y ^ 2 + z ^ 2
  ![(l.1 : ℂ) * A + (r.1 : ℂ) * B, (l.2.1 : ℂ) * A + (r.2.1 : ℂ) * B,
    (l.2.2 : ℂ) * A, T, (((-(Pr * Ra * z / q) : ℝ) : ℂ) * Complex.I) * T]

private def spatialParity (i : Fin 5) : ℂ :=
  if i = 2 ∨ i = 3 then -1 else 1

private theorem spatialMode_reflect (Pr Ra x y z : ℝ) (A B T : ℂ) (i : Fin 5) :
    spatialMode Pr Ra x y (-z) (-A) B (-T) i =
      spatialParity i * spatialMode Pr Ra x y z A B T i := by
  fin_cases i <;>
    simp [spatialMode, spatialParity, rayleighLongitudinalPolarization,
      rayleighTransversePolarization, pow_two] <;> ring

private theorem spatialMode_conj (Pr Ra x y z : ℝ) (A B T : ℂ) (i : Fin 5) :
    spatialMode Pr Ra (-x) (-y) (-z) (conj A) (-conj B) (conj T) i =
      conj (spatialMode Pr Ra x y z A B T i) := by
  fin_cases i <;>
    simp [spatialMode, rayleighLongitudinalPolarization,
      rayleighTransversePolarization, pow_two] <;> ring

private theorem spatialWavenumbers_reflect (step₁ step₂ : ℝ) (j : Fin 3 → ℤ) :
    rayleighSpatialWavenumbers step₁ step₂ (Rz j) =
      ((rayleighSpatialWavenumbers step₁ step₂ j).1,
        (rayleighSpatialWavenumbers step₁ step₂ j).2.1,
        -(rayleighSpatialWavenumbers step₁ step₂ j).2.2) := by
  simp [rayleighSpatialWavenumbers, rayleighTorusReflect]

private theorem spatialWavenumbers_neg (step₁ step₂ : ℝ) (j : Fin 3 → ℤ) :
    rayleighSpatialWavenumbers step₁ step₂ (-j) =
      (-(rayleighSpatialWavenumbers step₁ step₂ j).1,
        -(rayleighSpatialWavenumbers step₁ step₂ j).2.1,
        -(rayleighSpatialWavenumbers step₁ step₂ j).2.2) := by
  simp [rayleighSpatialWavenumbers]

set_option maxHeartbeats 800000 in
/-- The synthesized nonzero-horizontal periodic solution inherits real-valuedness and
vertical parity from its initial Fourier data. The exact reconstruction includes pressure. -/
theorem rayleigh_benard_spatial_torus_physical_parity (step₁ step₂ Pr Ra : ℝ)
    (hs₁ : 0 < step₁) (hs₂ : 0 < step₂) (hPr : 0 < Pr)
    (a₀ b₀ θ₀ : SpatialLayer)
    (hActive : ∀ j : Fin 3 → ℤ, (j 0 = 0 ∧ j 1 = 0) ∨ j 2 = 0 →
      mFourierBasis.repr a₀ j = 0 ∧ mFourierBasis.repr θ₀ j = 0)
    (hTransverse : ∀ j : Fin 3 → ℤ, j 0 = 0 → j 1 = 0 → mFourierBasis.repr b₀ j = 0)
    (hReflect : ∀ j : Fin 3 → ℤ,
      mFourierBasis.repr a₀ (Rz j) = -mFourierBasis.repr a₀ j ∧
      mFourierBasis.repr b₀ (Rz j) = mFourierBasis.repr b₀ j ∧
      mFourierBasis.repr θ₀ (Rz j) = -mFourierBasis.repr θ₀ j)
    (hHermitian : ∀ j : Fin 3 → ℤ,
      mFourierBasis.repr a₀ (-j) = conj (mFourierBasis.repr a₀ j) ∧
      mFourierBasis.repr b₀ (-j) = -conj (mFourierBasis.repr b₀ j) ∧
      mFourierBasis.repr θ₀ (-j) = conj (mFourierBasis.repr θ₀ j)) :
    ∃ (A T : (Fin 3 → ℤ) → ℝ → ℂ) (u v w θ p : ℝ≥0 → SpatialLayer),
      (∀ j, A j 0 = mFourierBasis.repr a₀ j ∧ T j 0 = mFourierBasis.repr θ₀ j) ∧
      (∀ j, (j 0 = 0 ∧ j 1 = 0) ∨ j 2 = 0 → ∀ t, A j t = 0 ∧ T j t = 0) ∧
      (∀ j, (j 0 ≠ 0 ∨ j 1 ≠ 0) → j 2 ≠ 0 → ∀ t,
        let (x, y, z) := rayleighSpatialWavenumbers step₁ step₂ j
        let k := Real.sqrt (x ^ 2 + y ^ 2)
        let q := k ^ 2 + z ^ 2
        let s := k / Real.sqrt q
        HasDerivAt (A j) (((-(Pr * q) : ℝ) : ℂ) * A j t +
          ((Pr * Ra * s : ℝ) : ℂ) * T j t) t ∧
        HasDerivAt (T j) ((s : ℂ) * A j t - (q : ℂ) * T j t) t) ∧
      (∀ j t, 0 ≤ t →
        let (x, y, z) := rayleighSpatialWavenumbers step₁ step₂ j
        let q := x ^ 2 + y ^ 2 + z ^ 2
        ‖A j t‖ ^ 2 + ‖T j t‖ ^ 2 ≤
          (‖mFourierBasis.repr a₀ j‖ ^ 2 + ‖mFourierBasis.repr θ₀ j‖ ^ 2) *
            Real.exp ((|Pr * Ra + 1| - 2 * min Pr 1 * q) * t)) ∧
      Continuous u ∧ Continuous v ∧ Continuous w ∧ Continuous θ ∧ Continuous p ∧ θ 0 = θ₀ ∧
      (∀ (t : ℝ≥0) (j : Fin 3 → ℤ),
        let (x, y, z) := rayleighSpatialWavenumbers step₁ step₂ j
        let q := x ^ 2 + y ^ 2 + z ^ 2
        let l := rayleighLongitudinalPolarization x y z
        let r := rayleighTransversePolarization x y
        let B := (Real.exp (-(Pr * q) * t) : ℂ) * mFourierBasis.repr b₀ j
        mFourierBasis.repr (u t) j = (l.1 : ℂ) * A j t + (r.1 : ℂ) * B ∧
        mFourierBasis.repr (v t) j = (l.2.1 : ℂ) * A j t + (r.2.1 : ℂ) * B ∧
        mFourierBasis.repr (w t) j = (l.2.2 : ℂ) * A j t ∧
        mFourierBasis.repr (θ t) j = T j t ∧
        mFourierBasis.repr (p t) j = (((-(Pr * Ra * z / q) : ℝ) : ℂ) * Complex.I) * T j t ∧
        (j 0 = 0 → j 1 = 0 → B = 0) ∧
        (x : ℂ) * mFourierBasis.repr (u t) j + (y : ℂ) * mFourierBasis.repr (v t) j +
          (z : ℂ) * mFourierBasis.repr (w t) j = 0) ∧
      ∀ t : ℝ≥0,
        (∀ᵐ x ∂Spatialμ,
          u t (Rz x) = u t x ∧ v t (Rz x) = v t x ∧
          w t (Rz x) = -w t x ∧ θ t (Rz x) = -θ t x ∧ p t (Rz x) = p t x) ∧
        (∀ᵐ x ∂Spatialμ,
          (u t x).im = 0 ∧ (v t x).im = 0 ∧ (w t x).im = 0 ∧
            (θ t x).im = 0 ∧ (p t x).im = 0) := by
  obtain ⟨A, T, u, v, w, θ, p, hInit, hOutside, hODE, hBound,
    hu, hv, hw, hθ, hp, hθ0, hSynth⟩ :=
    rayleigh_benard_spatial_torus_ivp step₁ step₂ Pr Ra hs₁ hs₂ hPr a₀ b₀ θ₀ hActive hTransverse
  refine ⟨A, T, u, v, w, θ, p, hInit, hOutside, hODE, hBound,
    hu, hv, hw, hθ, hp, hθ0, hSynth, ?_⟩
  let σ := fun j => rayleighSpatialWavenumbers step₁ step₂ j
  let x := fun j => (σ j).1
  let y := fun j => (σ j).2.1
  let z := fun j => (σ j).2.2
  let k := fun j => Real.sqrt (x j ^ 2 + y j ^ 2)
  let q := fun j => k j ^ 2 + z j ^ 2
  let s := fun j => k j / Real.sqrt (q j)
  let Q := fun j => x j ^ 2 + y j ^ 2 + z j ^ 2
  have hRx (j : Fin 3 → ℤ) : x (Rz j) = x j := by
    have hx := congrArg Prod.fst (spatialWavenumbers_reflect step₁ step₂ j)
    exact hx
  have hRy (j : Fin 3 → ℤ) : y (Rz j) = y j :=
    congrArg (fun r => r.2.1) (spatialWavenumbers_reflect step₁ step₂ j)
  have hRz (j : Fin 3 → ℤ) : z (Rz j) = -z j :=
    congrArg (fun r => r.2.2) (spatialWavenumbers_reflect step₁ step₂ j)
  have hNx (j : Fin 3 → ℤ) : x (-j) = -x j :=
    congrArg Prod.fst (spatialWavenumbers_neg step₁ step₂ j)
  have hNy (j : Fin 3 → ℤ) : y (-j) = -y j :=
    congrArg (fun r => r.2.1) (spatialWavenumbers_neg step₁ step₂ j)
  have hNz (j : Fin 3 → ℤ) : z (-j) = -z j :=
    congrArg (fun r => r.2.2) (spatialWavenumbers_neg step₁ step₂ j)
  let active := fun (j : Fin 3 → ℤ) => (j 0 ≠ 0 ∨ j 1 ≠ 0) ∧ j 2 ≠ 0
  let a := fun j => -(Pr * q j)
  let b := fun j => Pr * Ra * s j
  let c := s
  let d := fun j => -q j
  have hODE' (j : Fin 3 → ℤ) (hj : active j) (t : ℝ) :
      HasDerivAt (A j) (a j • A j t + b j • T j t) t ∧
      HasDerivAt (T j) (c j • A j t + d j • T j t) t := by
    simpa only [a, b, c, d, x, y, z, σ, k, q, s, Complex.real_smul, sub_eq_add_neg,
      Complex.ofReal_neg, neg_mul] using hODE j hj.1 hj.2 t
  have hZero (j : Fin 3 → ℤ) (hj : ¬active j) (t : ℝ) (_ : 0 ≤ t) :
      A j t = 0 ∧ T j t = 0 := by
    apply hOutside
    simpa only [active, not_and_or, not_or, not_not] using hj
  let Sodd : ℂ →L[ℝ] ℂ := -(ContinuousLinearMap.id ℝ ℂ)
  let Sreal : ℂ →L[ℝ] ℂ := Complex.conjCLE
  have hATodd : ∀ j (t : ℝ), 0 ≤ t →
      A (Rz j) t = -A j t ∧ T (Rz j) t = -T j t := by
    apply rayleigh_benard_modal_symmetry_transport Rz Sodd active a b c d A T
    · intro j
      simp [active, rayleighTorusReflect]
    · intro j
      simp [a, b, c, d, k, q, s, hRx, hRy, hRz]
    · intro j
      rw [(hInit (Rz j)).1, (hInit j).1, (hInit (Rz j)).2, (hInit j).2]
      exact ⟨(hReflect j).1, (hReflect j).2.2⟩
    · exact hODE'
    · exact hZero
  have hATreal : ∀ j (t : ℝ), 0 ≤ t →
      A (-j) t = conj (A j t) ∧ T (-j) t = conj (T j t) := by
    apply rayleigh_benard_modal_symmetry_transport (fun j => -j) Sreal active a b c d A T
    · intro j
      simp [active]
    · intro j
      simp [a, b, c, d, k, q, s, hNx, hNy, hNz]
    · intro j
      rw [(hInit (-j)).1, (hInit j).1, (hInit (-j)).2, (hInit j).2]
      exact ⟨(hHermitian j).1, (hHermitian j).2.2⟩
    · exact hODE'
    · exact hZero
  let B := fun (t : ℝ≥0) (j : Fin 3 → ℤ) =>
    (Real.exp (-(Pr * Q j) * t) : ℂ) * mFourierBasis.repr b₀ j
  have hBreflect (t : ℝ≥0) (j : Fin 3 → ℤ) : B t (Rz j) = B t j := by
    simp [B, Q, hRx, hRy, hRz, (hReflect j).2.1]
  have hBneg (t : ℝ≥0) (j : Fin 3 → ℤ) : B t (-j) = -conj (B t j) := by
    have hQ : Q (-j) = Q j := by simp [Q, hNx, hNy, hNz]
    unfold B
    rw [hQ, (hHermitian j).2.1, map_mul, Complex.conj_ofReal, mul_neg]
  let F : Fin 5 → ℝ≥0 → SpatialLayer := ![u, v, w, θ, p]
  have hMode (t : ℝ≥0) (j : Fin 3 → ℤ) (i : Fin 5) :
      mFourierBasis.repr (F i t) j = spatialMode Pr Ra (x j) (y j) (z j) (A j t) (B t j) (T j t) i := by
    fin_cases i
    · exact (hSynth t j).1
    · exact (hSynth t j).2.1
    · exact (hSynth t j).2.2.1
    · exact (hSynth t j).2.2.2.1
    · exact (hSynth t j).2.2.2.2.1
  have hParity (t : ℝ≥0) (i : Fin 5) : ∀ᵐ x ∂Spatialμ, F i t (Rz x) = spatialParity i * F i t x := by
    apply (rayleigh_mFourierBasis_parity_iff Zmask (F i t) (spatialParity i)).mp
    intro j
    rw [hMode, hMode, hRx, hRy, hRz, (hATodd j t t.coe_nonneg).1,
      (hATodd j t t.coe_nonneg).2, hBreflect]
    exact spatialMode_reflect Pr Ra (x j) (y j) (z j) (A j t) (B t j) (T j t) i
  have hReality (t : ℝ≥0) (i : Fin 5) : ∀ᵐ x ∂Spatialμ, (F i t x).im = 0 := by
    apply (rayleigh_mFourierBasis_reality_iff (F i t)).mp
    intro j
    rw [hMode, hMode, hNx, hNy, hNz, (hATreal j t t.coe_nonneg).1,
      (hATreal j t t.coe_nonneg).2, hBneg]
    exact spatialMode_conj Pr Ra (x j) (y j) (z j) (A j t) (B t j) (T j t) i
  intro t
  constructor
  · filter_upwards [hParity t 0, hParity t 1, hParity t 2, hParity t 3, hParity t 4]
      with ξ h₀ h₁ h₂ h₃ h₄
    simpa [F, spatialParity] using And.intro h₀ (And.intro h₁ (And.intro h₂ (And.intro h₃ h₄)))
  · filter_upwards [hReality t 0, hReality t 1, hReality t 2, hReality t 3, hReality t 4]
      with ξ h₀ h₁ h₂ h₃ h₄
    exact ⟨h₀, h₁, h₂, h₃, h₄⟩

private theorem spatial_continuous_representative_symmetry (f : SpatialLayer)
    (g : C(UnitAddTorus (Fin 3), ℂ)) (ε : ℂ)
    (hRep : (g : UnitAddTorus (Fin 3) → ℂ) =ᵐ[Spatialμ] (f : UnitAddTorus (Fin 3) → ℂ))
    (hParity : ∀ᵐ x ∂Spatialμ, f (Rz x) = ε * f x)
    (hReal : ∀ᵐ x ∂Spatialμ, (f x).im = 0) :
    (∀ x, g (Rz x) = ε * g x) ∧ (∀ x, (g x).im = 0) := by
  have hLp : g.toLp 2 Spatialμ ℂ = f :=
    Lp.ext ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ) Spatialμ g).trans hRep)
  have hCoeff (j : Fin 3 → ℤ) : mFourierCoeff g j = mFourierBasis.repr f j := by
    rw [← hLp, mFourierBasis_repr]
    exact (mFourierCoeff_toLp g j).symm
  refine ⟨rayleigh_mFourier_continuous_parity Zmask g ε ?_, rayleigh_mFourier_continuous_reality g ?_⟩
  · simpa only [hCoeff] using (rayleigh_mFourierBasis_parity_iff Zmask f ε).mpr hParity
  · simpa only [hCoeff] using (rayleigh_mFourierBasis_reality_iff f).mpr hReal

/-- A continuous representative of an odd real L² field has zero physical
temperature or impermeable vertical velocity at both plates. -/
theorem rayleigh_spatial_odd_real_plate_trace (f : SpatialLayer)
    (g : C(UnitAddTorus (Fin 3), ℂ))
    (hRep : (g : UnitAddTorus (Fin 3) → ℂ) =ᵐ[Spatialμ] (f : UnitAddTorus (Fin 3) → ℂ))
    (hOdd : ∀ᵐ x ∂Spatialμ, f (Rz x) = -f x)
    (hReal : ∀ᵐ x ∂Spatialμ, (f x).im = 0) :
    (∀ x, (g x).im = 0) ∧
      ∀ x, (g (rayleighTorusVerticalLine x 0)).re = 0 ∧
        (g (rayleighTorusVerticalLine x 1)).re = 0 := by
  obtain ⟨h, hr⟩ := spatial_continuous_representative_symmetry f g (-1) hRep
    (by simpa only [neg_one_mul] using hOdd) hReal
  refine ⟨hr, fun x => ?_⟩
  obtain ⟨h0, h1⟩ := rayleigh_torus_odd_plate_trace g (fun y => by simpa using h y) x
  simp [h0, h1]

/-- An even real L² horizontal component has free-slip plate derivatives for
any continuous representative differentiable in the physical vertical direction there. -/
theorem rayleigh_spatial_even_real_plate_derivative (f : SpatialLayer)
    (g : C(UnitAddTorus (Fin 3), ℂ))
    (hRep : (g : UnitAddTorus (Fin 3) → ℂ) =ᵐ[Spatialμ] (f : UnitAddTorus (Fin 3) → ℂ))
    (hEven : ∀ᵐ x ∂Spatialμ, f (Rz x) = f x)
    (hReal : ∀ᵐ x ∂Spatialμ, (f x).im = 0) :
    (∀ x, (g x).im = 0) ∧
      ∀ x : UnitAddTorus (Fin 3),
        DifferentiableAt ℝ (fun z => g (rayleighTorusVerticalLine x z)) 0 →
        DifferentiableAt ℝ (fun z => g (rayleighTorusVerticalLine x z)) 1 →
        deriv (fun z => (g (rayleighTorusVerticalLine x z)).re) 0 = 0 ∧
          deriv (fun z => (g (rayleighTorusVerticalLine x z)).re) 1 = 0 := by
  obtain ⟨h, hr⟩ := spatial_continuous_representative_symmetry f g 1 hRep
    (by simpa only [one_mul] using hEven) hReal
  refine ⟨hr, fun x hd0 hd1 => ?_⟩
  obtain ⟨h0, h1⟩ := rayleigh_torus_even_plate_derivative g (fun y => by simpa using h y) x hd0 hd1
  have hd (a : ℝ) (hda : DifferentiableAt ℝ (fun z => g (rayleighTorusVerticalLine x z)) a)
      (ha : deriv (fun z => g (rayleighTorusVerticalLine x z)) a = 0) :
      deriv (fun z => (g (rayleighTorusVerticalLine x z)).re) a = 0 := by
    have hD := HasFDerivAt.comp_hasDerivAt a Complex.reCLM.hasFDerivAt hda.hasDerivAt
    change HasDerivAt (fun z => (g (rayleighTorusVerticalLine x z)).re)
      (Complex.reCLM (deriv (fun z => g (rayleighTorusVerticalLine x z)) a)) a at hD
    rw [ha, map_zero] at hD
    exact hD.deriv
  exact ⟨hd 0 hd0 h0, hd 1 hd1 h1⟩

end Coelestis.ContinuumMechanics
