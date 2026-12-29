import Physlib.Electromagnetism.Vacuum.IsPlaneWave
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Tactic

/-!
# Longitudinal component of a vacuum plane wave (EL-48)

For a smooth electric profile E(phase), each spatial derivative contributes
its corresponding wave-covector coefficient. Gauss's vacuum equation then
makes the longitudinal profile constant. One zero longitudinal datum
eliminates this constant and yields transversality at every phase.
-/

set_option autoImplicit false

namespace Coelestis.Electromagnetism

open Finset

/-- Vacuum divergence fixes the longitudinal component of a plane wave across phases. -/
theorem plane_wave_longitudinal_constant {n : ℕ} (k : Fin n → ℝ)
    (E : Fin n → ℝ → ℝ) (hE : ∀ i, Differentiable ℝ (E i))
    (hGauss : ∀ z : ℝ, (∑ i, deriv (fun t : ℝ => E i (z + k i * t)) 0) = 0) :
    ∀ z z' : ℝ, (∑ i, k i * E i z) = ∑ i, k i * E i z'  := by
  have hComp (i : Fin n) (z : ℝ) :
      deriv (fun t : ℝ => E i (z + k i * t)) 0 = k i * deriv (E i) z := by
    have hLine : HasDerivAt (fun t : ℝ => z + k i * t) (k i) 0 := by
      simpa using (((hasDerivAt_id' (0 : ℝ)).const_mul (k i)).const_add z)
    have h := ((hE i z).hasDerivAt).comp_of_eq 0 hLine (by simp)
    simpa [Function.comp_def, mul_comm] using h.deriv
  have hLong (z : ℝ) : HasDerivAt (fun s => ∑ i, k i * E i s) 0 z := by
    have h := HasDerivAt.fun_sum (u := univ) fun i _ => ((hE i z).hasDerivAt).const_mul (k i)
    exact h.congr_deriv (by simpa only [hComp] using hGauss z)
  exact is_const_of_deriv_eq_zero (fun z => (hLong z).differentiableAt) (fun z => (hLong z).deriv)

end Coelestis.Electromagnetism

/-! ## Appended section: plane-wave speed and transversality from vacuum Maxwell (EL-06 restore)

Marker: EL-06 restore, propositions EL-48.2 to EL-48.7 (draft numbering), written by
Claude Opus 5.5 medium.

Physlib's `IsPlaneWave` fixes the phase velocity to `c`. Here the speed `v` of the plane wave
`E(t, x) = E₀(x·s − v t)`, `B(t, x) = B₀(x·s − v t)` is a free real parameter. In any spatial
dimension, Gauss's law in vacuum makes `E·s` constant (EL-48.3). Faraday's law
(`time_deriv_magneticFieldMatrix`) and Ampère's law in vacuum
(`time_deriv_electricField_of_isExtrema`) give `(v² − c²) E₀' = 0`, so a nonconstant electric
field forces `v² = c²` (EL-48.4) and `v = c` for a positive speed (EL-48.5). In three dimensions
the divergence-free magnetic vector field makes `B·s` constant (EL-48.6). At speed `c` the notion
coincides with Physlib's `IsPlaneWave` (EL-48.2), so a nonconstant vacuum plane wave of positive
speed satisfies Physlib's `IsPlaneWave` and its transverse field relations (EL-48.7).
-/

section PlaneWaveSpeed

open Electromagnetism ElectromagneticPotential Space Time InnerProductSpace
open scoped ContDiff

namespace Coelestis.Electromagnetism

/-- An electromagnetic plane wave along the direction `s` whose phase `x·s − v t` travels with
an arbitrary real speed `v`. Unlike Physlib's `IsPlaneWave`, the speed is not assumed to be `c`. -/
def IsPlaneWaveAtSpeed {d : ℕ} (𝓕 : FreeSpace) (A : ElectromagneticPotential d)
    (s : Direction d) (v : ℝ) : Prop :=
  (∃ E₀ : ℝ → EuclideanSpace ℝ (Fin d), ∀ (t : Time) (x : Space d),
    A.electricField 𝓕.c t x = E₀ (⟪x, s.unit⟫_ℝ - v * t.val)) ∧
  (∃ B₀ : ℝ → Fin d × Fin d → ℝ, ∀ (t : Time) (x : Space d),
    A.magneticFieldMatrix 𝓕.c t x = B₀ (⟪x, s.unit⟫_ℝ - v * t.val))

private lemma time_deriv_profile (g : ℝ → ℝ) (hg : Differentiable ℝ g) (a v : ℝ) (t : Time) :
    ∂ₜ (fun t : Time => g (a - v * t.val)) t = -v * _root_.deriv g (a - v * t.val) := by
  apply Time.deriv_eq_of_hasDerivAt
  have hLine : HasDerivAt (fun τ : ℝ => a - v * τ) (-v) t.val := by
    simpa using ((hasDerivAt_id t.val).const_mul v).const_sub a
  have h := (hg (a - v * t.val)).hasDerivAt.comp t.val hLine
  simpa [Function.comp_def, mul_comm] using h

private lemma space_deriv_profile {d : ℕ} (g : ℝ → ℝ) (hg : Differentiable ℝ g)
    (s : Space d) (b : ℝ) (x : Space d) (k : Fin d) :
    ∂[k] (fun y : Space d => g (⟪y, s⟫_ℝ - b)) x = s k * _root_.deriv g (⟪x, s⟫_ℝ - b) := by
  have hφ : DifferentiableAt ℝ (fun y : Space d => ⟪y, s⟫_ℝ - b) x := by fun_prop
  have hInner : fderiv ℝ (fun y : Space d => ⟪y, s⟫_ℝ - b) x (Space.basis k) = s k := by
    rw [fderiv_sub_const]
    exact Space.deriv_inner_left x s k
  rw [Space.deriv_eq, show (fun y : Space d => g (⟪y, s⟫_ℝ - b)) =
      g ∘ (fun y : Space d => ⟪y, s⟫_ℝ - b) from rfl, fderiv_comp x (hg _) hφ]
  simp only [ContinuousLinearMap.coe_comp, Function.comp_apply, hInner,
    fderiv_eq_smul_deriv, smul_eq_mul]

private lemma inner_smul_unit {d : ℕ} (s : Direction d) (u : ℝ) :
    ⟪u • s.unit, s.unit⟫_ℝ = u := by
  rw [real_inner_smul_left, real_inner_self_eq_norm_sq, s.norm]
  ring

/-- The phase profile of a magnetic plane wave is differentiable in each matrix entry. -/
private lemma magneticProfile_differentiable {d : ℕ} {𝓕 : FreeSpace}
    {A : ElectromagneticPotential d} (hA : ContDiff ℝ ∞ A) {s : Direction d} {v : ℝ}
    (B₀ : ℝ → Fin d × Fin d → ℝ)
    (hB : ∀ (t : Time) (x : Space d),
      A.magneticFieldMatrix 𝓕.c t x = B₀ (⟪x, s.unit⟫_ℝ - v * t.val))
    (ij : Fin d × Fin d) : Differentiable ℝ (fun u => B₀ u ij) := by
  have hA2 : ContDiff ℝ 2 A := hA.of_le ENat.LEInfty.out
  have hB₀ : ∀ u, B₀ u = A.magneticFieldMatrix 𝓕.c 0 (u • s.unit) := by
    intro u
    rw [hB, inner_smul_unit, Time.zero_val, mul_zero, sub_zero]
  simp_rw [hB₀]
  have h1 := magneticFieldMatrix_differentiable (c := 𝓕.c) A hA2 ij
  change Differentiable ℝ ((↿(fun t x => A.magneticFieldMatrix 𝓕.c t x ij)) ∘
    fun u : ℝ => ((0 : Time), u • s.unit))
  exact h1.comp (by fun_prop)

/-- A plane wave at speed `c` is exactly a plane wave in Physlib's sense (`IsPlaneWave`). -/
theorem isPlaneWaveAtSpeed_c_iff {d : ℕ} {𝓕 : FreeSpace}
    {A : ElectromagneticPotential d} {s : Direction d} :
    IsPlaneWaveAtSpeed 𝓕 A s 𝓕.c ↔ IsPlaneWave 𝓕 A s := by
  constructor
  · rintro ⟨⟨E₀, hE⟩, ⟨B₀, hB⟩⟩
    refine ⟨⟨E₀, ?_⟩, ⟨B₀, fun t x => by rw [hB]⟩⟩
    funext t x
    rw [hE]
    rfl
  · rintro ⟨⟨E₀, hE⟩, ⟨B₀, hB⟩⟩
    exact ⟨⟨E₀, fun t x => by rw [hE]; rfl⟩, ⟨B₀, fun t x => by rw [hB]⟩⟩

/-- Scalar identities satisfied by the derivatives of the profiles of a vacuum plane wave. -/
private lemma planeWave_profile_identities {d : ℕ} {𝓕 : FreeSpace}
    {A : ElectromagneticPotential d} (hA : ContDiff ℝ ∞ A) (hVac : IsExtrema 𝓕 A 0)
    {s : Direction d} {v : ℝ} (E₀ : ℝ → EuclideanSpace ℝ (Fin d))
    (hE : ∀ (t : Time) (x : Space d), A.electricField 𝓕.c t x = E₀ (⟪x, s.unit⟫_ℝ - v * t.val))
    (B₀ : ℝ → Fin d × Fin d → ℝ)
    (hB : ∀ (t : Time) (x : Space d),
      A.magneticFieldMatrix 𝓕.c t x = B₀ (⟪x, s.unit⟫_ℝ - v * t.val)) :
    (∀ i, Differentiable ℝ (fun u => E₀ u i)) ∧
    (∀ u, ∑ i, s.unit i * _root_.deriv (fun u => E₀ u i) u = 0) ∧
    (∀ u i, -v * _root_.deriv (fun u => E₀ u i) u =
      (𝓕.c : ℝ) ^ 2 * ∑ j, s.unit j * _root_.deriv (fun u => B₀ u (j, i)) u) ∧
    (∀ u i j, -v * _root_.deriv (fun u => B₀ u (i, j)) u =
      s.unit i * _root_.deriv (fun u => E₀ u j) u -
        s.unit j * _root_.deriv (fun u => E₀ u i) u) := by
  have hA2 : ContDiff ℝ 2 A := hA.of_le ENat.LEInfty.out
  have hJ : ContDiff ℝ ∞ (0 : LorentzCurrentDensity d) := by
    change ContDiff ℝ ∞ (fun _ => 0)
    fun_prop
  -- the profiles are restrictions of the fields to the line `t = 0`, `x = u s`
  have hE₀ : ∀ u, E₀ u = A.electricField 𝓕.c 0 (u • s.unit) := by
    intro u
    rw [hE, inner_smul_unit, Time.zero_val, mul_zero, sub_zero]
  have hEd : ∀ i, Differentiable ℝ (fun u => E₀ u i) := by
    intro i
    simp_rw [hE₀]
    have h1 : ContDiff ℝ 1 (fun x => A.electricField 𝓕.c 0 x i) :=
      electricField_apply_contDiff_space (n := 1) (hA.of_le (WithTop.coe_le_coe.mpr le_top)) 0
    exact (h1.differentiable one_ne_zero).comp (by fun_prop)
  have hBd : ∀ ij, Differentiable ℝ (fun u => B₀ u ij) :=
    magneticProfile_differentiable hA B₀ hB
  -- pointwise expressions of all needed derivatives
  have hEcomp : ∀ (t : Time) (i : Fin d), (fun y => A.electricField 𝓕.c t y i) =
      fun y => E₀ (⟪y, s.unit⟫_ℝ - v * t.val) i := by
    intro t i; funext y; rw [hE]
  have hSpaceE : ∀ (t : Time) (x : Space d) (k i : Fin d),
      ∂[k] (fun y => A.electricField 𝓕.c t y i) x =
        s.unit k * _root_.deriv (fun u => E₀ u i) (⟪x, s.unit⟫_ℝ - v * t.val) := by
    intro t x k i
    rw [hEcomp t i]
    exact space_deriv_profile (fun u => E₀ u i) (hEd i) s.unit (v * t.val) x k
  have hSpaceB : ∀ (t : Time) (x : Space d) (k : Fin d) (ij : Fin d × Fin d),
      ∂[k] (fun y => A.magneticFieldMatrix 𝓕.c t y ij) x =
        s.unit k * _root_.deriv (fun u => B₀ u ij) (⟪x, s.unit⟫_ℝ - v * t.val) := by
    intro t x k ij
    have : (fun y => A.magneticFieldMatrix 𝓕.c t y ij) =
        fun y => B₀ (⟪y, s.unit⟫_ℝ - v * t.val) ij := by
      funext y; rw [hB]
    rw [this]
    exact space_deriv_profile (fun u => B₀ u ij) (hBd ij) s.unit (v * t.val) x k
  have hTimeE : ∀ (t : Time) (x : Space d) (i : Fin d),
      ∂ₜ (fun t => A.electricField 𝓕.c t x i) t =
        -v * _root_.deriv (fun u => E₀ u i) (⟪x, s.unit⟫_ℝ - v * t.val) := by
    intro t x i
    have : (fun t : Time => A.electricField 𝓕.c t x i) =
        fun t : Time => E₀ (⟪x, s.unit⟫_ℝ - v * t.val) i := by
      funext t; rw [hE]
    rw [this]
    exact time_deriv_profile (fun u => E₀ u i) (hEd i) _ v t
  have hTimeB : ∀ (t : Time) (x : Space d) (ij : Fin d × Fin d),
      ∂ₜ (fun t => A.magneticFieldMatrix 𝓕.c t x ij) t =
        -v * _root_.deriv (fun u => B₀ u ij) (⟪x, s.unit⟫_ℝ - v * t.val) := by
    intro t x ij
    have : (fun t : Time => A.magneticFieldMatrix 𝓕.c t x ij) =
        fun t : Time => B₀ (⟪x, s.unit⟫_ℝ - v * t.val) ij := by
      funext t; rw [hB]
    rw [this]
    exact time_deriv_profile (fun u => B₀ u ij) (hBd ij) _ v t
  have hPhase : ∀ u : ℝ, ⟪u • s.unit, s.unit⟫_ℝ - v * (0 : Time).val = u := by
    intro u; rw [inner_smul_unit, Time.zero_val, mul_zero, sub_zero]
  have hMax := (isExtrema_iff_gauss_ampere_magneticFieldMatrix hA 0 hJ).mp hVac
  refine ⟨hEd, ?_, ?_, ?_⟩
  · -- Gauss's law in vacuum
    intro u
    have hG := (hMax 0 (u • s.unit)).1
    simp only [LorentzCurrentDensity.chargeDensity_zero, Pi.zero_apply, zero_div] at hG
    rw [Space.div] at hG
    simp only [hSpaceE, hPhase] at hG
    exact hG
  · -- Ampère's law in vacuum
    intro u i
    have hAmp := time_deriv_electricField_of_isExtrema hA 0 hJ hVac 0 (u • s.unit) i
    rw [← Time.deriv_euclid (electricField_differentiable_time hA2 _)] at hAmp
    simp only [LorentzCurrentDensity.currentDensity_zero, Pi.zero_apply, PiLp.zero_apply,
      mul_zero, sub_zero] at hAmp
    rw [hTimeE, hPhase] at hAmp
    simp only [hSpaceB, hPhase] at hAmp
    rw [hAmp, FreeSpace.c_sq]
    ring
  · -- Faraday's law
    intro u i j
    have hFar := time_deriv_magneticFieldMatrix (c := 𝓕.c) A hA2 0 (u • s.unit) i j
    rw [hTimeB, hSpaceE, hSpaceE, hPhase] at hFar
    exact hFar

/-- Gauss's law in vacuum makes the longitudinal electric component `E·s` of a plane wave of
any speed constant over all of space-time, in every spatial dimension. -/
theorem planeWaveAtSpeed_longitudinal_electric_const {d : ℕ} {𝓕 : FreeSpace}
    {A : ElectromagneticPotential d} (hA : ContDiff ℝ ∞ A) (hVac : IsExtrema 𝓕 A 0)
    {s : Direction d} {v : ℝ} (hWave : IsPlaneWaveAtSpeed 𝓕 A s v) :
    ∃ C : ℝ, ∀ (t : Time) (x : Space d), ∑ i, A.electricField 𝓕.c t x i * s.unit i = C := by
  obtain ⟨⟨E₀, hE⟩, ⟨B₀, hB⟩⟩ := hWave
  obtain ⟨hEd, hGauss, -, -⟩ := planeWave_profile_identities hA hVac E₀ hE B₀ hB
  have hDer : ∀ u, HasDerivAt (fun u => ∑ i, E₀ u i * s.unit i) 0 u := by
    intro u
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      ((hEd i u).hasDerivAt).mul_const (s.unit i)
    refine h.congr_deriv ?_
    rw [← hGauss u]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨∑ i, E₀ 0 i * s.unit i, fun t x => ?_⟩
  simp_rw [hE t x]
  exact is_const_of_deriv_eq_zero (fun u => (hDer u).differentiableAt)
    (fun u => (hDer u).deriv) _ _

/-- A vacuum plane wave with a nonconstant electric field travels at the speed of light:
its speed satisfies `v² = c²` with `c² = 1/(ε₀ μ₀)`, in every spatial dimension. -/
theorem planeWaveAtSpeed_speed_sq {d : ℕ} {𝓕 : FreeSpace}
    {A : ElectromagneticPotential d} (hA : ContDiff ℝ ∞ A) (hVac : IsExtrema 𝓕 A 0)
    {s : Direction d} {v : ℝ} (hWave : IsPlaneWaveAtSpeed 𝓕 A s v)
    (hNonconst : ∃ (t₁ t₂ : Time) (x₁ x₂ : Space d),
      A.electricField 𝓕.c t₁ x₁ ≠ A.electricField 𝓕.c t₂ x₂) :
    v ^ 2 = (𝓕.c : ℝ) ^ 2 := by
  obtain ⟨⟨E₀, hE⟩, ⟨B₀, hB⟩⟩ := hWave
  obtain ⟨hEd, hGauss, hAmp, hFar⟩ := planeWave_profile_identities hA hVac E₀ hE B₀ hB
  have hsq : ∑ j, s.unit j ^ 2 = 1 := direction_unit_sq_sum s
  -- `(v² − c²) E₀' = 0` componentwise
  have hKey : ∀ u i, (v ^ 2 - (𝓕.c : ℝ) ^ 2) * _root_.deriv (fun u => E₀ u i) u = 0 := by
    intro u i
    set e : Fin d → ℝ := fun j => _root_.deriv (fun u => E₀ u j) u with he
    have h1 : v ^ 2 * e i = (𝓕.c : ℝ) ^ 2 * ∑ j, s.unit j * (-v *
        _root_.deriv (fun u => B₀ u (j, i)) u) := by
      calc v ^ 2 * e i = -v * (-v * e i) := by ring
        _ = -v * ((𝓕.c : ℝ) ^ 2 * ∑ j, s.unit j * _root_.deriv (fun u => B₀ u (j, i)) u) := by
          rw [he, hAmp u i]
        _ = _ := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
    have h2 : ∑ j, s.unit j * (-v * _root_.deriv (fun u => B₀ u (j, i)) u) =
        (∑ j, s.unit j ^ 2) * e i - s.unit i * ∑ j, s.unit j * e j := by
      simp_rw [hFar u]
      rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by simp only [he]; ring
    have h3 : ∑ j, s.unit j * e j = 0 := hGauss u
    rw [h2, hsq, h3] at h1
    change (v ^ 2 - (𝓕.c : ℝ) ^ 2) * e i = 0
    linear_combination h1
  by_contra hNe
  have hNe' : v ^ 2 - (𝓕.c : ℝ) ^ 2 ≠ 0 := sub_ne_zero.mpr hNe
  have hConst : ∀ i (a b : ℝ), E₀ a i = E₀ b i := by
    intro i a b
    have hDer : ∀ u, _root_.deriv (fun u => E₀ u i) u = 0 := fun u =>
      (mul_eq_zero.mp (hKey u i)).resolve_left hNe'
    exact is_const_of_deriv_eq_zero (hEd i) hDer a b
  obtain ⟨t₁, t₂, x₁, x₂, hne⟩ := hNonconst
  apply hne
  rw [hE, hE]
  ext i
  exact hConst i _ _

/-- A vacuum plane wave with a nonconstant electric field and positive speed `v` travels at
exactly `v = c = 1/√(ε₀ μ₀)`. -/
theorem planeWaveAtSpeed_speed_eq_c {d : ℕ} {𝓕 : FreeSpace}
    {A : ElectromagneticPotential d} (hA : ContDiff ℝ ∞ A) (hVac : IsExtrema 𝓕 A 0)
    {s : Direction d} {v : ℝ} (hWave : IsPlaneWaveAtSpeed 𝓕 A s v) (hv : 0 < v)
    (hNonconst : ∃ (t₁ t₂ : Time) (x₁ x₂ : Space d),
      A.electricField 𝓕.c t₁ x₁ ≠ A.electricField 𝓕.c t₂ x₂) :
    v = (𝓕.c : ℝ) := by
  have h := planeWaveAtSpeed_speed_sq hA hVac hWave hNonconst
  have hc : 0 < (𝓕.c : ℝ) := 𝓕.c.pos
  nlinarith [h]

/-- In three dimensions the magnetic vector field of a plane wave of any speed has constant
longitudinal component `B·s` (from `∇·B = 0`, which holds for every smooth potential). -/
theorem planeWaveAtSpeed_longitudinal_magnetic_const {𝓕 : FreeSpace}
    {A : ElectromagneticPotential 3} (hA : ContDiff ℝ ∞ A)
    {s : Direction 3} {v : ℝ} (hWave : IsPlaneWaveAtSpeed 𝓕 A s v) :
    ∃ C : ℝ, ∀ (t : Time) (x : Space 3), ∑ i, A.magneticField 𝓕.c t x i * s.unit i = C := by
  obtain ⟨-, ⟨B₀, hB⟩⟩ := hWave
  have hA2 : ContDiff ℝ 2 A := hA.of_le ENat.LEInfty.out
  have hBd := magneticProfile_differentiable hA B₀ hB
  let b : Fin 3 → ℝ → ℝ := fun i u => -B₀ u (i + 1, i + 2)
  have hbd : ∀ i, Differentiable ℝ (b i) := fun i => (hBd _).neg
  have hBvec : ∀ (t : Time) (x : Space 3) (i : Fin 3),
      A.magneticField 𝓕.c t x i = b i (⟪x, s.unit⟫_ℝ - v * t.val) := by
    intro t x i
    rw [magneticField_eq_magneticFieldMatrix A (hA2.differentiable (by simp))]
    simp only [b, hB]
  -- `∇·B = 0` along the line `t = 0`, `x = u s`
  have hDiv : ∀ u, ∑ i, s.unit i * _root_.deriv (b i) u = 0 := by
    intro u
    have h := congrFun (magneticField_div_eq_zero (c := 𝓕.c) A hA2 0) (u • s.unit)
    rw [Pi.zero_apply, Space.div] at h
    have hComp : ∀ i, (fun y => A.magneticField 𝓕.c 0 y i) =
        fun y => b i (⟪y, s.unit⟫_ℝ - v * (0 : Time).val) := by
      intro i; funext y; rw [hBvec]
    rw [← h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hComp i, space_deriv_profile _ (hbd i), inner_smul_unit, Time.zero_val, mul_zero,
      sub_zero]
  have hDer : ∀ u, HasDerivAt (fun u => ∑ i, b i u * s.unit i) 0 u := by
    intro u
    have h := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      ((hbd i u).hasDerivAt).mul_const (s.unit i)
    refine h.congr_deriv ?_
    rw [← hDiv u]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨∑ i, b i 0 * s.unit i, fun t x => ?_⟩
  simp_rw [hBvec t x]
  exact is_const_of_deriv_eq_zero (fun u => (hDer u).differentiableAt)
    (fun u => (hDer u).deriv) _ _

/-- A vacuum plane wave with a nonconstant electric field and positive speed is a plane wave in
Physlib's sense, so Physlib's relations `B = s × E / c` and `E = c B·s` (up to constants, EL-06.3)
apply to it with the speed derived rather than assumed. -/
theorem planeWaveAtSpeed_isPlaneWave {d : ℕ} {𝓕 : FreeSpace}
    {A : ElectromagneticPotential d} (hA : ContDiff ℝ ∞ A) (hVac : IsExtrema 𝓕 A 0)
    {s : Direction d} {v : ℝ} (hWave : IsPlaneWaveAtSpeed 𝓕 A s v) (hv : 0 < v)
    (hNonconst : ∃ (t₁ t₂ : Time) (x₁ x₂ : Space d),
      A.electricField 𝓕.c t₁ x₁ ≠ A.electricField 𝓕.c t₂ x₂) :
    IsPlaneWave 𝓕 A s := by
  have hvc := planeWaveAtSpeed_speed_eq_c hA hVac hWave hv hNonconst
  rw [hvc] at hWave
  exact isPlaneWaveAtSpeed_c_iff.mp hWave

end Coelestis.Electromagnetism

end PlaneWaveSpeed
