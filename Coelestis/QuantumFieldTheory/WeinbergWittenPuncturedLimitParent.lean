import Coelestis.QuantumFieldTheory.WeinbergWittenSpectralGeneratorsParent

/-!
# QF-22 · Rank bound from the punctured spacelike forward limit

Only the regular kernel on the open spacelike-transfer region enters
the weak covariance and the forward limit. The argument extends one
component privately across the complement so the spectral selection
and boost theorem applies. This extension places no condition on the
physical kernel at zero transfer.

For a conserved vector current the nonzero limit is its particle
charge in the chosen normalization. For a stress tensor it is the
corresponding four-momentum component, for example the positive
energy. Those identifications are physical inputs to this route.
-/

set_option autoImplicit false

open Complex Matrix MeasureTheory Filter Set
open scoped Topology BigOperators ENNReal

namespace Coelestis.QuantumFieldTheory

local notation "P" => (Fin 4 → ℂ)

set_option maxHeartbeats 600000 in
/-- Weak Lorentz covariance of a regular spectral kernel on spacelike
transfers and a nonzero forward limit taken within that region suffice
for the rank bound. The original kernel has no required diagonal value. -/
theorem weinberg_witten_rank_bound_of_punctured_spectral_limit
    {V G : Type*} [Group G] [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] {r : ℕ}
    (μ : Measure V) [SFinite μ] [IsLocallyFiniteMeasure μ] [μ.IsOpenPosMeasure]
    (m : ℤ) (Λ : G →* Matrix (Fin 4) (Fin 4) ℂ) (R : ℝ → G) (F : G)
    (hR : ∀ θ, Λ (R θ) = axialPhysicalRotation θ)
    (hRInv : ∀ θ, (R θ)⁻¹ = R (-θ)) (hFlip : Λ F = axialFlip)
    (hBoost : ∀ E v : ℝ, 0 < E → 0 < v → E ^ 2 + v ^ 2 = 1 →
      ∃ g, Λ g = weinbergWittenTransverseBoost E v)
    (mom : V → P) (coord : P → V)
    (hMom : Continuous mom) (hCoord : Function.LeftInverse coord mom)
    (hCoordCont : ContinuousAt coord (weinbergWittenTransverseMomentum 0 1))
    (hRest : ∀ E : ℝ, 0 < E → mom (coord (weinbergWittenAxialMomentum E)) =
      weinbergWittenAxialMomentum E)
    (act : G → V → V) (hAct : ∀ g x, mom (act g x) = Λ g *ᵥ mom x)
    (hSpacelike : ∀ g (z : V × V),
      weinbergWittenMinkowskiSquare (mom z.2 - mom z.1) < 0 →
      weinbergWittenMinkowskiSquare (mom (act g z.2) - mom (act g z.1)) < 0)
    (χ : G → V → ℂ) (hχ : ∀ g x, χ g x ≠ 0)
    (hPolar : ∀ (E : ℝ), 0 < E → ∀ θ,
      χ (R θ) (coord (weinbergWittenAxialMomentum E)) = axialRotationPhase m (θ / 2) ∧
      χ (R θ) (act F (coord (weinbergWittenAxialMomentum E))) =
        axialRotationPhase m (-θ / 2))
    (A : V × V → MultilinearMap (RingHom.id ℂ) (fun _ : Fin r => P) ℂ)
    (hRegular : ∀ g w (z : V × V), weinbergWittenMinkowskiSquare (mom z.2 - mom z.1) < 0 →
      ContinuousAt (weinbergWittenSmearedCovarianceDefect Λ act χ A g w) z)
    (hSmeared : ∀ g w, weinbergWittenZeroOnProductTests μ
      {z : V × V | weinbergWittenMinkowskiSquare (mom z.2 - mom z.1) < 0}
      (weinbergWittenSmearedCovarianceDefect Λ act χ A g w))
    (a : Fin r → Fin 4) (q : ℂ) (hq : q ≠ 0)
    (hPunctured : let x := coord (weinbergWittenTransverseMomentum 0 1)
      Tendsto (fun z => A z (fun j => axialCircularVector (a j)))
        (𝓝[{z : V × V | weinbergWittenMinkowskiSquare (mom z.2 - mom z.1) < 0}] (x, x))
        (𝓝 q)) :
    |m| ≤ (r : ℤ) := by
  classical
  let p₀ := coord (weinbergWittenTransverseMomentum 0 1)
  let D : Set (V × V) := {z | weinbergWittenMinkowskiSquare (mom z.2 - mom z.1) < 0}
  let w (j : Fin r) := axialCircularVector (a j)
  let i (j : Fin r) := if a j = 3 then 2 else a j
  let Q : MultilinearMap (RingHom.id ℂ) (fun _ : Fin r => P) ℂ :=
    q • (MultilinearMap.mkPiAlgebra ℂ (Fin r) ℂ).compLinearMap
      (fun j => LinearMap.proj (R := ℂ) (φ := fun _ : Fin 4 => ℂ) (i j))
  have hEval (j : Fin r) : w j (i j) = 1 := by
    change axialCircularVector (a j) (if a j = 3 then 2 else a j) = 1
    generalize a j = k
    fin_cases k <;> norm_num [axialCircularVector]
  have hQ : Q w = q := by
    simp only [Q, smul_apply, MultilinearMap.compLinearMap_apply,
      MultilinearMap.mkPiAlgebra_apply, LinearMap.proj_apply, hEval, Finset.prod_const_one,
      smul_eq_mul, mul_one]
  let A' := D.piecewise A (fun _ => Q)
  have hAd (z : V × V) (hz : z ∈ D) : A' z = A z := Set.piecewise_eq_of_mem D A _ hz
  have hAc (z : V × V) (hz : z ∉ D) : A' z = Q := Set.piecewise_eq_of_notMem D A _ hz
  have hAt : (p₀, p₀) ∉ D := by simp [D, weinbergWittenMinkowskiSquare]
  have hForward : A' (p₀, p₀) w = q := by rw [hAc _ hAt, hQ]
  have hCont : ContinuousAt (fun z => A' z w) (p₀, p₀) := by
    have hSplit : 𝓝 (p₀, p₀) = 𝓝[D] (p₀, p₀) ⊔ 𝓝[Dᶜ] (p₀, p₀) := by
      rw [← nhdsWithin_union, Set.union_compl_self, nhdsWithin_univ]
    change Tendsto (fun z => A' z w) (𝓝 (p₀, p₀)) (𝓝 (A' (p₀, p₀) w))
    rw [hForward, hSplit, tendsto_sup]
    constructor
    · apply Filter.Tendsto.congr' _ hPunctured
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [hAd z hz]
    · apply Filter.Tendsto.congr' _ tendsto_const_nhds
      filter_upwards [self_mem_nhdsWithin] with z hz
      rw [hAc z hz, hQ]
  have hDef (g : G) (u : Fin r → P) (z : V × V) (hz : z ∈ D) :
      weinbergWittenSmearedCovarianceDefect Λ act χ A' g u z =
        weinbergWittenSmearedCovarianceDefect Λ act χ A g u z := by
    have hActD : (act g z.1, act g z.2) ∈ D := hSpacelike g z hz
    simp only [weinbergWittenSmearedCovarianceDefect, hAd _ hActD, hAd z hz]
  have hOpen : IsOpen D := by
    have hDiff : Continuous (fun z : V × V => mom z.2 - mom z.1) :=
      (hMom.comp continuous_snd).sub (hMom.comp continuous_fst)
    have hSquare : Continuous weinbergWittenMinkowskiSquare := by
      unfold weinbergWittenMinkowskiSquare
      fun_prop
    exact isOpen_lt (hSquare.comp hDiff) continuous_const
  have hRegular' (g : G) (u : Fin r → P) (z : V × V) (hz : z ∈ D) :
      ContinuousAt (weinbergWittenSmearedCovarianceDefect Λ act χ A' g u) z := by
    apply (hRegular g u z hz).congr_of_eventuallyEq
    filter_upwards [hOpen.mem_nhds hz] with p hp
    exact hDef g u p hp
  have hSmeared' (g : G) (u : Fin r → P) : weinbergWittenZeroOnProductTests μ D
      (weinbergWittenSmearedCovarianceDefect Λ act χ A' g u) := by
    intro φ ψ hφ hψ hφc hψc hφ_pos hψ_pos hSupport
    have hEq :
        (fun z => (φ z.1 * ψ z.2) • weinbergWittenSmearedCovarianceDefect Λ act χ A' g u z) =
        (fun z => (φ z.1 * ψ z.2) • weinbergWittenSmearedCovarianceDefect Λ act χ A g u z) := by
      funext z
      by_cases hz : z ∈ D
      · rw [hDef g u z hz]
      by_cases hp : φ z.1 = 0
      · simp [hp]
      by_cases hq' : ψ z.2 = 0
      · simp [hq']
      exact (hz (hSupport ⟨subset_closure (show z.1 ∈ Function.support φ from hp),
        subset_closure (show z.2 ∈ Function.support ψ from hq')⟩)).elim
    rw [hEq]
    exact hSmeared g u φ ψ hφ hψ hφc hψc hφ_pos hψ_pos hSupport
  exact (weinberg_witten_rank_bound_of_distributional_covariance μ m Λ R F hR hRInv hFlip
    hBoost mom coord hMom hCoord hCoordCont hRest act hAct χ hχ hPolar A' hRegular' hSmeared'
    a q hq hForward hCont).2

end Coelestis.QuantumFieldTheory
