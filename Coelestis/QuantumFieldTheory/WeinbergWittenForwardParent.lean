import Coelestis.QuantumFieldTheory.WeinbergWittenRepresentation
import Coelestis.QuantumFieldTheory.WeinbergWittenPacketRate
import Coelestis.QuantumFieldTheory.WeinbergWittenGaussianCharge
import Coelestis.QuantumFieldTheory.WignerTranslationPhase
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# QF-22 · Physical spacelike approach for the Weinberg–Witten argument

A transverse boost of a back-to-back null pair gives an explicit family of
laboratory pairs approaching the same null momentum through nonzero spacelike
transfers. The state transformation law is projective. Its nonzero
multipliers cancel when extracting the matrix element of a covariant operator.
The forward charge is recovered from a continuous laboratory kernel and a
localized packet charge sum rule.
-/

set_option autoImplicit false

open Complex Matrix MeasureTheory Filter
open scoped Topology InnerProductSpace FourierTransform ComplexConjugate

namespace Coelestis.QuantumFieldTheory

local notation "P" => (Fin 4 → ℂ)

/-- A null reference momentum in time, axial, transverse, transverse coordinates. -/
def weinbergWittenAxialMomentum (E : ℝ) : P := ![E, E, 0, 0]

/-- Two spatially separated laboratory momenta with unit time component. -/
def weinbergWittenTransverseMomentum (z v : ℝ) : P := ![1, z, v, 0]

/-- Minkowski square of a real momentum written in complex coordinates. -/
def weinbergWittenMinkowskiSquare (p : P) : ℝ :=
  (p 0).re ^ 2 - (p 1).re ^ 2 - (p 2).re ^ 2 - (p 3).re ^ 2

/-- A transverse boost with rest-energy factor `E` and forward transverse velocity `v`. -/
noncomputable def weinbergWittenTransverseBoost (E v : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  !![(E : ℂ)⁻¹, 0, (E : ℂ)⁻¹ * v, 0;
     0, 1, 0, 0;
     (E : ℂ)⁻¹ * v, 0, (E : ℂ)⁻¹, 0;
     0, 0, 0, 1]

/-- The chosen laboratory component of a covariant operator matrix element. -/
def weinbergWittenForwardComponent
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {r : ℕ}
    (state : P → H)
    (O : MultilinearMap (RingHom.id ℂ) (fun _ : Fin r => P) (H →ₗ[ℂ] H))
    (a : Fin r → Fin 4) (x : P × P) : ℂ :=
  ⟪state x.2, O (fun j => axialCircularVector (a j)) (state x.1)⟫_ℂ

/-- Common transverse boosts approach a forward null momentum through
strictly spacelike transfers, with the boost and both laboratory momenta
given in coordinates. -/
theorem weinberg_witten_punctured_spacelike_path :
    ∃ E v : ℕ → ℝ,
      (∀ n, 0 < E n ∧ 0 < v n ∧ E n ^ 2 + v n ^ 2 = 1) ∧
      (∀ n, let p := weinbergWittenTransverseMomentum (E n) (v n)
            let q := weinbergWittenTransverseMomentum (-E n) (v n)
            let B := weinbergWittenTransverseBoost (E n) (v n)
            B *ᵥ weinbergWittenAxialMomentum (E n) = p ∧
            B *ᵥ (axialFlip *ᵥ weinbergWittenAxialMomentum (E n)) = q ∧
            weinbergWittenMinkowskiSquare p = 0 ∧
            weinbergWittenMinkowskiSquare q = 0 ∧
            weinbergWittenMinkowskiSquare (q - p) = -4 * E n ^ 2 ∧
            weinbergWittenMinkowskiSquare (q - p) < 0) ∧
      Tendsto (fun n => (weinbergWittenTransverseMomentum (E n) (v n),
        weinbergWittenTransverseMomentum (-E n) (v n))) atTop
        (𝓝 (weinbergWittenTransverseMomentum 0 1, weinbergWittenTransverseMomentum 0 1)) := by
  let E (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1 + 1)
  let v (n : ℕ) : ℝ := Real.sqrt (1 - E n ^ 2)
  have hE (n : ℕ) : 0 < E n := by dsimp [E]; positivity
  have hE1 (n : ℕ) : E n < 1 := by
    dsimp [E]
    have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
    exact (div_lt_one (by positivity)).2 (by linarith)
  have hvarg (n : ℕ) : 0 < 1 - E n ^ 2 := by
    nlinarith only [hE n, hE1 n, mul_pos (sub_pos.mpr (hE1 n)) (add_pos zero_lt_one (hE n))]
  have hv (n : ℕ) : 0 < v n := Real.sqrt_pos.2 (hvarg n)
  have hvSq (n : ℕ) : v n ^ 2 = 1 - E n ^ 2 := Real.sq_sqrt (hvarg n).le
  refine ⟨E, v, fun n => ⟨hE n, hv n, by rw [hvSq]; ring⟩, ?_, ?_⟩
  · intro n
    dsimp only
    have hNZ : (E n : ℂ) ≠ 0 := by exact_mod_cast (hE n).ne'
    have hNorm : E n ^ 2 + v n ^ 2 = 1 := by rw [hvSq]; ring
    have hFlip : axialFlip *ᵥ weinbergWittenAxialMomentum (E n) =
        ![(E n : ℂ), -(E n : ℂ), 0, 0] := by
      ext i
      fin_cases i <;>
        simp [axialFlip, weinbergWittenAxialMomentum, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · ext i
      fin_cases i <;>
        simp [weinbergWittenTransverseBoost, weinbergWittenTransverseMomentum,
          weinbergWittenAxialMomentum, Matrix.mulVec, dotProduct, Fin.sum_univ_four, hNZ] <;>
        field_simp [hNZ]
    · rw [hFlip]
      ext i
      fin_cases i <;>
        simp [weinbergWittenTransverseBoost, weinbergWittenTransverseMomentum,
          Matrix.mulVec, dotProduct, Fin.sum_univ_four, hNZ] <;> field_simp [hNZ]
    · norm_num [weinbergWittenMinkowskiSquare, weinbergWittenTransverseMomentum]
      linarith only [hNorm]
    · norm_num [weinbergWittenMinkowskiSquare, weinbergWittenTransverseMomentum]
      nlinarith only [hNorm]
    · norm_num [weinbergWittenMinkowskiSquare, weinbergWittenTransverseMomentum, sub_re]
      ring
    · norm_num [weinbergWittenMinkowskiSquare, weinbergWittenTransverseMomentum, sub_re]
      nlinarith only [sq_pos_of_ne_zero (hE n).ne']
  · have hE0 : Tendsto E atTop (𝓝 0) := by
      have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
        (tendsto_add_atTop_nat 1)
      simpa [E, Nat.cast_add, Function.comp_def, add_assoc] using h
    have hv1 : Tendsto v atTop (𝓝 1) := by
      simpa [v] using ((tendsto_const_nhds (x := (1 : ℝ))).sub (hE0.pow 2)).sqrt
    have hEc : Tendsto (fun n => (E n : ℂ)) atTop (𝓝 0) := by
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hE0
    have hvc : Tendsto (fun n => (v n : ℂ)) atTop (𝓝 1) := by
      simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 1).comp hv1
    apply Tendsto.prodMk_nhds
    · apply tendsto_pi_nhds.2
      intro i
      fin_cases i <;> simp [weinbergWittenTransverseMomentum, hEc, hvc]
    · apply tendsto_pi_nhds.2
      intro i
      fin_cases i <;>
        simp [weinbergWittenTransverseMomentum, hvc,
          show Tendsto (fun n => -(E n : ℂ)) atTop (𝓝 0) by simpa using hEc.neg]

/-- The laboratory component of the transported operator tends to the
charge recovered from shrinking momentum packets. Projective state
phases need no limiting value. A nonzero charge bounds doubled helicity
by the tensor rank. -/
theorem weinberg_witten_spacelike_packet_rank_bound
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {G : Type*} [Group G] {r : ℕ}
    (m : ℤ) (U : G →* (H →ₗ[ℂ] H)) (hUnitary : ∀ g x y, ⟪U g x, U g y⟫_ℂ = ⟪x, y⟫_ℂ)
    (Λ : G →* Matrix (Fin 4) (Fin 4) ℂ) (R : ℝ → G) (F : G)
    (hR : ∀ θ, Λ (R θ) = axialPhysicalRotation θ)
    (hRInv : ∀ θ, (R θ)⁻¹ = R (-θ))
    (hF : ∀ θ, F * R θ = R (-θ) * F) (hFlip : Λ F = axialFlip)
    (hBoost : ∀ E v : ℝ, 0 < E → 0 < v → E ^ 2 + v ^ 2 = 1 →
      ∃ g, Λ g = weinbergWittenTransverseBoost E v)
    (state : P → H)
    (hState : ∀ g p, ∃ c : ℂ, c ≠ 0 ∧ U g (state p) = c • state (Λ g *ᵥ p))
    (hHelicity : ∀ E : ℝ, 0 < E → ∀ θ,
      U (R θ) (state (weinbergWittenAxialMomentum E)) =
        axialRotationPhase m (θ / 2) • state (weinbergWittenAxialMomentum E))
    (O : MultilinearMap (RingHom.id ℂ) (fun _ : Fin r => P) (H →ₗ[ℂ] H))
    (hOp : ∀ g (v : Fin r → P) x, O v (U g x) = U g (O (fun j => Λ (g⁻¹) *ᵥ v j) x))
    (a : Fin r → Fin 4)
    (μ : ℕ → Measure P) (hμ : ∀ n, IsProbabilityMeasure (μ n))
    (ρ : ℕ → ℝ) (hρ : Tendsto ρ atTop (𝓝 0))
    (hSupport : ∀ n, ∀ᵐ x ∂μ n, dist x (weinbergWittenTransverseMomentum 0 1) < ρ n)
    (hCont : ContinuousAt (weinbergWittenForwardComponent state O a)
      (weinbergWittenTransverseMomentum 0 1, weinbergWittenTransverseMomentum 0 1))
    (hIntegral : ∀ n, Integrable (fun x => weinbergWittenForwardComponent state O a (x, x)) (μ n))
    (Gen : H →ₗ[ℂ] H) (u : H) (q : ℂ)
    (hu : ‖u‖ = 1) (hEigen : Gen u = q • u) (hq : q ≠ 0)
    (hCharge : ∀ n, ∫ x, weinbergWittenForwardComponent state O a (x, x) ∂μ n = q) :
    (∃ E v : ℕ → ℝ, (∀ n, 0 < E n ∧ 0 < v n ∧ E n ^ 2 + v n ^ 2 = 1) ∧
      (∀ n, weinbergWittenMinkowskiSquare
        (weinbergWittenTransverseMomentum (-E n) (v n) -
          weinbergWittenTransverseMomentum (E n) (v n)) < 0) ∧
      Tendsto (fun n => weinbergWittenForwardComponent state O a
        (weinbergWittenTransverseMomentum (E n) (v n), weinbergWittenTransverseMomentum (-E n) (v n)))
        atTop (𝓝 q)) ∧ |m| ≤ (r : ℤ) := by
  obtain ⟨E, v, hK, hKinematics, hApproach⟩ := weinberg_witten_punctured_spacelike_path
  let p₀ := weinbergWittenTransverseMomentum 0 1
  let left (n : ℕ) := weinbergWittenTransverseMomentum (E n) (v n)
  let right (n : ℕ) := weinbergWittenTransverseMomentum (-E n) (v n)
  let rest (n : ℕ) := weinbergWittenAxialMomentum (E n)
  let ψ (n : ℕ) := state (rest n)
  let J := weinbergWittenForwardComponent state O a
  have hDiag : ContinuousAt (fun x => J (x, x)) p₀ :=
    hCont.comp' (f := fun x : P => (x, x)) (continuous_id.prodMk continuous_id).continuousAt
  have hForward : J (p₀, p₀) = q :=
    forward_value_of_localized_charge_packets μ hμ p₀ ρ hρ hSupport _ hDiag hIntegral q hCharge
  have hLim : Tendsto (fun n => J (left n, right n)) atTop (𝓝 q) := by
    rw [← hForward]
    exact hCont.tendsto.comp hApproach
  choose g hg using fun n : ℕ => hBoost (E n) (v n) (hK n).1 (hK n).2.1 (hK n).2.2
  have hLeft (n : ℕ) : Λ (g n) *ᵥ rest n = left n := by
    rw [hg]
    exact (hKinematics n).1
  have hRight (n : ℕ) : Λ (g n * F) *ᵥ rest n = right n := by
    rw [map_mul, ← Matrix.mulVec_mulVec, hFlip, hg]
    exact (hKinematics n).2.1
  have hKet (n : ℕ) : ∃ c : ℂ, c ≠ 0 ∧ U (g n) (ψ n) = c • state (left n) := by
    simpa only [ψ, hLeft] using hState (g n) (rest n)
  have hBra (n : ℕ) : ∃ c : ℂ, c ≠ 0 ∧ U (g n) (U F (ψ n)) = c • state (right n) := by
    have h := hState (g n * F) (rest n)
    rw [hRight, map_mul] at h
    exact h
  choose cK hKNZ hKET using hKet
  choose cB hBNZ hBRA using hBra
  let coefficient (n : ℕ) := star (cB n) * cK n
  have hCoefficient (n : ℕ) : coefficient n ≠ 0 := by
    have hStar : star (cB n) ≠ 0 := fun hz => hBNZ n (by
      simpa only [star_star, star_zero] using congrArg star hz)
    exact mul_ne_zero hStar (hKNZ n)
  let contraction (n : ℕ) : (((Fin r → Fin 4) → ℂ) →ₗ[ℂ] ℂ) :=
    { toFun := fun z => (coefficient n)⁻¹ * z a
      map_add' := fun x y => mul_add _ _ _
      map_smul' := by intro c z; simp [mul_left_comm] }
  have hContract (n : ℕ) :
      contraction n (fun a' => ⟪U (g n) (U F (ψ n)),
        O (fun j => axialCircularVector (a' j)) (U (g n) (ψ n))⟫_ℂ) =
      J (left n, right n) := by
    change (coefficient n)⁻¹ *
      ⟪U (g n) (U F (ψ n)), O (fun j => axialCircularVector (a j)) (U (g n) (ψ n))⟫_ℂ =
      J (left n, right n)
    rw [hBRA, hKET, map_smul, inner_smul_left, inner_smul_right]
    change (coefficient n)⁻¹ * (star (cB n) * (cK n * J (left n, right n))) = _
    rw [← mul_assoc (star (cB n)), ← mul_assoc ((coefficient n)⁻¹)]
    change (coefficient n)⁻¹ * coefficient n * _ = _
    rw [inv_mul_cancel₀ (hCoefficient n), one_mul]
  have hGen : ⟪u, Gen u⟫_ℂ = q := by
    rw [hEigen, inner_smul_right, inner_self_eq_norm_sq_to_K, hu]
    simp
  let coeff (n : ℕ) (a' b : Fin r → Fin 4) :=
    ∏ j, axialCircularCoeff (Λ ((g n)⁻¹) *ᵥ axialCircularVector (a' j)) (b j)
  let L (n : ℕ) : (((Fin r → Fin 4) → ℂ) →ₗ[ℂ] ((Fin r → Fin 4) → ℂ)) :=
    { toFun := fun z a' => ∑ b, coeff n a' b * z b
      map_add' := by
        intro A B
        funext a'
        simp [mul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro c A
        funext a'
        simp [Finset.mul_sum, mul_left_comm] }
  have hTransport (n : ℕ) : (fun a' =>
      ⟪U (g n) (U F (ψ n)), O (fun j => axialCircularVector (a' j)) (U (g n) (ψ n))⟫_ℂ) =
      L n (fun b => ⟪U F (ψ n), O (fun j => axialCircularVector (b j)) (ψ n)⟫_ℂ) := by
    funext a'
    rw [hOp, hUnitary]
    have hExpand : (fun j => Λ ((g n)⁻¹) *ᵥ axialCircularVector (a' j)) = fun j =>
        ∑ b, axialCircularCoeff (Λ ((g n)⁻¹) *ᵥ axialCircularVector (a' j)) b •
          axialCircularVector b := by
      funext j
      exact (axial_circular_expand _).symm
    rw [hExpand, O.map_sum]
    simp only [LinearMap.sum_apply, inner_sum]
    change _ = ∑ b, coeff n a' b * _
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [O.map_smul_univ, LinearMap.smul_apply, inner_smul_right]
    rfl
  have hPhase (k : ℤ) (θ : ℝ) :
      axialRotationPhase k (-θ / 2) = axialRotationPhase (-k) (θ / 2) := by
    unfold axialRotationPhase
    congr 1
    push_cast
    ring
  have hPolar (n : ℕ) (θ : ℝ) :
      U (R (-θ)) (ψ n) = axialRotationPhase (-m) (θ / 2) • ψ n :=
    (hHelicity (E n) (hK n).1 (-θ)).trans (congrArg (· • ψ n) (hPhase m θ))
  have hFlipped (n : ℕ) (θ : ℝ) :
      U (R (-θ)) (U F (ψ n)) = axialRotationPhase (-m) (-θ / 2) • U F (ψ n) := by
    have h := weinberg_witten_flip_phase m U R F hF (ψ n) (hHelicity (E n) (hK n).1) (-θ)
    simpa only [neg_neg, hPhase (-m) θ] using h
  have hAxial (θ : ℝ) (v : Fin r → P) (x : H) :
      O v (U (R (-θ)) x) = U (R (-θ))
        (O (fun j => axialPhysicalRotation θ *ᵥ v j) x) := by
    rw [hOp, hRInv, neg_neg, hR]
  have hRank : |(-m)| ≤ (r : ℤ) := by
    refine weinberg_witten_operator_forward_generator (-m) (fun _ => O)
      (fun _ θ => U (R (-θ))) ψ (fun n => U F (ψ n)) (fun _ θ => hUnitary (R (-θ)))
      hPolar hFlipped (fun _ => hAxial) (fun n => (contraction n).comp (L n)) Gen u q
      hu hEigen hq ?_
    rw [hGen]
    simpa only [LinearMap.comp_apply, ← hTransport, hContract] using hLim
  exact ⟨⟨E, v, hK, fun n => (hKinematics n).2.2.2.2.2, hLim⟩, by simpa only [abs_neg] using hRank⟩

/-- A spatial cutoff recovers the normalized charge of a state created from
the vacuum when the integrated current commutator implements the conserved
generator. The commutator can be integrable even though the unsmeared
current on the state has no convergent Bochner integral. -/
theorem weinberg_witten_cutoff_charge_of_ward_commutator
    {X H I : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (ν : Measure X) (l : Filter I) [l.IsCountablyGenerated]
    (vacuum : H) (create : H →L[ℂ] H) (J : X → H →ₗ[ℂ] H)
    (Gen : H →ₗ[ℂ] H) (q : ℂ)
    (hNorm : ‖create vacuum‖ = 1) (hVacuum : Gen vacuum = 0)
    (hCharge : Gen (create vacuum) = q • create vacuum)
    (hComm : Integrable (fun x => J x (create vacuum) - create (J x vacuum)) ν)
    (hWard : (∫ x, J x (create vacuum) - create (J x vacuum) ∂ν) =
      Gen (create vacuum) - create (Gen vacuum))
    (w : I → X → ℂ)
    (hMeas : ∀ᶠ i in l, AEStronglyMeasurable (w i) ν)
    (hBound : ∀ᶠ i in l, ∀ᵐ x ∂ν, ‖w i x‖ ≤ 1)
    (hPoint : ∀ᵐ x ∂ν, Tendsto (fun i => w i x) l (𝓝 1))
    (hIntegrable : ∀ᶠ i in l, Integrable (fun x => w i x • J x (create vacuum)) ν ∧
      Integrable (fun x => w i x • J x vacuum) ν)
    (hVacuumCutoff : Tendsto (fun i => ∫ x, w i x • J x vacuum ∂ν) l (𝓝 0)) :
    Tendsto (fun i => ⟪create vacuum, ∫ x, w i x • J x (create vacuum) ∂ν⟫_ℂ) l (𝓝 q) := by
  let ψ := create vacuum
  let d (x : X) := J x ψ - create (J x vacuum)
  let C (i : I) := ∫ x, w i x • d x ∂ν
  let V (i : I) := ∫ x, w i x • J x vacuum ∂ν
  let Q (i : I) := ∫ x, w i x • J x ψ ∂ν
  have hInt : Integrable d ν := hComm
  have hC : Tendsto C l (𝓝 (∫ x, d x ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖d x‖)
      ?_ ?_ hInt.norm ?_
    · filter_upwards [hMeas] with i hi
      exact hi.smul hInt.aestronglyMeasurable
    · filter_upwards [hBound] with i hi
      filter_upwards [hi] with x hx
      rw [norm_smul]
      exact mul_le_of_le_one_left (norm_nonneg _) hx
    · filter_upwards [hPoint] with x hx
      simpa only [one_smul] using hx.smul_const (d x)
  have hWard' : (∫ x, d x ∂ν) = Gen ψ := by
    simpa only [ψ, d, hVacuum, map_zero, sub_zero] using hWard
  rw [hWard'] at hC
  have hEq : (fun i => C i + create (V i)) =ᶠ[l] Q := by
    filter_upwards [hIntegrable] with i hi
    have hψ : Integrable (fun x => w i x • J x ψ) ν := hi.1
    have hΩ : Integrable (fun x => w i x • J x vacuum) ν := hi.2
    have hCreate : Integrable (fun x => create (w i x • J x vacuum)) ν := create.integrable_comp hΩ
    have hDiff : C i = Q i - create (V i) := calc
      C i = ∫ x, (w i x • J x ψ) - create (w i x • J x vacuum) ∂ν := by
        apply integral_congr_ae
        refine ae_of_all _ fun x => ?_
        simp only [d, smul_sub, map_smul]
      _ = (∫ x, w i x • J x ψ ∂ν) - ∫ x, create (w i x • J x vacuum) ∂ν :=
        integral_sub hψ hCreate
      _ = Q i - create (V i) := by rw [create.integral_comp_comm hΩ]
    rw [hDiff, sub_add_cancel]
  have hVC : Tendsto (fun i => create (V i)) l (𝓝 0) := by
    simpa only [map_zero, V, Function.comp_def] using
      (create.continuous.tendsto 0).comp hVacuumCutoff
  have hQ : Tendsto Q l (𝓝 (Gen ψ)) := by
    simpa only [add_zero] using (hC.add hVC).congr' hEq
  have hInner : Continuous (fun x => ⟪ψ, x⟫_ℂ) := continuous_const.inner continuous_id
  have hValue : ⟪ψ, Gen ψ⟫_ℂ = q := by
    change ⟪create vacuum, Gen (create vacuum)⟫_ℂ = q
    rw [hCharge, inner_smul_right, inner_self_eq_norm_sq_to_K, hNorm]
    simp
  rw [← hValue]
  exact (hInner.tendsto (Gen ψ)).comp hQ

/-- Passing from the two particle momenta to transfer and reference
coordinates identifies the spatially translated current expectation
with the Fourier transform of its transfer marginal. -/
theorem weinberg_witten_translation_kernel_fourier
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    (K : V → V → ℂ)
    (hK : Integrable (fun z : V × V => K (z.1 + z.2) z.2) ((volume : Measure V).prod volume))
    (x : V) :
    (∫ p : V, ∫ p' : V, Complex.exp ((↑(-2 * Real.pi * ⟪p' - p, x⟫_ℝ)) * Complex.I)
      * K p' p) = 𝓕 (fun w : V => ∫ p : V, K (w + p) p) x := by
  let phase (w : V) : ℂ := Complex.exp ((↑(-2 * Real.pi * ⟪w, x⟫_ℝ)) * Complex.I)
  have hPhase : Continuous phase := by
    dsimp only [phase]
    fun_prop
  have hNorm (w : V) : ‖phase w‖ = 1 := by simp [phase, Complex.norm_exp]
  have hInt : Integrable (fun z : V × V => phase z.1 * K (z.1 + z.2) z.2)
      ((volume : Measure V).prod volume) :=
    hK.bdd_mul ((hPhase.comp continuous_fst).aestronglyMeasurable)
      (ae_of_all _ fun z => (hNorm z.1).le)
  change (∫ p : V, ∫ p' : V, phase (p' - p) * K p' p) = _
  calc
    _ = ∫ p : V, ∫ w : V, phase w * K (w + p) p := by
      apply integral_congr_ae
      refine ae_of_all _ fun p => ?_
      have h := integral_add_right_eq_self (μ := (volume : Measure V))
        (fun y : V => phase (y - p) * K y p) p
      simpa only [add_sub_cancel_right] using h.symm
    _ = ∫ w : V, ∫ p : V, phase w * K (w + p) p :=
      (integral_integral_swap (f := fun w p : V => phase w * K (w + p) p) hInt).symm
    _ = _ := by
      rw [Real.fourier_eq']
      apply integral_congr_ae
      exact ae_of_all _ fun w => integral_const_mul (phase w) (fun p : V => K (w + p) p)

/-- The ordinary two-momentum kernel after inserting a regular wave packet. -/
def weinbergWittenRegularPacketKernel {V : Type*}
    (K : V → V → ℂ) (f : V → ℂ) (p' p : V) : ℂ :=
  conj (f p') * K p' p * f p

/-- Spatial covariance and the Wigner translation phase derive the
two-momentum translation formula from a kernel of the operator at the
origin. No charge sum rule is used in this derivation. -/
theorem weinberg_witten_current_translation_of_origin_kernel
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (T : Multiplicative V →* (H →ₗ[ℂ] H))
    (hU : ∀ x u v, ⟪T x u, T x v⟫_ℂ = ⟪u, v⟫_ℂ)
    (J : V → H →ₗ[ℂ] H)
    (hCov : ∀ x u, T (Multiplicative.ofAdd x) (J x u) = J 0 (T (Multiplicative.ofAdd x) u))
    (wave : H → V → ℂ)
    (hWave : ∀ x u p, wave (T (Multiplicative.ofAdd x) u) p =
      wignerTranslationPhase (fun x p : V => 2 * Real.pi * ⟪p, x⟫_ℝ) x p * wave u p)
    (K : V → V → ℂ)
    (hOrigin : ∀ u, ⟪u, J 0 u⟫_ℂ = ∫ p : V, ∫ p' : V, weinbergWittenRegularPacketKernel K (wave u) p' p)
    (u : H) (x : V) :
    ⟪u, J x u⟫_ℂ = ∫ p : V, ∫ p' : V,
      Complex.exp ((↑(-2 * Real.pi * ⟪p' - p, x⟫_ℝ)) * Complex.I) *
        (weinbergWittenRegularPacketKernel K (wave u) p' p) := by
  let phase (p : V) := wignerTranslationPhase (fun x p : V => 2 * Real.pi * ⟪p, x⟫_ℝ) x p
  have hTransfer (p p' : V) : conj (phase p') * phase p =
      Complex.exp ((↑(-2 * Real.pi * ⟪p' - p, x⟫_ℝ)) * Complex.I) := by
    unfold phase wignerTranslationPhase
    rw [← Complex.exp_conj, ← Complex.exp_add, inner_sub_left]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
    congr 1
    push_cast
    ring
  calc
    _ = ⟪T (Multiplicative.ofAdd x) u, T (Multiplicative.ofAdd x) (J x u)⟫_ℂ :=
      (hU _ _ _).symm
    _ = ⟪T (Multiplicative.ofAdd x) u, J 0 (T (Multiplicative.ofAdd x) u)⟫_ℂ := by rw [hCov]
    _ = ∫ p : V, ∫ p' : V,
        weinbergWittenRegularPacketKernel K (wave (T (Multiplicative.ofAdd x) u)) p' p := hOrigin _
    _ = _ := by
      apply integral_congr_ae
      refine ae_of_all _ fun p => ?_
      apply integral_congr_ae
      refine ae_of_all _ fun p' => ?_
      change conj (wave (T (Multiplicative.ofAdd x) u) p') * K p' p *
        wave (T (Multiplicative.ofAdd x) u) p =
        Complex.exp ((↑(-2 * Real.pi * ⟪p' - p, x⟫_ℝ)) * Complex.I) *
          (conj (wave u p') * K p' p * wave u p)
      rw [hWave x u p', hWave x u p, map_mul, ← hTransfer p p']
      change (conj (phase p') * conj (wave u p')) * K p' p * (phase p * wave u p) =
        (conj (phase p') * phase p) * (conj (wave u p') * K p' p * wave u p)
      ring

/-- The Ward commutator of a spatially covariant current with a regular
kernel at the origin fixes the packet kernel's diagonal charge sum rule.
The Gaussian cutoff is removed by the two independent limits in position
and transfer coordinates. -/
theorem weinberg_witten_gaussian_diagonal_charge_of_ward
    {V H : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (vacuum : H) (create : H →L[ℂ] H) (J : V → H →ₗ[ℂ] H)
    (Gen : H →ₗ[ℂ] H) (q : ℂ)
    (hNorm : ‖create vacuum‖ = 1) (hVacuum : Gen vacuum = 0)
    (hCharge : Gen (create vacuum) = q • create vacuum)
    (hComm : Integrable (fun x => J x (create vacuum) - create (J x vacuum)))
    (hWard : (∫ x, J x (create vacuum) - create (J x vacuum)) =
      Gen (create vacuum) - create (Gen vacuum))
    (hInt : ∀ᶠ R : ℝ in atTop,
      Integrable (fun x => Complex.exp (-(R : ℂ)⁻¹ * ‖x‖ ^ 2) • J x (create vacuum)) ∧
      Integrable (fun x => Complex.exp (-(R : ℂ)⁻¹ * ‖x‖ ^ 2) • J x vacuum))
    (hVacuumCutoff : Tendsto (fun R : ℝ => ∫ x,
      Complex.exp (-(R : ℂ)⁻¹ * ‖x‖ ^ 2) • J x vacuum) atTop (𝓝 0))
    (T : Multiplicative V →* (H →ₗ[ℂ] H))
    (hU : ∀ x u v, ⟪T x u, T x v⟫_ℂ = ⟪u, v⟫_ℂ)
    (hCov : ∀ x u, T (Multiplicative.ofAdd x) (J x u) = J 0 (T (Multiplicative.ofAdd x) u))
    (wave : H → V → ℂ)
    (hWave : ∀ x u p, wave (T (Multiplicative.ofAdd x) u) p =
      wignerTranslationPhase (fun x p : V => 2 * Real.pi * ⟪p, x⟫_ℝ) x p * wave u p)
    (K : V → V → ℂ)
    (hOrigin : ∀ u, ⟪u, J 0 u⟫_ℂ = ∫ p : V, ∫ p' : V,
      weinbergWittenRegularPacketKernel K (wave u) p' p)
    (hK : Integrable (fun z : V × V => weinbergWittenRegularPacketKernel K
      (wave (create vacuum)) (z.1 + z.2) z.2) ((volume : Measure V).prod volume))
    (hContinuous : ContinuousAt (fun w : V => ∫ p : V,
      weinbergWittenRegularPacketKernel K (wave (create vacuum)) (w + p) p) 0) :
    (∫ p : V, weinbergWittenRegularPacketKernel K (wave (create vacuum)) p p) = q := by
  let ψ := create vacuum
  let w (R : ℝ) (x : V) := Complex.exp (-(R : ℂ)⁻¹ * ‖x‖ ^ 2)
  let Kψ := weinbergWittenRegularPacketKernel K (wave ψ)
  let K' (z p : V) := Kψ (z + p) p
  have hCurrent := weinberg_witten_current_translation_of_origin_kernel T hU J hCov wave hWave K hOrigin ψ
  have hMeas : ∀ᶠ R : ℝ in atTop, AEStronglyMeasurable (w R) (volume : Measure V) := by
    apply Eventually.of_forall
    intro R
    have h : Continuous (w R) := by dsimp only [w]; fun_prop
    exact h.aestronglyMeasurable
  have hBound : ∀ᶠ R : ℝ in atTop, ∀ᵐ x ∂(volume : Measure V), ‖w R x‖ ≤ 1 := by
    filter_upwards [Ioi_mem_atTop (0 : ℝ)] with R hR
    refine ae_of_all _ fun x => ?_
    dsimp [w]
    rw [Complex.norm_exp, Real.exp_le_one_iff, ← Complex.ofReal_inv, ← Complex.ofReal_pow,
      ← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (inv_nonneg.mpr hR.le)) (sq_nonneg _)
  have hPoint : ∀ᵐ x ∂(volume : Measure V), Tendsto (fun R : ℝ => w R x) atTop (𝓝 1) := by
    refine ae_of_all _ fun x => ?_
    have h : Tendsto (fun R : ℝ => (R : ℂ)⁻¹) atTop (𝓝 0) := by
      simpa [Function.comp_def, Complex.ofReal_inv] using (Complex.continuous_ofReal.tendsto 0).comp
        (tendsto_inv_atTop_zero : Tendsto (fun R : ℝ => R⁻¹) atTop (𝓝 0))
    have hMul : Tendsto (fun R : ℝ => -(R : ℂ)⁻¹ * (‖x‖ : ℂ) ^ 2) atTop (𝓝 0) := by
      simpa only [neg_zero, zero_mul] using h.neg.mul_const ((‖x‖ : ℂ) ^ 2)
    simpa only [w, Function.comp_def, Complex.exp_zero] using
      (Complex.continuous_exp.tendsto 0).comp hMul
  have hPosition := weinberg_witten_cutoff_charge_of_ward_commutator
    (volume : Measure V) atTop vacuum create J Gen q hNorm hVacuum hCharge hComm hWard
    w hMeas hBound hPoint hInt hVacuumCutoff
  have hCompare : (fun R => ⟪ψ, ∫ x, w R x • J x ψ⟫_ℂ) =ᶠ[atTop]
      weinbergWittenGaussianCharge K' := by
    filter_upwards [hInt] with R hR
    have hi : Integrable (fun x => w R x • J x ψ) := hR.1
    have hInner : ⟪ψ, ∫ x, w R x • J x ψ⟫_ℂ =
        ∫ x, ⟪ψ, w R x • J x ψ⟫_ℂ :=
      ((innerSL ℂ ψ).integral_comp_comm hi).symm
    rw [hInner, weinbergWittenGaussianCharge]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    change ⟪ψ, w R x • J x ψ⟫_ℂ = w R x * 𝓕 (fun z : V => ∫ p : V, K' z p) x
    rw [inner_smul_right, hCurrent x]
    exact congrArg (w R x * ·) (weinberg_witten_translation_kernel_fourier Kψ hK x)
  have hMomentum := weinberg_witten_gaussian_charge_tendsto_diagonal K' hK hContinuous
  have hEqual := tendsto_nhds_unique hMomentum (hPosition.congr' hCompare)
  simpa [K'] using hEqual

/-- The spatial translation generator is multiplication by the corresponding
momentum component in a regular momentum representation. The generator is
specified by the derivative on its domain, in the (2π) Fourier convention. -/
theorem wigner_translation_generator_spectral_component
    {A Y H : Type*} [AddCommGroup A] [Module ℝ A]
    [AddCommGroup H] [Module ℂ H]
    (T : Multiplicative A →* (H →ₗ[ℂ] H)) (B : A →ₗ[ℝ] (Y → ℝ)) (wave : H → Y → ℂ)
    (hWave : ∀ x u p, wave (T (Multiplicative.ofAdd x) u) p =
      wignerTranslationPhase (fun (x : A) (p : Y) => 2 * Real.pi * B x p) x p * wave u p)
    (Gen : H →ₗ[ℂ] H) (a : A) (p : Y) (u : H)
    (hGenerator : HasDerivAt (fun t : ℝ => wave (T (Multiplicative.ofAdd (t • a)) u) p)
      ((↑(2 * Real.pi) : ℂ) * Complex.I * wave (Gen u) p) 0) :
    wave (Gen u) p = (B a p : ℂ) * wave u p := by
  let c : ℂ := (↑(2 * Real.pi * B a p) : ℂ) * Complex.I
  have hTrajectory : (fun t : ℝ => wave (T (Multiplicative.ofAdd (t • a)) u) p) =
      fun t : ℝ => Complex.exp ((t : ℂ) * c) * wave u p := by
    funext t
    rw [hWave, wignerTranslationPhase, map_smul, Pi.smul_apply, smul_eq_mul]
    apply congrArg (fun z : ℂ => Complex.exp z * wave u p)
    dsimp only [c]
    push_cast
    ring
  have hLin : HasDerivAt (fun t : ℝ => (t : ℂ) * c) c 0 := by
    simpa [mul_comm] using ((hasDerivAt_id (0 : ℂ)).mul_const c).comp_ofReal
  have hDeriv : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * c) * wave u p)
      (c * wave u p) 0 := by
    simpa only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul]
      using hLin.cexp.mul_const (wave u p)
  rw [hTrajectory] at hGenerator
  have hEq := hGenerator.unique hDeriv
  apply mul_left_cancel₀ (a := (↑(2 * Real.pi) : ℂ) * Complex.I)
    (mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity)) Complex.I_ne_zero)
  convert hEq using 1
  dsimp [c]
  push_cast
  ring

end Coelestis.QuantumFieldTheory
