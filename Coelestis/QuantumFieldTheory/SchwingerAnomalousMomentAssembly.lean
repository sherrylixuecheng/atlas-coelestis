import Coelestis.QuantumFieldTheory.SchwingerLoopNumerator
import Coelestis.QuantumFieldTheory.SchwingerRegulatedTransferLimit
import Coelestis.QuantumFieldTheory.SchwingerRadialLoop

/-!
# QF-03 · Schwinger's one-loop anomalous magnetic moment `a = alpha/(2π)`

Version (owner's reading of 2026-12-18): the one-loop QED vertex is supplied
in Feynman-parameterized Euclidean form, and `a = (g-2)/2 = alpha/(2π)` is
derived from it.

Setting. Fix an orthonormal gamma frame (`metric i ^ 2 = 1`, four-dimensional
unit contraction), a positive pole mass `m`, and an on-shell kinematic point
with outgoing and incoming slashed momenta `P`, `Q`, the vertex gamma `G`,
`d = p'·p` and spacelike transfer `t = -q² = 2d - 2m² > 0`. The on-shell
matrix element is a real-linear map `f` with both external Dirac equations.
Each frame and on-shell condition is a field of `SchwingerOnShellKinematics`.

The photon carries a mass `λ > 0` (the QF-122 infrared regulator), so the
photon Feynman parameter `1 - x - y` multiplies `λ²` in the denominator.

Supplied vertex (`SchwingerSuppliedVertex`). For each pair of fermion
Feynman parameters `(x, y)` with `x, y ≥ 0` and `x + y ≤ 1`:
* the loop integration is a linear functional `E x y` on loop-momentum
  polynomials with symmetric moments (odd moments vanish,
  `E(kᵢkⱼ) = δᵢⱼ ηᵢ s(x,y)`);
* its normalization `E x y 1` is the infinite-cutoff limit of the Euclidean
  radial integral `∫ d⁴k/(2π)⁴ (k² + Δ)⁻³` with
  `Δ_λ = (x+y)² m² + x y t + (1-x-y) λ²` (QF-129 defines the radial
  integral). It is positive on the whole closed simplex because `λ > 0`;
* `J x y` is the weak loop integral of the shifted numerator
  `Σᵢ ηᵢ γᵢ (k̸ + A + m) G (k̸ + B + m) γᵢ`;
* the vertex correction is `Λ = -8π alpha ∫₀¹ dz ∫₀^{1-z} dx J(x, 1-z-x)`,
  tested by every linear functional. The prefactor is `-2e²` with
  `e² = 4π alpha`; it includes the factor two of the Feynman
  parameterization of three propagators. With `λ > 0` the `γ^μ` part of the
  integrand is bounded on the simplex, so this condition can hold for an
  untuned quadratic moment.

The form factors are the coefficients in
`Λ = F₁ G + (F₂/m) (iσ^{μν}q_ν/2)` of two linearly independent on-shell
structures.

Derived. The linear loop-momentum terms integrate to zero, and the quadratic
term is proportional to `G`. Neither reaches the Pauli coefficient
(`schwinger_loop_pauli_coefficient`). Symmetrizing the fermion parameters,
the Gordon reduction of QF-71 and the radial limit of QF-129 give
`F₂(t, λ) = (alpha/π) ∫₀¹ dz ∫₀^{1-z} dx m² z(1-z)/((1-z)² m² + x(1-z-x) t + z λ²)`
(`schwinger_supplied_vertex_pauli_form_factor`). The Pauli form factor is
infrared finite: as `λ → 0⁺` it tends to the massless-photon integral, which
tends to the static QF-67 value `alpha/(2π)` as `t → 0⁺`. The joint limit
`(t, λ) → (0⁺, 0⁺)` is also `alpha/(2π)` (`SchwingerRegulatedTransferLimit`).
With the charge normalization `F₁ → 1` and `g = 2(F₁ + F₂)`, this gives
`(g-2)/2 → alpha/(2π)` (`schwinger_anomalous_magnetic_moment`).

Not covered: deriving the supplied vertex from the QED Feynman rules, the
Minkowski `iε` integral and Wick rotation, the regularization of the
quadratic moment `s`, charge renormalization (`F₁(0) = 1` is a hypothesis),
the identification `g = 2(F₁(0) + F₂(0))` from the coupling to a static
magnetic field, and the infrared behaviour of `F₁`, which is
logarithmically divergent as `λ → 0` before renormalization.
Catalogue id: QF-03. Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

open Filter Set
open scoped BigOperators Topology

namespace Coelestis.QuantumFieldTheory

variable {R : Type*} [Ring R] [Algebra ℝ R]
variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- Feynman-parameter denominator of the vertex with photon mass `lam` at
fermion parameters `x`, `y` (photon parameter `1 - x - y`) and spacelike
transfer `t = -q²`. -/
def schwingerVertexDenominator (m t lam x y : ℝ) : ℝ :=
  (x + y) ^ 2 * m ^ 2 + x * y * t + (1 - x - y) * lam ^ 2

/-- Gamma-frame, momentum and on-shell conditions at one kinematic point with
spacelike transfer `t = 2 p'·p - 2m²`. -/
structure SchwingerOnShellKinematics (metric : Fin 4 → ℝ) (gamma : Fin 4 → R)
    (f : R →ₗ[ℝ] V) (P Q G : R) (p q g : Fin 4 → ℝ) (u v d m t : ℝ) : Prop where
  hMetricSq : ∀ i, metric i * metric i = 1
  hUnit : qedGammaSandwich metric gamma 1 = (4 : ℝ) • (1 : R)
  hP : ∀ i, gamma i * P + P * gamma i = (2 * p i) • (1 : R)
  hQ : ∀ i, gamma i * Q + Q * gamma i = (2 * q i) • (1 : R)
  hG : ∀ i, gamma i * G + G * gamma i = (2 * g i) • (1 : R)
  hPc : ∑ i, (metric i * p i) • gamma i = P
  hQc : ∑ i, (metric i * q i) • gamma i = Q
  hGc : ∑ i, (metric i * g i) • gamma i = G
  hGP : G * P + P * G = (2 * u) • (1 : R)
  hGQ : G * Q + Q * G = (2 * v) • (1 : R)
  hPQ : Q * P + P * Q = (2 * d) • (1 : R)
  hOnP : ∀ X : R, f (P * X) = m • f X
  hOnQ : ∀ X : R, f (X * Q) = m • f X
  hTransfer : 2 * d = 2 * m ^ 2 + t

/-- The supplied Feynman-parameterized Euclidean one-loop vertex `Λ`, with
loop functionals `E`, quadratic moments `s` and loop integrals `J`, at
spacelike transfer `t` and photon mass `lam`. -/
structure SchwingerSuppliedVertex (metric : Fin 4 → ℝ) (gamma : Fin 4 → R)
    (f : R →ₗ[ℝ] V) (P Q G : R) (m t lam alpha : ℝ)
    (E : ℝ → ℝ → MvPolynomial (Fin 4) ℝ →ₗ[ℝ] ℝ) (s : ℝ → ℝ → ℝ) (J : ℝ → ℝ → V)
    (Λ : V) : Prop where
  hOdd : ∀ x y i, E x y (MvPolynomial.X i) = 0
  hEven : ∀ x y i j, E x y (MvPolynomial.X i * MvPolynomial.X j) =
    if i = j then metric i * s x y else 0
  hRadial : ∀ x y, 0 ≤ x → 0 ≤ y → x + y ≤ 1 →
    Tendsto (fun cutoff => schwingerRadialLoop (schwingerVertexDenominator m t lam x y) cutoff /
      (16 * Real.pi ^ 2)) atTop (𝓝 (E x y 1))
  hLoop : ∀ x y, IsSchwingerWeakLoopIntegral (E x y)
    (fun k => f (schwingerLoopNumerator metric gamma P Q G m x y k)) (J x y)
  hParam : ∀ φ : Module.Dual ℝ V, φ Λ =
    -(8 * Real.pi * alpha) * ∫ z in (0 : ℝ)..1, ∫ x in (0 : ℝ)..(1 - z), φ (J x (1 - z - x))

/-- A functional that vanishes on the first of two independent vectors and is
one on the second. -/
private theorem exists_dual_zero_one {a b : V} (hIndep : LinearIndependent ℝ ![a, b]) :
    ∃ φ : Module.Dual ℝ V, φ a = 0 ∧ φ b = 1 := by
  let W := ℝ ∙ a
  have hb : Submodule.Quotient.mk (p := W) b ≠ 0 := by
    intro h
    rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton] at h
    obtain ⟨r, hr⟩ := h
    have := (LinearIndependent.pair_iff.mp hIndep) r (-1) (by rw [hr]; simp)
    norm_num at this
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one ℝ hb
  have ha : Submodule.Quotient.mk (p := W) a = 0 := by
    rw [Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_span_singleton_self a
  refine ⟨ψ ∘ₗ W.mkQ, ?_, hψ⟩
  simp [ha]

/-- At a spacelike kinematic point and positive photon mass, the Pauli form
factor of the supplied vertex is the Feynman-parameter integral
`schwingerPauliRegIntegral alpha m t lam`. -/
theorem schwinger_supplied_vertex_pauli_form_factor (metric : Fin 4 → ℝ) (gamma : Fin 4 → R)
    (f : R →ₗ[ℝ] V) (P Q G : R) (p q g : Fin 4 → ℝ) (u v d m t lam alpha : ℝ)
    (E : ℝ → ℝ → MvPolynomial (Fin 4) ℝ →ₗ[ℝ] ℝ) (s : ℝ → ℝ → ℝ) (J : ℝ → ℝ → V)
    (Λ : V) (F₁ F₂ : ℝ)
    (hm : 0 < m) (ht : 0 ≤ t) (hlam : 0 < lam)
    (hKin : SchwingerOnShellKinematics metric gamma f P Q G p q g u v d m t)
    (hVertex : SchwingerSuppliedVertex metric gamma f P Q G m t lam alpha E s J Λ)
    (hIndep : LinearIndependent ℝ ![f G, f (schwingerPauliStructure P Q G)])
    (hForm : Λ = F₁ • f G + (F₂ / m) • f (schwingerPauliStructure P Q G)) :
    F₂ = schwingerPauliRegIntegral alpha m t lam := by
  obtain ⟨φ, hφG, hφPauli⟩ := exists_dual_zero_one hIndep
  have hπ : 0 < Real.pi := Real.pi_pos
  -- Normalization of each loop functional from the radial limit.
  have hDpos : ∀ x y, 0 ≤ x → 0 ≤ y → x + y ≤ 1 →
      0 < schwingerVertexDenominator m t lam x y := by
    intro x y hx hy hxy
    unfold schwingerVertexDenominator
    have hxyt : 0 ≤ x * y * t := mul_nonneg (mul_nonneg hx hy) ht
    have hl2 : 0 < lam ^ 2 := by positivity
    rcases eq_or_lt_of_le (add_nonneg hx hy) with h0 | hpos
    · have hx0 : x = 0 := by linarith
      have hy0 : y = 0 := by linarith
      subst hx0 hy0
      simpa using hl2
    · have : 0 < (x + y) ^ 2 * m ^ 2 := by positivity
      nlinarith [mul_nonneg (sub_nonneg.mpr hxy) hl2.le]
  have hNorm : ∀ x y, 0 ≤ x → 0 ≤ y → x + y ≤ 1 →
      E x y 1 = 1 / (32 * Real.pi ^ 2 * schwingerVertexDenominator m t lam x y) := by
    intro x y hx hy hxy
    have hD := hDpos x y hx hy hxy
    exact tendsto_nhds_unique (hVertex.hRadial x y hx hy hxy) (schwinger_radial_loop_limit hD)
  -- The Pauli integrand of the transfer integral.
  let H : ℝ → ℝ → ℝ := fun z x =>
    m ^ 2 * ((1 - z) * z) / ((1 - z) ^ 2 * m ^ 2 + x * (1 - z - x) * t + z * lam ^ 2)
  have hInner : ∀ z ∈ Ioo (0 : ℝ) 1,
      (∫ x in (0 : ℝ)..(1 - z), φ (J x (1 - z - x))) =
        -(1 / (8 * Real.pi ^ 2 * m)) * ∫ x in (0 : ℝ)..(1 - z), H z x := by
    intro z hz
    set b := 1 - z with hbdef
    have hb : 0 < b := sub_pos.mpr hz.2
    let gφ : ℝ → ℝ := fun x => φ (J x (b - x))
    have hDen : ∀ x ∈ Icc (0 : ℝ) b, 0 < schwingerVertexDenominator m t lam x (b - x) :=
      fun x hx => hDpos x (b - x) hx.1 (sub_nonneg.mpr hx.2) (by linarith [hz.1, hbdef])
    -- Each loop integral is `E(1)` times the contracted numerator plus a multiple of `G`.
    have hLoopEq : ∀ x y, J x y = E x y 1 • f (schwingerContractedNumerator P Q G u v m x y) +
        (4 * s x y) • f G := fun x y =>
      schwinger_loop_numerator_integral metric gamma f P Q G p q g u v m x y (s x y) (E x y)
        (J x y) hKin.hMetricSq hKin.hUnit hKin.hP hKin.hQ hKin.hG hKin.hPc hKin.hQc hKin.hGc
        hKin.hGP hKin.hGQ (hVertex.hOdd x y) (hVertex.hEven x y) (hVertex.hLoop x y)
    -- Continuity of the parameter integrand on the inner interval.
    have hNumCont : Continuous fun x =>
        φ (f (schwingerContractedNumerator P Q G u v m x (b - x))) := by
      unfold schwingerContractedNumerator
      simp only [map_add, map_sub, map_smul, smul_eq_mul, sub_mul, mul_sub, smul_mul_assoc,
        mul_smul_comm, smul_sub, smul_smul]
      fun_prop
    have hgEq : EqOn gφ (fun x => E x (b - x) 1 *
        φ (f (schwingerContractedNumerator P Q G u v m x (b - x)))) (Icc 0 b) := by
      intro x _
      simp only [gφ, hLoopEq, map_add, map_smul, smul_eq_mul, hφG, mul_zero, add_zero]
    have hgCont : ContinuousOn gφ (Icc 0 b) := by
      refine ContinuousOn.congr ?_ hgEq
      refine ContinuousOn.mul ?_ hNumCont.continuousOn
      have hEq1 : EqOn (fun x => E x (b - x) 1)
          (fun x => 1 / (32 * Real.pi ^ 2 * schwingerVertexDenominator m t lam x (b - x)))
          (Icc 0 b) := by
        intro x hx
        exact hNorm x (b - x) hx.1 (sub_nonneg.mpr hx.2) (by linarith [hz.1, hbdef])
      have hDcont : Continuous
          (fun x => 32 * Real.pi ^ 2 * schwingerVertexDenominator m t lam x (b - x)) := by
        unfold schwingerVertexDenominator; fun_prop
      have hDne : ∀ x ∈ Icc (0 : ℝ) b,
          32 * Real.pi ^ 2 * schwingerVertexDenominator m t lam x (b - x) ≠ 0 := fun x hx =>
        (mul_pos (by positivity) (hDen x hx)).ne'
      exact ContinuousOn.congr (continuousOn_const.div hDcont.continuousOn hDne) hEq1
    have hgInt : IntervalIntegrable gφ MeasureTheory.volume 0 b :=
      hgCont.intervalIntegrable_of_Icc hb.le
    have hgIntRev : IntervalIntegrable (fun x => gφ (b - x)) MeasureTheory.volume 0 b := by
      have h := hgInt.comp_sub_left b
      simp only [sub_zero, sub_self] at h
      exact h.symm
    -- Pointwise value of the symmetrized integrand.
    have hPair : ∀ x ∈ uIcc (0 : ℝ) b,
        gφ x + gφ (b - x) = 2 * (-(1 / (8 * Real.pi ^ 2 * m)) * H z x) := by
      intro x hx
      rw [uIcc_of_le hb.le] at hx
      have hx0 : 0 ≤ x := hx.1
      have hy0 : 0 ≤ b - x := sub_nonneg.mpr hx.2
      have hNxy := hNorm x (b - x) hx0 hy0 (by linarith [hz.1, hbdef])
      have hNyx := hNorm (b - x) x hy0 hx0 (by linarith [hz.1, hbdef])
      have hSame : E (b - x) x 1 = E x (b - x) 1 := by
        rw [hNyx, hNxy, schwingerVertexDenominator, schwingerVertexDenominator]
        ring_nf
      have hPauli := schwinger_loop_pauli_coefficient metric gamma f P Q G p q g u v d m x (b - x)
        (s x (b - x)) (s (b - x) x) (E x (b - x)) (E (b - x) x) (J x (b - x)) (J (b - x) x)
        hKin.hMetricSq hKin.hUnit hKin.hP hKin.hQ hKin.hG hKin.hPc hKin.hQc hKin.hGc hKin.hGP
        hKin.hGQ hKin.hPQ hKin.hOnP hKin.hOnQ (hVertex.hOdd _ _) (hVertex.hEven _ _)
        (hVertex.hOdd _ _) (hVertex.hEven _ _) hSame (hVertex.hLoop _ _) (hVertex.hLoop _ _)
      dsimp only at hPauli
      have hφPair := congrArg φ hPauli
      simp only [map_smul, map_add, map_sub, smul_eq_mul, hφG, hφPauli, mul_zero, mul_one,
        zero_sub] at hφPair
      have hRev : gφ (b - x) = φ (J (b - x) x) := by
        simp only [gφ, sub_sub_cancel]
      rw [hRev]
      have hSum : φ (J x (b - x)) + φ (J (b - x) x) =
          -(2 * (E x (b - x) 1 * (4 * m * (x + (b - x)) * (1 - (x + (b - x)))))) := by
        linarith
      simp only [gφ]
      rw [hSum, hNxy]
      have hD := hDen x hx
      have hDeq : schwingerVertexDenominator m t lam x (b - x) =
          (1 - z) ^ 2 * m ^ 2 + x * (1 - z - x) * t + z * lam ^ 2 := by
        unfold schwingerVertexDenominator; rw [hbdef]; ring
      simp only [H]
      rw [← hDeq, hbdef]
      rw [hbdef] at hD
      field_simp
      ring
    have hSym : (∫ x in (0 : ℝ)..b, gφ (b - x)) = ∫ x in (0 : ℝ)..b, gφ x := by
      rw [intervalIntegral.integral_comp_sub_left]
      simp only [sub_zero, sub_self]
    have hTwice : 2 * (∫ x in (0 : ℝ)..b, gφ x) =
        ∫ x in (0 : ℝ)..b, 2 * (-(1 / (8 * Real.pi ^ 2 * m)) * H z x) := by
      rw [← intervalIntegral.integral_congr hPair, intervalIntegral.integral_add hgInt hgIntRev,
        hSym]
      ring
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hTwice
    change (∫ x in (0 : ℝ)..b, gφ x) = _
    linarith
  have hφΛ : φ Λ = F₂ / m := by
    rw [hForm]
    simp [hφG, hφPauli]
  have hParam := hVertex.hParam φ
  rw [intervalIntegral.integral_congr_Ioo_of_le zero_le_one hInner,
    intervalIntegral.integral_const_mul, hφΛ] at hParam
  unfold schwingerPauliRegIntegral
  have hmne : m ≠ 0 := hm.ne'
  have hπne : Real.pi ≠ 0 := hπ.ne'
  field_simp at hParam
  rw [show (∫ z in (0 : ℝ)..1, ∫ x in (0 : ℝ)..(1 - z),
      m ^ 2 * ((1 - z) * z) / ((1 - z) ^ 2 * m ^ 2 + x * (1 - z - x) * t + z * lam ^ 2)) =
      ∫ z in (0 : ℝ)..1, ∫ x in (0 : ℝ)..(1 - z), H z x from rfl]
  field_simp
  linarith

/-- Schwinger's term. Along spacelike transfers `t > 0` and photon masses
`lam > 0`, the Pauli form factor `F₂(t, lam)` of the supplied vertex
* tends, as the photon mass is removed at fixed `t`, to the massless-photon
  integral `schwingerPauliTransferIntegral alpha m t`, which tends to
  `alpha/(2π)` as `t → 0⁺` (iterated limit);
* tends to `alpha/(2π)` as `(t, lam) → (0⁺, 0⁺)` jointly.
With the charge normalization `Fcharge → 1`, the anomaly `(g-2)/2`, where
`g = 2(Fcharge + F₂)`, tends jointly to the same value.

Key step assumed for the last claim: the charge limit `Fcharge → 1` is a joint
hypothesis on an unconstrained `Fcharge`, which is not tied to the loop vertex.
The statements about `F₂` do not use it. -/
theorem schwinger_anomalous_magnetic_moment (metric : Fin 4 → ℝ) (gamma : Fin 4 → R)
    (m alpha : ℝ) (hm : 0 < m)
    (f : ℝ → R →ₗ[ℝ] V) (P Q G : ℝ → R) (p q g : ℝ → Fin 4 → ℝ) (u v d : ℝ → ℝ)
    (Λ : ℝ → ℝ → V) (F₁loop F₂ Fcharge : ℝ → ℝ → ℝ)
    (hKin : ∀ t, 0 < t →
      SchwingerOnShellKinematics metric gamma (f t) (P t) (Q t) (G t) (p t) (q t) (g t)
        (u t) (v t) (d t) m t)
    (hVertex : ∀ t, 0 < t → ∀ lam, 0 < lam →
      ∃ (E : ℝ → ℝ → MvPolynomial (Fin 4) ℝ →ₗ[ℝ] ℝ) (s : ℝ → ℝ → ℝ) (J : ℝ → ℝ → V),
        SchwingerSuppliedVertex metric gamma (f t) (P t) (Q t) (G t) m t lam alpha E s J
          (Λ t lam))
    (hIndep : ∀ t, 0 < t →
      LinearIndependent ℝ ![f t (G t), f t (schwingerPauliStructure (P t) (Q t) (G t))])
    (hForm : ∀ t, 0 < t → ∀ lam, 0 < lam → Λ t lam = F₁loop t lam • f t (G t) +
      (F₂ t lam / m) • f t (schwingerPauliStructure (P t) (Q t) (G t)))
    (hCharge : Tendsto (fun p : ℝ × ℝ => Fcharge p.1 p.2) ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 1)) :
    (∀ t, 0 < t → Tendsto (F₂ t) (𝓝[>] 0) (𝓝 (schwingerPauliTransferIntegral alpha m t))) ∧
      Tendsto (schwingerPauliTransferIntegral alpha m) (𝓝[>] 0)
        (𝓝 (alpha / (2 * Real.pi))) ∧
      Tendsto (fun p : ℝ × ℝ => F₂ p.1 p.2) ((𝓝[>] 0) ×ˢ (𝓝[>] 0))
        (𝓝 (alpha / (2 * Real.pi))) ∧
      Tendsto (fun p : ℝ × ℝ => (2 * (Fcharge p.1 p.2 + F₂ p.1 p.2) - 2) / 2)
        ((𝓝[>] 0) ×ˢ (𝓝[>] 0)) (𝓝 (alpha / (2 * Real.pi))) := by
  have hF : ∀ t, 0 < t → ∀ lam, 0 < lam → F₂ t lam = schwingerPauliRegIntegral alpha m t lam := by
    intro t ht lam hlam
    obtain ⟨E, s, J, hV⟩ := hVertex t ht lam hlam
    exact schwinger_supplied_vertex_pauli_form_factor metric gamma (f t) (P t) (Q t) (G t)
      (p t) (q t) (g t) (u t) (v t) (d t) m t lam alpha E s J (Λ t lam) (F₁loop t lam)
      (F₂ t lam) hm ht.le hlam (hKin t ht) hV (hIndep t ht) (hForm t ht lam hlam)
  have hRemove : ∀ t, 0 < t →
      Tendsto (F₂ t) (𝓝[>] 0) (𝓝 (schwingerPauliTransferIntegral alpha m t)) := by
    intro t ht
    refine (schwinger_pauli_reg_photon_mass_removal alpha m t hm ht.le).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam hlam
    exact (hF t ht lam hlam).symm
  have hIter : Tendsto (schwingerPauliTransferIntegral alpha m) (𝓝[>] 0)
      (𝓝 (alpha / (2 * Real.pi))) :=
    (schwinger_pauli_transfer_limit alpha m hm).mono_left
      (nhdsWithin_mono _ Ioi_subset_Ici_self)
  have hEv : ∀ᶠ p : ℝ × ℝ in (𝓝[>] 0) ×ˢ (𝓝[>] 0), 0 < p.1 ∧ 0 < p.2 :=
    Filter.Eventually.prod_mk
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))
      (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] (0 : ℝ))
  have hJoint : Tendsto (fun p : ℝ × ℝ => F₂ p.1 p.2) ((𝓝[>] 0) ×ˢ (𝓝[>] 0))
      (𝓝 (alpha / (2 * Real.pi))) := by
    refine ((schwinger_pauli_reg_joint_limit alpha m hm).mono_left
      (Filter.prod_mono (nhdsWithin_mono _ Ioi_subset_Ici_self) le_rfl)).congr' ?_
    filter_upwards [hEv] with p hp
    exact (hF p.1 hp.1 p.2 hp.2).symm
  refine ⟨hRemove, hIter, hJoint, ?_⟩
  have h := ((hCharge.add hJoint).const_mul 2).sub_const 2 |>.div_const 2
  convert h using 2
  ring

end Coelestis.QuantumFieldTheory
