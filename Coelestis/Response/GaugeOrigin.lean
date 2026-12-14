import Physlib.SpaceAndTime.Space.Derivatives.Curl
import Physlib.SpaceAndTime.Space.Derivatives.Div

/-!
# RS-11 · Gauge-origin dependence of magnetic properties and gauge-including atomic orbitals (proof)

Proofs of the statements in `CoelestisStatements/Response/GaugeOrigin.lean`, under the same names;
definitions, the setting and what is not covered are documented there. Definitions reused:
physlib's `Space`, coordinate derivative `Space.deriv` (`∂[i]`), `Space.grad`, `Space.curl`,
`Space.div` and the lemma `Space.deriv_differentiable`; Mathlib's cross product `⨯₃`
(`cross_apply`) and complex exponential.

**Proof sketch.**
1. Every component of `A_O` and the gauge function `χ_{O→O'}` are affine in the coordinates,
   `c + Σ_k a_k r_k`, whose coordinate derivatives are the constants `a_j` (via physlib's
   `deriv_inner_right`). Curl, divergence and gradient then reduce to identities among the
   components of `B × ·`, closed by `ring` (RS-11.1 – RS-11.3).
2. The product and chain rules give `∂_i (e^{iqχ/ħ} ψ) = e^{iqχ/ħ} ((iq/ħ) ∂_iχ ψ + ∂_iψ)`; the
   term `−iħ (iq/ħ) ∂_iχ = q ∂_iχ` cancels the extra `−q ∂_iχ` of `A + ∇χ` (RS-11.4). Applying
   RS-11.4 twice, the second time to the differentiable function `π_i ψ` (here `ψ` is `C²` and `A`
   differentiable), gives RS-11.5; `|exp(i x)| = 1` for real `x` gives RS-11.6.
3. RS-11.7 is RS-11.5 with RS-11.3; RS-11.8 follows.
4. The gauge functions are additive, `χ_{R→O'} = χ_{R→O} + χ_{O→O'}` and `χ_{O'→O} = −χ_{O→O'}`,
   and the phases multiply, which gives RS-11.9 and RS-11.12; RS-11.10 – RS-11.11 are RS-11.4 /
   RS-11.7 with origin `R`; RS-11.13 combines RS-11.11 and RS-11.12; RS-11.14 integrates the
   pointwise identities, whose right-hand sides do not mention `O`.

Catalogue id RS-11 (propositions RS-11.1 – RS-11.14).
-/

namespace Coelestis.Response

open Space Matrix MeasureTheory ComplexConjugate

/-- The vector potential `A_O(r) = ½ B × (r − O)` of a uniform magnetic field `B` in the
symmetric (Coulomb) gauge with gauge origin `O`. Points `r`, `O` are points of physlib's `Space`
(Euclidean 3-space with physlib's coordinates); `B` is a constant vector. -/
noncomputable def uniformFieldPotential (B : EuclideanSpace ℝ (Fin 3)) (O : Space) :
    Space → EuclideanSpace ℝ (Fin 3) :=
  fun r => (1 / 2 : ℝ) • WithLp.toLp 2 (B.ofLp ⨯₃ (r - O).val)

/-- The gauge function relating the gauge origins `O` and `O'`,
`χ_{O→O'}(r) = ½ (B × (O − O')) · r`; RS-11.3 shows `A_{O'} = A_O + ∇χ_{O→O'}`. -/
noncomputable def originShiftGauge (B : EuclideanSpace ℝ (Fin 3)) (O O' : Space) : Space → ℝ :=
  fun r => (1 / 2 : ℝ) * ((B.ofLp ⨯₃ (O - O').val) ⬝ᵥ r.val)

/-- The `i`-th component of the kinetic momentum `π = p − qA = −iħ∇ − qA` of a particle of
charge `q` (for an electron `q = −e`) acting on a wavefunction `ψ : Space → ℂ`:
`(π_i ψ)(r) = −iħ ∂_i ψ(r) − q A_i(r) ψ(r)`, with physlib's coordinate derivative `∂[i]`. -/
noncomputable def kineticMomentum (ħ q : ℝ) (A : Space → EuclideanSpace ℝ (Fin 3)) (i : Fin 3)
    (ψ : Space → ℂ) : Space → ℂ :=
  fun r => -Complex.I * ħ * ∂[i] ψ r - q * A r i * ψ r

/-- The minimal-coupling Hamiltonian of one spinless particle of mass `m` and charge `q` in the
vector potential `A` and the scalar potential `V` (for example the nuclear attraction),
`H_A ψ = (1/2m) Σ_i π_i (π_i ψ) + V ψ`, acting pointwise on a wavefunction. -/
noncomputable def magneticHamiltonian (ħ q m : ℝ) (A : Space → EuclideanSpace ℝ (Fin 3))
    (V : Space → ℝ) (ψ : Space → ℂ) : Space → ℂ :=
  fun r => (1 / (2 * m) : ℂ) * ∑ i, kineticMomentum ħ q A i (kineticMomentum ħ q A i ψ) r +
    V r * ψ r

/-- The gauge factor `exp(i q χ(r) / ħ)` of the gauge function `χ`. -/
noncomputable def gaugePhase (ħ q : ℝ) (χ : Space → ℝ) : Space → ℂ :=
  fun r => Complex.exp (Complex.I * (q * χ r / ħ))

/-- The gauge-including (London) atomic orbital built on the orbital `φ` centred at `R`, for the
gauge origin `O`: `ω(r) = exp(i q χ_{R→O}(r) / ħ) φ(r) = exp(i q (B × (R − O)) · r / (2ħ)) φ(r)`.
For an electron in atomic units (`q = −1`, `ħ = 1`) this is London's
`exp(−(i/2) (B × (R − O)) · r) φ(r)`. -/
noncomputable def giao (ħ q : ℝ) (B : EuclideanSpace ℝ (Fin 3)) (O R : Space) (φ : Space → ℂ) :
    Space → ℂ :=
  fun r => gaugePhase ħ q (originShiftGauge B R O) r * φ r

/-- The overlap matrix `S_ab = ∫ conj(ω_a) ω_b dν` of the GIAOs built on orbitals `φ a` centred at
`R a`, for the gauge origin `O` and a measure `ν` on space (Lebesgue measure in applications). -/
noncomputable def giaoOverlap {n : Type*} (ħ q : ℝ) (B : EuclideanSpace ℝ (Fin 3)) (O : Space)
    (R : n → Space) (φ : n → Space → ℂ) (ν : Measure Space) : Matrix n n ℂ :=
  fun a b => ∫ r, conj (giao ħ q B O (R a) (φ a) r) * giao ħ q B O (R b) (φ b) r ∂ν

/-- The one-particle Hamiltonian matrix `H_ab = ∫ conj(ω_a) (H_O ω_b) dν` in the GIAO basis, with
`H_O = magneticHamiltonian` for the potential `A_O` of the uniform field `B`. -/
noncomputable def giaoHamiltonian {n : Type*} (ħ q m : ℝ) (B : EuclideanSpace ℝ (Fin 3))
    (V : Space → ℝ) (O : Space) (R : n → Space) (φ : n → Space → ℂ) (ν : Measure Space) :
    Matrix n n ℂ :=
  fun a b => ∫ r, conj (giao ħ q B O (R a) (φ a) r) *
    magneticHamiltonian ħ q m (uniformFieldPotential B O) V (giao ħ q B O (R b) (φ b)) r ∂ν

/-! ### Calculus helpers -/

private lemma deriv_affine (c : ℝ) (a : Fin 3 → ℝ) (j : Fin 3) (r : Space) :
    ∂[j] (fun x : Space => c + ∑ k, a k * x k) r = a j := by
  rw [Space.deriv_eq]
  have : (fun x : Space => c + ∑ k, a k * x k) = fun x => c + inner ℝ (⟨a⟩ : Space) x := by
    funext x; simp [inner_eq_sum]
  rw [this]
  have h := deriv_inner_right (⟨a⟩ : Space) r j
  rw [Space.deriv_eq] at h
  rw [fderiv_const_add]; simpa using h

private lemma uniformFieldPotential_affine (B : EuclideanSpace ℝ (Fin 3)) (O : Space) (i : Fin 3) :
    (fun r => uniformFieldPotential B O r i) = fun r => (-(1/2 : ℝ) * (B.ofLp ⨯₃ O.val) i) +
      ∑ k, ((1/2 : ℝ) * (if k = i + 2 then B (i+1) else 0) -
        (1/2 : ℝ) * (if k = i + 1 then B (i+2) else 0)) * r k := by
  funext r
  fin_cases i <;> simp [uniformFieldPotential, cross_apply, Fin.sum_univ_three] <;> ring

private lemma originShiftGauge_affine (B : EuclideanSpace ℝ (Fin 3)) (O O' : Space) :
    originShiftGauge B O O' =
      fun x => 0 + ∑ k, ((1/2 : ℝ) * (B.ofLp ⨯₃ (O - O').val) k) * x k := by
  funext x; simp [originShiftGauge, dotProduct, Finset.mul_sum, mul_assoc]

private lemma differentiable_originShiftGauge (B : EuclideanSpace ℝ (Fin 3)) (O O' : Space) :
    Differentiable ℝ (originShiftGauge B O O') := by
  rw [originShiftGauge_affine]
  have : ∀ k : Fin 3, Differentiable ℝ (fun x : Space => x k) := fun k => by fun_prop
  fun_prop

private lemma differentiable_uniformFieldPotential (B : EuclideanSpace ℝ (Fin 3)) (O : Space) :
    Differentiable ℝ (uniformFieldPotential B O) := by
  unfold uniformFieldPotential
  have h : Differentiable ℝ (fun r : Space => (r - O).val) := by
    have : (fun r : Space => (r - O).val) = fun r => (basis.repr r).ofLp - O.val := by
      funext r; ext k; simp [sub_apply, basis_repr_apply]
    rw [this]; fun_prop
  have h2 : Differentiable ℝ (fun r : Space => B.ofLp ⨯₃ (r - O).val) :=
    ((LinearMap.toContinuousLinearMap (crossProduct B.ofLp)).differentiable).comp h
  have h3 : Differentiable ℝ (fun r : Space => WithLp.toLp 2 (B.ofLp ⨯₃ (r - O).val)) :=
    (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.differentiable.comp h2
  exact h3.const_smul (1 / 2 : ℝ)

private lemma hasFDerivAt_gaugePhase (ħ q : ℝ) {χ : Space → ℝ} (hχ : Differentiable ℝ χ) (r : Space) :
    HasFDerivAt (gaugePhase ħ q χ)
      (gaugePhase ħ q χ r • (Complex.I * (q / ħ : ℂ)) •
        (Complex.ofRealCLM.comp (fderiv ℝ χ r))) r := by
  have h1 : HasFDerivAt (fun r => Complex.I * (q * χ r / ħ))
      ((Complex.I * (q / ħ : ℂ)) • (Complex.ofRealCLM.comp (fderiv ℝ χ r))) r := by
    have := (Complex.ofRealCLM.hasFDerivAt.comp r (hχ r).hasFDerivAt)
    have := this.const_mul (Complex.I * (q / ħ : ℂ))
    convert this using 1
    funext x; simp; ring
  exact (Complex.hasStrictDerivAt_exp _).hasDerivAt.comp_hasFDerivAt r h1

private lemma deriv_gaugePhase_mul (ħ q : ℝ) {χ : Space → ℝ} (hχ : Differentiable ℝ χ)
    {ψ : Space → ℂ} (hψ : Differentiable ℝ ψ) (i : Fin 3) (r : Space) :
    ∂[i] (fun x => gaugePhase ħ q χ x * ψ x) r =
      gaugePhase ħ q χ r * (Complex.I * (q / ħ : ℂ) * ∂[i] χ r * ψ r + ∂[i] ψ r) := by
  rw [Space.deriv_eq, show (fun x => gaugePhase ħ q χ x * ψ x) = gaugePhase ħ q χ * ψ from rfl,
    ((hasFDerivAt_gaugePhase ħ q hχ r).mul (hψ r).hasFDerivAt).fderiv]
  simp [Space.deriv_eq]
  ring

private lemma differentiable_kineticMomentum (ħ q : ℝ) {A : Space → EuclideanSpace ℝ (Fin 3)}
    (hA : Differentiable ℝ A) {ψ : Space → ℂ} (hψ : ContDiff ℝ 2 ψ) (i : Fin 3) :
    Differentiable ℝ (kineticMomentum ħ q A i ψ) := by
  have h1 : Differentiable ℝ (∂[i] ψ) := deriv_differentiable hψ i
  have h2 : Differentiable ℝ (fun r => A r i) := by fun_prop
  have h3 : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  unfold kineticMomentum
  have h2' : Differentiable ℝ (fun r => ((A r i : ℝ) : ℂ)) :=
    Complex.ofRealCLM.differentiable.comp h2
  fun_prop

private lemma gaugePhase_mul (ħ q : ℝ) (χ₁ χ₂ : Space → ℝ) (r : Space) :
    gaugePhase ħ q χ₁ r * gaugePhase ħ q χ₂ r = gaugePhase ħ q (χ₁ + χ₂) r := by
  simp only [gaugePhase, ← Complex.exp_add, Pi.add_apply]
  congr 1; push_cast; ring

private lemma conj_gaugePhase (ħ q : ℝ) (χ : Space → ℝ) (r : Space) :
    conj (gaugePhase ħ q χ r) = gaugePhase ħ q (-χ) r := by
  simp only [gaugePhase, ← Complex.exp_conj, Pi.neg_apply]
  congr 1
  simp [map_div₀, Complex.conj_ofReal]
  ring

private lemma originShiftGauge_add (B : EuclideanSpace ℝ (Fin 3)) (O O' O'' : Space) :
    originShiftGauge B O O'' = originShiftGauge B O O' + originShiftGauge B O' O'' := by
  funext r
  simp only [originShiftGauge, Pi.add_apply]
  have : (O - O'').val = (O - O').val + (O' - O'').val := by
    funext k; simp [sub_apply]
  rw [this, map_add, add_dotProduct]; ring

private lemma originShiftGauge_neg (B : EuclideanSpace ℝ (Fin 3)) (O O' : Space) :
    -originShiftGauge B O O' = originShiftGauge B O' O := by
  funext r
  simp only [originShiftGauge, Pi.neg_apply]
  have : (O' - O).val = -(O - O').val := by
    funext k; simp [sub_apply]
  rw [this, map_neg, neg_dotProduct]; ring

/-! ### RS-11.1 – RS-11.3: the vector potential of a uniform field -/

/-- RS-11.1: `∇ × A_O = B` for every gauge origin `O`. -/
theorem curl_uniformFieldPotential (B : EuclideanSpace ℝ (Fin 3)) (O : Space) :
    ∇ ⨯ uniformFieldPotential B O = fun _ => B := by
  funext r
  ext i
  simp only [curl, uniformFieldPotential_affine, deriv_affine]
  fin_cases i <;> simp <;> ring

/-- RS-11.2: `∇ · A_O = 0` (the symmetric gauge is a Coulomb gauge) for every gauge origin. -/
theorem div_uniformFieldPotential (B : EuclideanSpace ℝ (Fin 3)) (O : Space) :
    ∇ ⬝ uniformFieldPotential B O = fun _ => 0 := by
  funext r
  simp only [Space.div, uniformFieldPotential_affine, deriv_affine]
  simp

/-- RS-11.3: moving the gauge origin from `O` to `O'` adds a gradient,
`A_{O'} = A_O + ∇χ_{O→O'}` with `χ_{O→O'}(r) = ½ (B × (O − O')) · r`. -/
theorem uniformFieldPotential_originShift (B : EuclideanSpace ℝ (Fin 3)) (O O' : Space) :
    uniformFieldPotential B O' = uniformFieldPotential B O + ∇ (originShiftGauge B O O') := by
  funext r
  ext i
  simp only [Pi.add_apply, PiLp.add_apply, grad, originShiftGauge_affine, deriv_affine]
  fin_cases i <;> simp [uniformFieldPotential, cross_apply] <;> ring

/-! ### RS-11.4 – RS-11.6: gauge covariance of minimal coupling -/

/-- RS-11.4: the kinetic momentum is gauge covariant. For any vector potential `A` and any
differentiable gauge function `χ`, `π_{A+∇χ} (e^{iqχ/ħ} ψ) = e^{iqχ/ħ} π_A ψ` for every
differentiable wavefunction `ψ`. -/
theorem kineticMomentum_gauge {ħ : ℝ} (hħ : ħ ≠ 0) (q : ℝ)
    (A : Space → EuclideanSpace ℝ (Fin 3)) {χ : Space → ℝ} (hχ : Differentiable ℝ χ)
    {ψ : Space → ℂ} (hψ : Differentiable ℝ ψ) (i : Fin 3) :
    kineticMomentum ħ q (A + ∇ χ) i (fun r => gaugePhase ħ q χ r * ψ r) =
      fun r => gaugePhase ħ q χ r * kineticMomentum ħ q A i ψ r := by
  funext r
  simp only [kineticMomentum, deriv_gaugePhase_mul ħ q hχ hψ, Pi.add_apply, PiLp.add_apply, grad]
  have hħ' : (ħ : ℂ) ≠ 0 := by exact_mod_cast hħ
  field_simp
  push_cast
  ring_nf
  simp [Complex.I_sq]

/-- RS-11.5: the gauge factor intertwines the Hamiltonians,
`H_{A+∇χ} (e^{iqχ/ħ} ψ) = e^{iqχ/ħ} H_A ψ`, for a differentiable `A`, a differentiable `χ` and a
`C²` wavefunction `ψ`. -/
theorem magneticHamiltonian_gauge {ħ : ℝ} (hħ : ħ ≠ 0) (q m : ℝ)
    {A : Space → EuclideanSpace ℝ (Fin 3)} (hA : Differentiable ℝ A) (V : Space → ℝ)
    {χ : Space → ℝ} (hχ : Differentiable ℝ χ) {ψ : Space → ℂ} (hψ : ContDiff ℝ 2 ψ) :
    magneticHamiltonian ħ q m (A + ∇ χ) V (fun r => gaugePhase ħ q χ r * ψ r) =
      fun r => gaugePhase ħ q χ r * magneticHamiltonian ħ q m A V ψ r := by
  funext r
  have h3 : Differentiable ℝ ψ := hψ.differentiable (by norm_num)
  simp only [magneticHamiltonian, kineticMomentum_gauge hħ q A hχ h3,
    kineticMomentum_gauge hħ q A hχ (differentiable_kineticMomentum ħ q hA hψ _)]
  rw [mul_add, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · ring

/-- RS-11.6: the gauge factor has modulus one, so it changes no probability density. -/
theorem norm_gaugePhase (ħ q : ℝ) (χ : Space → ℝ) (r : Space) :
    ‖gaugePhase ħ q χ r‖ = 1 := by
  rw [gaugePhase, show Complex.I * ((q : ℂ) * (χ r : ℂ) / (ħ : ℂ)) =
      ((q * χ r / ħ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-! ### RS-11.7 – RS-11.8: exact results do not depend on the gauge origin -/

/-- RS-11.7: for a uniform field, the Hamiltonians with gauge origins `O` and `O'` are unitarily
equivalent through the gauge factor of `χ_{O→O'}`:
`H_{O'} (e^{iqχ/ħ} ψ) = e^{iqχ/ħ} H_O ψ` for every `C²` wavefunction `ψ`. -/
theorem magneticHamiltonian_originShift {ħ : ℝ} (hħ : ħ ≠ 0) (q m : ℝ)
    (B : EuclideanSpace ℝ (Fin 3)) (V : Space → ℝ) (O O' : Space) {ψ : Space → ℂ}
    (hψ : ContDiff ℝ 2 ψ) :
    magneticHamiltonian ħ q m (uniformFieldPotential B O') V
        (fun r => gaugePhase ħ q (originShiftGauge B O O') r * ψ r) =
      fun r => gaugePhase ħ q (originShiftGauge B O O') r *
        magneticHamiltonian ħ q m (uniformFieldPotential B O) V ψ r := by
  rw [uniformFieldPotential_originShift B O O']
  exact magneticHamiltonian_gauge hħ q m (differentiable_uniformFieldPotential B O) V
    (differentiable_originShiftGauge B O O') hψ

/-- RS-11.8: exact eigenstates do not depend on the gauge origin. If `H_O ψ = E ψ` for a `C²`
wavefunction `ψ`, then `e^{iqχ_{O→O'}/ħ} ψ` is an eigenfunction of `H_{O'}` with the same
eigenvalue `E`, and it has the same probability density `|ψ(r)|` at every point. -/
theorem originShift_eigenstate {ħ : ℝ} (hħ : ħ ≠ 0) (q m : ℝ)
    (B : EuclideanSpace ℝ (Fin 3)) (V : Space → ℝ) (O O' : Space) {ψ : Space → ℂ}
    (hψ : ContDiff ℝ 2 ψ) (E : ℂ)
    (hEig : magneticHamiltonian ħ q m (uniformFieldPotential B O) V ψ = fun r => E * ψ r) :
    magneticHamiltonian ħ q m (uniformFieldPotential B O') V
        (fun r => gaugePhase ħ q (originShiftGauge B O O') r * ψ r) =
      (fun r => E * (gaugePhase ħ q (originShiftGauge B O O') r * ψ r)) ∧
    ∀ r, ‖gaugePhase ħ q (originShiftGauge B O O') r * ψ r‖ = ‖ψ r‖ := by
  refine ⟨?_, fun r => by rw [norm_mul, norm_gaugePhase, one_mul]⟩
  rw [magneticHamiltonian_originShift hħ q m B V O O' hψ, hEig]
  funext r; ring

/-! ### RS-11.9 – RS-11.14: gauge-including atomic orbitals -/

/-- RS-11.9: a change of gauge origin `O → O'` multiplies every GIAO, whatever its centre `R`, by
the same gauge factor `e^{iqχ_{O→O'}/ħ}`: the GIAO basis transforms like an exact wavefunction. -/
theorem giao_originShift (ħ q : ℝ) (B : EuclideanSpace ℝ (Fin 3)) (O O' R : Space)
    (φ : Space → ℂ) :
    giao ħ q B O' R φ =
      fun r => gaugePhase ħ q (originShiftGauge B O O') r * giao ħ q B O R φ r := by
  funext r
  simp only [giao, ← mul_assoc, gaugePhase_mul]
  rw [originShiftGauge_add B R O O', add_comm]

/-- RS-11.10: the kinetic momentum with gauge origin `O` acts on a GIAO centred at `R` as the
London phase times the kinetic momentum with the gauge origin at the orbital's own centre `R`. -/
theorem kineticMomentum_giao {ħ : ℝ} (hħ : ħ ≠ 0) (q : ℝ) (B : EuclideanSpace ℝ (Fin 3))
    (O R : Space) {φ : Space → ℂ} (hφ : Differentiable ℝ φ) (i : Fin 3) :
    kineticMomentum ħ q (uniformFieldPotential B O) i (giao ħ q B O R φ) =
      fun r => gaugePhase ħ q (originShiftGauge B R O) r *
        kineticMomentum ħ q (uniformFieldPotential B R) i φ r := by
  rw [uniformFieldPotential_originShift B R O]
  exact kineticMomentum_gauge hħ q _ (differentiable_originShiftGauge B R O) hφ i

/-- RS-11.11: likewise `H_O ω = e^{iqχ_{R→O}/ħ} H_R φ` for a GIAO `ω` built on a `C²` orbital `φ`
centred at `R`. -/
theorem magneticHamiltonian_giao {ħ : ℝ} (hħ : ħ ≠ 0) (q m : ℝ) (B : EuclideanSpace ℝ (Fin 3))
    (V : Space → ℝ) (O R : Space) {φ : Space → ℂ} (hφ : ContDiff ℝ 2 φ) :
    magneticHamiltonian ħ q m (uniformFieldPotential B O) V (giao ħ q B O R φ) =
      fun r => gaugePhase ħ q (originShiftGauge B R O) r *
        magneticHamiltonian ħ q m (uniformFieldPotential B R) V φ r := by
  exact magneticHamiltonian_originShift hħ q m B V R O hφ

/-- RS-11.12: in the overlap density of two GIAOs the gauge origin cancels:
`conj(ω₁(r)) ω₂(r) = e^{iqχ_{R₂→R₁}(r)/ħ} conj(φ₁(r)) φ₂(r)`, a phase that depends only on the
centres, through `B × (R₂ − R₁)`. -/
theorem conj_giao_mul_giao (ħ q : ℝ) (B : EuclideanSpace ℝ (Fin 3)) (O R₁ R₂ : Space)
    (φ₁ φ₂ : Space → ℂ) (r : Space) :
    conj (giao ħ q B O R₁ φ₁ r) * giao ħ q B O R₂ φ₂ r =
      gaugePhase ħ q (originShiftGauge B R₂ R₁) r * (conj (φ₁ r) * φ₂ r) := by
  simp only [giao, map_mul, conj_gaugePhase]
  rw [show gaugePhase ħ q (originShiftGauge B R₂ R₁) r =
      gaugePhase ħ q (-originShiftGauge B R₁ O) r * gaugePhase ħ q (originShiftGauge B R₂ O) r by
    rw [gaugePhase_mul, originShiftGauge_neg, add_comm, ← originShiftGauge_add]]
  ring

/-- RS-11.13: the integrand of a one-particle Hamiltonian matrix element between GIAOs does not
depend on the gauge origin: `conj(ω₁) (H_O ω₂) = e^{iqχ_{R₂→R₁}/ħ} conj(φ₁) (H_{R₂} φ₂)`. -/
theorem conj_giao_mul_magneticHamiltonian_giao {ħ : ℝ} (hħ : ħ ≠ 0) (q m : ℝ)
    (B : EuclideanSpace ℝ (Fin 3)) (V : Space → ℝ) (O R₁ R₂ : Space) (φ₁ : Space → ℂ)
    {φ₂ : Space → ℂ} (hφ₂ : ContDiff ℝ 2 φ₂) (r : Space) :
    conj (giao ħ q B O R₁ φ₁ r) *
        magneticHamiltonian ħ q m (uniformFieldPotential B O) V (giao ħ q B O R₂ φ₂) r =
      gaugePhase ħ q (originShiftGauge B R₂ R₁) r *
        (conj (φ₁ r) * magneticHamiltonian ħ q m (uniformFieldPotential B R₂) V φ₂ r) := by
  rw [magneticHamiltonian_giao hħ q m B V O R₂ hφ₂]
  have h := conj_giao_mul_giao ħ q B O R₁ R₂ φ₁
    (magneticHamiltonian ħ q m (uniformFieldPotential B R₂) V φ₂) r
  simpa only [giao] using h

/-- RS-11.14: the GIAO overlap and one-particle Hamiltonian matrices are the same for every gauge
origin (for `C²` orbitals and any measure on space), so every quantity computed from them, such as
the finite-basis variational (Rayleigh–Ritz) energies, is gauge-origin independent. -/
theorem giaoMatrices_originShift {n : Type*} {ħ : ℝ} (hħ : ħ ≠ 0) (q m : ℝ)
    (B : EuclideanSpace ℝ (Fin 3)) (V : Space → ℝ) (R : n → Space) {φ : n → Space → ℂ}
    (hφ : ∀ a, ContDiff ℝ 2 (φ a)) (ν : Measure Space) (O O' : Space) :
    giaoOverlap ħ q B O' R φ ν = giaoOverlap ħ q B O R φ ν ∧
    giaoHamiltonian ħ q m B V O' R φ ν = giaoHamiltonian ħ q m B V O R φ ν := by
  constructor
  · ext a b
    simp only [giaoOverlap, conj_giao_mul_giao]
  · ext a b
    simp only [giaoHamiltonian,
      conj_giao_mul_magneticHamiltonian_giao hħ q m B V _ _ _ _ (hφ b)]

end Coelestis.Response
