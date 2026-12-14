import Physlib.SpaceAndTime.Space.Derivatives.Curl
import Physlib.SpaceAndTime.Space.Derivatives.Div

/-!
# RS-11 · Gauge-origin dependence of magnetic properties and gauge-including atomic orbitals (statement)

**Theory.** A charged particle in a uniform magnetic field `B` is described with a vector
potential `A` satisfying `∇ × A = B`, and `A` is fixed only up to a gradient. The usual choice is
`A_O(r) = ½ B × (r − O)`, which depends on an arbitrary *gauge origin* `O`. Moving the origin adds
a gradient, `A_{O'} = A_O + ∇χ` with `χ(r) = ½ (B × (O − O')) · r`, and a gradient in `A` is undone
by the phase change `ψ ↦ e^{iqχ/ħ} ψ` of the wavefunction, which leaves every probability density
and every eigenvalue unchanged. Exact magnetic properties are therefore independent of `O`. In a
fixed finite basis of ordinary atomic orbitals, the phase-changed functions generally need not stay
in the basis span, so approximate energies and magnetic properties can acquire artificial origin
dependence. London (1937) addressed this by attaching to each
atomic orbital `φ` centred at `R` the field-dependent phase `exp(i q (B × (R − O)) · r / (2ħ))`;
with these gauge-including (London) atomic orbitals, GIAOs, used for NMR shieldings by Ditchfield
(1974), the overlap and one-particle minimal-coupling Hamiltonian matrices in this setting are
independent of the gauge origin.

**Setting.** One spinless particle of mass `m` and charge `q` (an electron: `q = −e`; in atomic
units `q = −1`, `ħ = 1`) in physlib's Euclidean 3-space `Space` with its fixed coordinates.
Wavefunctions are functions `Space → ℂ`, operators act pointwise through physlib's coordinate
derivatives `∂[i]`, `∇` (gradient), `∇ ⨯` (curl) and `∇ ⬝` (divergence); no Hilbert space,
domain or self-adjointness is involved. `B` is a constant vector and `V : Space → ℝ` an arbitrary
scalar potential (for instance the nuclear attraction).

* `uniformFieldPotential B O = A_O`, `A_O(r) = ½ B × (r − O)`.
* `originShiftGauge B O O' = χ_{O→O'}`, `χ_{O→O'}(r) = ½ (B × (O − O')) · r`.
* `kineticMomentum ħ q A i ψ = π_i ψ = −iħ ∂_i ψ − q A_i ψ`.
* `magneticHamiltonian ħ q m A V ψ = H_A ψ = (1/2m) Σ_i π_i π_i ψ + V ψ`.
* `gaugePhase ħ q χ = e^{iqχ/ħ}`.
* `giao ħ q B O R φ = ω`, `ω(r) = e^{iqχ_{R→O}(r)/ħ} φ(r) = exp(i q (B × (R − O)) · r / (2ħ)) φ(r)`,
  the GIAO built on the orbital `φ` centred at `R` for the gauge origin `O`.
* `giaoOverlap`, `giaoHamiltonian`: the matrices `S_ab = ∫ conj(ω_a) ω_b dν` and
  `H_ab = ∫ conj(ω_a) (H_O ω_b) dν` of a finite family of GIAOs (orbitals `φ a` centred at `R a`),
  for any measure `ν` on space (Lebesgue measure in applications).

**Statements.**
* RS-11.1 `curl_uniformFieldPotential`: `∇ × A_O = B`.
* RS-11.2 `div_uniformFieldPotential`: `∇ · A_O = 0`.
* RS-11.3 `uniformFieldPotential_originShift`: `A_{O'} = A_O + ∇χ_{O→O'}`.
* RS-11.4 `kineticMomentum_gauge`: `π_{A+∇χ} (e^{iqχ/ħ} ψ) = e^{iqχ/ħ} π_A ψ` (any `A`,
  differentiable `χ` and `ψ`).
* RS-11.5 `magneticHamiltonian_gauge`: `H_{A+∇χ} (e^{iqχ/ħ} ψ) = e^{iqχ/ħ} H_A ψ` (differentiable `A`
  and `χ`, `C²` wavefunction `ψ`).
* RS-11.6 `norm_gaugePhase`: `|e^{iqχ/ħ}| = 1`.
* RS-11.7 `magneticHamiltonian_originShift`: `H_{O'} (e^{iqχ_{O→O'}/ħ} ψ) = e^{iqχ_{O→O'}/ħ} H_O ψ`.
* RS-11.8 `originShift_eigenstate`: an eigenfunction of `H_O` with eigenvalue `E` becomes, after
  the gauge factor, an eigenfunction of `H_{O'}` with the same `E` and the same density `|ψ|`.
* RS-11.9 `giao_originShift`: changing the origin multiplies every GIAO by the common factor
  `e^{iqχ_{O→O'}/ħ}`.
* RS-11.10 `kineticMomentum_giao`: `π_O ω = e^{iqχ_{R→O}/ħ} π_R φ` (momentum with the gauge origin
  at the orbital's centre).
* RS-11.11 `magneticHamiltonian_giao`: `H_O ω = e^{iqχ_{R→O}/ħ} H_R φ`.
* RS-11.12 `conj_giao_mul_giao`: `conj(ω₁) ω₂ = e^{iqχ_{R₂→R₁}/ħ} conj(φ₁) φ₂`, independent of `O`.
* RS-11.13 `conj_giao_mul_magneticHamiltonian_giao`:
  `conj(ω₁) (H_O ω₂) = e^{iqχ_{R₂→R₁}/ħ} conj(φ₁) (H_{R₂} φ₂)`, independent of `O`.
* RS-11.14 `giaoMatrices_originShift`: the GIAO overlap and Hamiltonian matrices are the same for
  all gauge origins.

**Hypotheses.** `ħ ≠ 0` wherever the phase is differentiated; differentiability (`C²` for the
Hamiltonian) of the wavefunctions and orbitals, and differentiability of `A` and `χ` in RS-11.5.
The Hamiltonian is applied pointwise, so no integrability is assumed; the matrices of RS-11.14
use Lean's Bochner integral (value `0` for a non-integrable integrand), and the equality holds
because the integrands agree at every point (RS-11.12, RS-11.13), integrable or not.

**On the finite-basis origin dependence.** RS-11.7–RS-11.8 give the exact (complete-basis)
origin independence. That a conventional finite basis gives origin-dependent results is the
statement that the span of fixed orbitals `φ_a` is not invariant under multiplication by
`e^{iqχ_{O→O'}/ħ}`; it is illustrated only by a two-dimensional toy example in the test file, not
proved for any molecular basis. RS-11.9 shows that the GIAO span is invariant, and RS-11.14 that
the resulting matrices, hence the Rayleigh–Ritz energies, do not depend on `O`.

**Not covered.** Shielding and magnetizability tensors as second derivatives of the energy
with respect to `B` and nuclear magnetic moments (no perturbation theory or coupled-perturbed
response is formalized here, cf. RS-04 for the electric case), many-electron systems and
two-electron integrals (an `N`-electron gauge factor is the product of one-electron factors, and
the Coulomb repulsion is gauge invariant, but neither is stated), spin and the Zeeman term,
non-uniform fields, other gauges, the self-adjointness and domain of `H_A`, the explicit
evaluation of GIAO integrals for Gaussian orbitals, and other origin-independent methods (IGLO,
CSGT).

This file is a statement only: the proofs are `sorry` and it is never part of the default build.
The proofs live in `Coelestis/Response/GaugeOrigin.lean` under the same names, and
`lake comparator` checks that they prove exactly these statements. Catalogue id RS-11
(propositions RS-11.1–RS-11.14).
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

/-! ### RS-11.1 – RS-11.3: the vector potential of a uniform field -/

/-- RS-11.1: `∇ × A_O = B` for every gauge origin `O`. -/
theorem curl_uniformFieldPotential (B : EuclideanSpace ℝ (Fin 3)) (O : Space) :
    ∇ ⨯ uniformFieldPotential B O = fun _ => B := by
  sorry

/-- RS-11.2: `∇ · A_O = 0` (the symmetric gauge is a Coulomb gauge) for every gauge origin. -/
theorem div_uniformFieldPotential (B : EuclideanSpace ℝ (Fin 3)) (O : Space) :
    ∇ ⬝ uniformFieldPotential B O = fun _ => 0 := by
  sorry

/-- RS-11.3: moving the gauge origin from `O` to `O'` adds a gradient,
`A_{O'} = A_O + ∇χ_{O→O'}` with `χ_{O→O'}(r) = ½ (B × (O − O')) · r`. -/
theorem uniformFieldPotential_originShift (B : EuclideanSpace ℝ (Fin 3)) (O O' : Space) :
    uniformFieldPotential B O' = uniformFieldPotential B O + ∇ (originShiftGauge B O O') := by
  sorry

/-! ### RS-11.4 – RS-11.6: gauge covariance of minimal coupling -/

/-- RS-11.4: the kinetic momentum is gauge covariant. For any vector potential `A` and any
differentiable gauge function `χ`, `π_{A+∇χ} (e^{iqχ/ħ} ψ) = e^{iqχ/ħ} π_A ψ` for every
differentiable wavefunction `ψ`. -/
theorem kineticMomentum_gauge {ħ : ℝ} (hħ : ħ ≠ 0) (q : ℝ)
    (A : Space → EuclideanSpace ℝ (Fin 3)) {χ : Space → ℝ} (hχ : Differentiable ℝ χ)
    {ψ : Space → ℂ} (hψ : Differentiable ℝ ψ) (i : Fin 3) :
    kineticMomentum ħ q (A + ∇ χ) i (fun r => gaugePhase ħ q χ r * ψ r) =
      fun r => gaugePhase ħ q χ r * kineticMomentum ħ q A i ψ r := by
  sorry

/-- RS-11.5: the gauge factor intertwines the Hamiltonians,
`H_{A+∇χ} (e^{iqχ/ħ} ψ) = e^{iqχ/ħ} H_A ψ`, for a differentiable `A`, a differentiable `χ` and a
`C²` wavefunction `ψ`. -/
theorem magneticHamiltonian_gauge {ħ : ℝ} (hħ : ħ ≠ 0) (q m : ℝ)
    {A : Space → EuclideanSpace ℝ (Fin 3)} (hA : Differentiable ℝ A) (V : Space → ℝ)
    {χ : Space → ℝ} (hχ : Differentiable ℝ χ) {ψ : Space → ℂ} (hψ : ContDiff ℝ 2 ψ) :
    magneticHamiltonian ħ q m (A + ∇ χ) V (fun r => gaugePhase ħ q χ r * ψ r) =
      fun r => gaugePhase ħ q χ r * magneticHamiltonian ħ q m A V ψ r := by
  sorry

/-- RS-11.6: the gauge factor has modulus one, so it changes no probability density. -/
theorem norm_gaugePhase (ħ q : ℝ) (χ : Space → ℝ) (r : Space) :
    ‖gaugePhase ħ q χ r‖ = 1 := by
  sorry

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
  sorry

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
  sorry

/-! ### RS-11.9 – RS-11.14: gauge-including atomic orbitals -/

/-- RS-11.9: a change of gauge origin `O → O'` multiplies every GIAO, whatever its centre `R`, by
the same gauge factor `e^{iqχ_{O→O'}/ħ}`: the GIAO basis transforms like an exact wavefunction. -/
theorem giao_originShift (ħ q : ℝ) (B : EuclideanSpace ℝ (Fin 3)) (O O' R : Space)
    (φ : Space → ℂ) :
    giao ħ q B O' R φ =
      fun r => gaugePhase ħ q (originShiftGauge B O O') r * giao ħ q B O R φ r := by
  sorry

/-- RS-11.10: the kinetic momentum with gauge origin `O` acts on a GIAO centred at `R` as the
London phase times the kinetic momentum with the gauge origin at the orbital's own centre `R`. -/
theorem kineticMomentum_giao {ħ : ℝ} (hħ : ħ ≠ 0) (q : ℝ) (B : EuclideanSpace ℝ (Fin 3))
    (O R : Space) {φ : Space → ℂ} (hφ : Differentiable ℝ φ) (i : Fin 3) :
    kineticMomentum ħ q (uniformFieldPotential B O) i (giao ħ q B O R φ) =
      fun r => gaugePhase ħ q (originShiftGauge B R O) r *
        kineticMomentum ħ q (uniformFieldPotential B R) i φ r := by
  sorry

/-- RS-11.11: likewise `H_O ω = e^{iqχ_{R→O}/ħ} H_R φ` for a GIAO `ω` built on a `C²` orbital `φ`
centred at `R`. -/
theorem magneticHamiltonian_giao {ħ : ℝ} (hħ : ħ ≠ 0) (q m : ℝ) (B : EuclideanSpace ℝ (Fin 3))
    (V : Space → ℝ) (O R : Space) {φ : Space → ℂ} (hφ : ContDiff ℝ 2 φ) :
    magneticHamiltonian ħ q m (uniformFieldPotential B O) V (giao ħ q B O R φ) =
      fun r => gaugePhase ħ q (originShiftGauge B R O) r *
        magneticHamiltonian ħ q m (uniformFieldPotential B R) V φ r := by
  sorry

/-- RS-11.12: in the overlap density of two GIAOs the gauge origin cancels:
`conj(ω₁(r)) ω₂(r) = e^{iqχ_{R₂→R₁}(r)/ħ} conj(φ₁(r)) φ₂(r)`, a phase that depends only on the
centres, through `B × (R₂ − R₁)`. -/
theorem conj_giao_mul_giao (ħ q : ℝ) (B : EuclideanSpace ℝ (Fin 3)) (O R₁ R₂ : Space)
    (φ₁ φ₂ : Space → ℂ) (r : Space) :
    conj (giao ħ q B O R₁ φ₁ r) * giao ħ q B O R₂ φ₂ r =
      gaugePhase ħ q (originShiftGauge B R₂ R₁) r * (conj (φ₁ r) * φ₂ r) := by
  sorry

/-- RS-11.13: the integrand of a one-particle Hamiltonian matrix element between GIAOs does not
depend on the gauge origin: `conj(ω₁) (H_O ω₂) = e^{iqχ_{R₂→R₁}/ħ} conj(φ₁) (H_{R₂} φ₂)`. -/
theorem conj_giao_mul_magneticHamiltonian_giao {ħ : ℝ} (hħ : ħ ≠ 0) (q m : ℝ)
    (B : EuclideanSpace ℝ (Fin 3)) (V : Space → ℝ) (O R₁ R₂ : Space) (φ₁ : Space → ℂ)
    {φ₂ : Space → ℂ} (hφ₂ : ContDiff ℝ 2 φ₂) (r : Space) :
    conj (giao ħ q B O R₁ φ₁ r) *
        magneticHamiltonian ħ q m (uniformFieldPotential B O) V (giao ħ q B O R₂ φ₂) r =
      gaugePhase ħ q (originShiftGauge B R₂ R₁) r *
        (conj (φ₁ r) * magneticHamiltonian ħ q m (uniformFieldPotential B R₂) V φ₂ r) := by
  sorry

/-- RS-11.14: the GIAO overlap and one-particle Hamiltonian matrices are the same for every gauge
origin (for `C²` orbitals and any measure on space), so every quantity computed from them, such as
the finite-basis variational (Rayleigh–Ritz) energies, is gauge-origin independent. -/
theorem giaoMatrices_originShift {n : Type*} {ħ : ℝ} (hħ : ħ ≠ 0) (q m : ℝ)
    (B : EuclideanSpace ℝ (Fin 3)) (V : Space → ℝ) (R : n → Space) {φ : n → Space → ℂ}
    (hφ : ∀ a, ContDiff ℝ 2 (φ a)) (ν : Measure Space) (O O' : Space) :
    giaoOverlap ħ q B O' R φ ν = giaoOverlap ħ q B O R φ ν ∧
    giaoHamiltonian ħ q m B V O' R φ ν = giaoHamiltonian ħ q m B V O R φ ν := by
  sorry

end Coelestis.Response
