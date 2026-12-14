import Coelestis.Nonequilibrium.FokkerPlanck
import Coelestis.Nonequilibrium.OrnsteinUhlenbeck

/-!
# MD-06 · The Gibbs density is stationary for the Kramers operator (proof)

Proofs of the statements in `CoelestisStatements/ClassicalDynamics/Langevin.lean`, under the same
names. Catalogue id MD-06.

**Proof sketch.** Write `ρ = exp(−βH)` with `H = p²/(2m) + U(q)`.
The result proves pointwise annihilation by the formal forward operator for an unnormalized density.
The usual physical parameter conditions `m > 0`, `β > 0` and `γ ≥ 0`, finite normalization, and
well-posedness of the SDE are not conclusions of these Lean declarations.
* *Liouville part.* For `F = f ∘ H`, the chain rule gives `∂_q F = f'(H) U'(q)` and
  `∂_p F = f'(H) p/m`, so `−(p/m) ∂_q F + U' ∂_p F = f'(H)(−(p/m) U' + U' p/m) = 0`.
* *Friction-plus-noise part.* For `φ(p) = c · exp(−βp²/(2m))` (with `c = exp(−βU(q))` fixed),
  `φ' = −(β/m) p φ`, hence `(p φ)' = φ − (β/m) p² φ` and `φ'' = (−β/m + β²p²/m²) φ`. Then
  `γ (p φ)' + γ m β⁻¹ φ'' = γ φ (1 − βp²/m − 1 + βp²/m) = 0`.
* The Gibbs density is `gibbsDensity β U q · exp(−βp²/(2m))` (NE-03's `gibbsDensity`), so the two
  parts vanish separately.
* The normalized momentum factor is NE-07's `ouStationaryDensity γ (γ m β⁻¹)`; equipartition then
  follows from `ouStationaryDensity_variance`.
* On `ℝⁿ` each coordinate term of the sum vanishes by the same algebra, with Fréchet derivatives
  of `‖p‖²` (`2⟪p, ·⟫`) and of the coordinate projections.
-/

namespace Coelestis.ClassicalDynamics

open Real Coelestis.Nonequilibrium

/-- The Hamiltonian `H(q, p) = p²/(2m) + U(q)` of one particle of mass `m` in the potential `U`. -/
noncomputable def langevinHamiltonian (m : ℝ) (U : ℝ → ℝ) (q p : ℝ) : ℝ :=
  p ^ 2 / (2 * m) + U q

/-- The Gibbs (canonical) phase-space density `exp(−β H(q, p))`, unnormalized. -/
noncomputable def langevinGibbs (m β : ℝ) (U : ℝ → ℝ) (q p : ℝ) : ℝ :=
  Real.exp (-β * langevinHamiltonian m U q p)

/-- The Liouville (Hamiltonian transport) part of the Kramers operator,
`−(p/m) ∂_q ρ + U'(q) ∂_p ρ`. Partial derivatives are one-variable `deriv`s of the slices. -/
noncomputable def liouvilleOp (m : ℝ) (U : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) (q p : ℝ) : ℝ :=
  -(p / m) * deriv (fun q' => ρ q' p) q + deriv U q * deriv (fun p' => ρ q p') p

/-- The friction-plus-noise (Ornstein–Uhlenbeck in momentum) part of the Kramers operator,
`γ ∂_p (p ρ) + γ m β⁻¹ ∂_p² ρ`, with `β⁻¹ = k_B T`. -/
noncomputable def frictionNoiseOp (m γ β : ℝ) (ρ : ℝ → ℝ → ℝ) (q p : ℝ) : ℝ :=
  γ * deriv (fun p' => p' * ρ q p') p + γ * m * β⁻¹ * deriv (deriv (fun p' => ρ q p')) p

/-- The Kramers–Fokker–Planck operator of underdamped Langevin dynamics
`dq = (p/m) dt`, `dp = −U'(q) dt − γ p dt + √(2 γ m k_B T) dW`:
`L*ρ = −(p/m) ∂_q ρ + U'(q) ∂_p ρ + γ ∂_p (p ρ) + γ m k_B T ∂_p² ρ`, with `k_B T = β⁻¹`. -/
noncomputable def kramersOp (m γ β : ℝ) (U : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) (q p : ℝ) : ℝ :=
  -(p / m) * deriv (fun q' => ρ q' p) q + deriv U q * deriv (fun p' => ρ q p') p +
    γ * deriv (fun p' => p' * ρ q p') p + γ * m * β⁻¹ * deriv (deriv (fun p' => ρ q p')) p

/-- The Kramers operator is the Liouville part plus the friction-plus-noise part. -/
theorem kramersOp_eq_add (m γ β : ℝ) (U : ℝ → ℝ) (ρ : ℝ → ℝ → ℝ) (q p : ℝ) :
    kramersOp m γ β U ρ q p = liouvilleOp m U ρ q p + frictionNoiseOp m γ β ρ q p := by
  unfold kramersOp liouvilleOp frictionNoiseOp
  ring

/-- **Liouville part annihilates functions of `H`.** For a differentiable potential, `m ≠ 0`, and
any differentiable `f`, the Liouville part of the Kramers operator vanishes on `f ∘ H`. -/
theorem liouvilleOp_comp_hamiltonian {m : ℝ} (hm : m ≠ 0) {U : ℝ → ℝ} (hU : Differentiable ℝ U)
    {f : ℝ → ℝ} (hf : Differentiable ℝ f) (q p : ℝ) :
    liouvilleOp m U (fun q' p' => f (langevinHamiltonian m U q' p')) q p = 0 := by
  unfold liouvilleOp langevinHamiltonian
  have hq : HasDerivAt (fun q' => f (p ^ 2 / (2 * m) + U q'))
      (deriv f (p ^ 2 / (2 * m) + U q) * deriv U q) q :=
    (hf _).hasDerivAt.comp q ((hU q).hasDerivAt.const_add _)
  have hp : HasDerivAt (fun p' => f (p' ^ 2 / (2 * m) + U q))
      (deriv f (p ^ 2 / (2 * m) + U q) * (↑2 * p ^ (2 - 1) / (2 * m))) p :=
    (hf _).hasDerivAt.comp p (((hasDerivAt_pow 2 p).div_const (2 * m)).add_const (U q))
  rw [hq.deriv, hp.deriv]
  field_simp
  ring

private lemma hasDerivAt_maxwell (m β c p : ℝ) :
    HasDerivAt (fun p' => c * Real.exp (-β * (p' ^ 2 / (2 * m))))
      (c * Real.exp (-β * (p ^ 2 / (2 * m))) * (-β * (2 * p / (2 * m)))) p := by
  have h : HasDerivAt (fun p' => -β * (p' ^ 2 / (2 * m))) (-β * (2 * p / (2 * m))) p := by
    have := ((hasDerivAt_pow 2 p).div_const (2 * m)).const_mul (-β)
    simpa using this
  have := h.exp.const_mul c
  convert this using 1
  ring

/-- **Friction plus noise annihilates the Maxwell factor.** For `m ≠ 0`, `β ≠ 0` and any `γ`, the
friction-plus-noise part `γ ∂_p (p ρ) + γ m β⁻¹ ∂_p² ρ` vanishes on every density of the form
`g(q) · exp(−β p²/(2m))`. The diffusion coefficient `γ m k_B T` is exactly the one that makes this
true (fluctuation–dissipation relation). -/
theorem frictionNoiseOp_maxwell {m β : ℝ} (hm : m ≠ 0) (hβ : β ≠ 0) (γ : ℝ) (g : ℝ → ℝ)
    (q p : ℝ) :
    frictionNoiseOp m γ β (fun q' p' => g q' * Real.exp (-β * (p' ^ 2 / (2 * m)))) q p = 0 := by
  unfold frictionNoiseOp
  set φ : ℝ → ℝ := fun p' => g q * Real.exp (-β * (p' ^ 2 / (2 * m))) with hφ
  have hd : deriv φ = fun p' => φ p' * (-β * (2 * p' / (2 * m))) :=
    funext fun p' => (hasDerivAt_maxwell m β (g q) p').deriv
  have hpφ : HasDerivAt (fun p' => p' * φ p') (1 * φ p + p * (φ p * (-β * (2 * p / (2 * m))))) p :=
    (hasDerivAt_id p).mul (hasDerivAt_maxwell m β (g q) p)
  have hφ2 : HasDerivAt (fun p' => φ p' * (-β * (2 * p' / (2 * m))))
      (φ p * (-β * (2 * p / (2 * m))) * (-β * (2 * p / (2 * m))) +
        φ p * (-β * (2 * 1 / (2 * m)))) p := by
    have hl : HasDerivAt (fun p' : ℝ => -β * (2 * p' / (2 * m))) (-β * (2 * 1 / (2 * m))) p :=
      (((hasDerivAt_id p).const_mul 2).div_const (2 * m)).const_mul (-β)
    exact (hasDerivAt_maxwell m β (g q) p).mul hl
  show γ * deriv (fun p' => p' * φ p') p + γ * m * β⁻¹ * deriv (deriv φ) p = 0
  rw [hpφ.deriv, hd, hφ2.deriv]
  field_simp
  ring

/-- The Gibbs density factorizes as NE-03's configurational Boltzmann factor `exp(−βU(q))` times
the Maxwell momentum factor `exp(−βp²/(2m))`. -/
theorem langevinGibbs_eq_mul (m β : ℝ) (U : ℝ → ℝ) (q p : ℝ) :
    langevinGibbs m β U q p = gibbsDensity β U q * Real.exp (-β * (p ^ 2 / (2 * m))) := by
  unfold langevinGibbs langevinHamiltonian gibbsDensity
  rw [← Real.exp_add]
  ring_nf

/-- **The Gibbs density is stationary for Langevin dynamics.** For a differentiable potential `U`,
`m ≠ 0` and `β ≠ 0`, and any friction `γ`, the Kramers–Fokker–Planck operator annihilates
`exp(−β (p²/(2m) + U(q)))` at every phase-space point. -/
theorem kramersOp_langevinGibbs_eq_zero {m β : ℝ} (hm : m ≠ 0) (hβ : β ≠ 0) (γ : ℝ)
    {U : ℝ → ℝ} (hU : Differentiable ℝ U) (q p : ℝ) :
    kramersOp m γ β U (langevinGibbs m β U) q p = 0 := by
  rw [kramersOp_eq_add]
  have h1 : liouvilleOp m U (langevinGibbs m β U) q p = 0 :=
    liouvilleOp_comp_hamiltonian hm hU (f := fun E => Real.exp (-β * E))
      (by fun_prop) q p
  have hfac : langevinGibbs m β U =
      fun q' p' => gibbsDensity β U q' * Real.exp (-β * (p' ^ 2 / (2 * m))) :=
    funext fun q' => funext fun p' => langevinGibbs_eq_mul m β U q' p'
  have h2 : frictionNoiseOp m γ β (langevinGibbs m β U) q p = 0 := by
    rw [hfac]
    exact frictionNoiseOp_maxwell hm hβ γ (gibbsDensity β U) q p
  rw [h1, h2, add_zero]

/-- **The momentum marginal is the Ornstein–Uhlenbeck stationary law.** For `γ, m, β > 0`, the
normalized Maxwell factor `exp(−βp²/(2m)) / √(2π m/β)` is NE-07's stationary
Ornstein–Uhlenbeck density with friction `γ` and diffusion coefficient `D = γ m β⁻¹`. -/
theorem maxwell_eq_ouStationaryDensity {γ m β : ℝ} (hγ : 0 < γ) (hm : 0 < m) (hβ : 0 < β)
    (p : ℝ) :
    Real.exp (-β * (p ^ 2 / (2 * m))) / Real.sqrt (2 * π * m / β) =
      ouStationaryDensity γ (γ * m * β⁻¹) p := by
  unfold ouStationaryDensity
  have hD : 2 * π * (γ * m * β⁻¹) / γ = 2 * π * m / β := by
    field_simp
  rw [hD]
  congr 2
  field_simp

/-- **Equipartition.** For `m, β > 0` the normalized Maxwell momentum density has second moment
`⟨p²⟩ = m β⁻¹ = m k_B T`, i.e. `⟨p²/(2m)⟩ = k_B T / 2`. -/
theorem maxwell_second_moment {m β : ℝ} (hm : 0 < m) (hβ : 0 < β) :
    ∫ p, p ^ 2 * (Real.exp (-β * (p ^ 2 / (2 * m))) / Real.sqrt (2 * π * m / β)) = m * β⁻¹ := by
  have h := ouStationaryDensity_variance (γ := 1) (D := 1 * m * β⁻¹) one_pos (by positivity)
  simp_rw [← maxwell_eq_ouStationaryDensity one_pos hm hβ] at h
  rw [h]
  ring

/-! ### `n` degrees of freedom -/

/-- The Hamiltonian `H(q, p) = ‖p‖²/(2m) + U(q)` on `ℝⁿ × ℝⁿ` (all masses equal to `m`). -/
noncomputable def langevinHamiltonianEuclid {n : ℕ} (m : ℝ) (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (q p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖p‖ ^ 2 / (2 * m) + U q

/-- The Gibbs phase-space density `exp(−β H(q, p))` on `ℝⁿ × ℝⁿ`, unnormalized. -/
noncomputable def langevinGibbsEuclid {n : ℕ} (m β : ℝ) (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (q p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (-β * langevinHamiltonianEuclid m U q p)

/-- The Kramers–Fokker–Planck operator on `ℝⁿ × ℝⁿ`,
`L*ρ = ∑ᵢ [−(pᵢ/m) ∂_{qᵢ} ρ + ∂ᵢU ∂_{pᵢ} ρ + γ ∂_{pᵢ}(pᵢ ρ) + γ m β⁻¹ ∂²_{pᵢ} ρ]`; the partial
derivatives are Fréchet derivatives of the `q`- and `p`-slices along the standard basis vectors
`eᵢ = EuclideanSpace.single i 1`. -/
noncomputable def kramersOpEuclid {n : ℕ} (m γ β : ℝ) (U : EuclideanSpace ℝ (Fin n) → ℝ)
    (ρ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ)
    (q p : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n,
    (-(p i / m) * fderiv ℝ (fun q' => ρ q' p) q (EuclideanSpace.single i 1) +
      fderiv ℝ U q (EuclideanSpace.single i 1) *
        fderiv ℝ (fun p' => ρ q p') p (EuclideanSpace.single i 1) +
      γ * fderiv ℝ (fun p' => p' i * ρ q p') p (EuclideanSpace.single i 1) +
      γ * m * β⁻¹ * fderiv ℝ (fun p' => fderiv ℝ (fun p'' => ρ q p'') p'
        (EuclideanSpace.single i 1)) p (EuclideanSpace.single i 1))

private lemma hasFDerivAt_maxwellEuclid {n : ℕ} (m β c : ℝ)
    (p : EuclideanSpace ℝ (Fin n)) :
    HasFDerivAt (fun p' : EuclideanSpace ℝ (Fin n) => Real.exp (-β * (‖p'‖ ^ 2 / (2 * m) + c)))
      (Real.exp (-β * (‖p‖ ^ 2 / (2 * m) + c)) •
        ((-β / (2 * m)) • (2 • innerSL ℝ p))) p := by
  have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin n) => ‖x‖ ^ 2) (2 • innerSL ℝ p) p :=
    (hasStrictFDerivAt_norm_sq p).hasFDerivAt
  have h := (((h0.const_mul (2 * m)⁻¹).add_const c).const_mul (-β)).exp
  convert h using 1
  · funext x
    rw [div_eq_inv_mul]
  · rw [div_eq_inv_mul]
    ext v
    simp only [smul_apply, smul_eq_mul]
    ring

/-- **The Gibbs density is stationary for Langevin dynamics on `ℝⁿ`.** For a differentiable
potential on `ℝⁿ`, `m ≠ 0`, `β ≠ 0` and any friction `γ`, the `n`-dimensional
Kramers–Fokker–Planck operator annihilates `exp(−β (‖p‖²/(2m) + U(q)))` at every phase-space
point. -/
theorem kramersOpEuclid_langevinGibbs_eq_zero {n : ℕ} {m β : ℝ} (hm : m ≠ 0) (hβ : β ≠ 0)
    (γ : ℝ) {U : EuclideanSpace ℝ (Fin n) → ℝ} (hU : Differentiable ℝ U)
    (q p : EuclideanSpace ℝ (Fin n)) :
    kramersOpEuclid m γ β U (langevinGibbsEuclid m β U) q p = 0 := by
  unfold kramersOpEuclid
  refine Finset.sum_eq_zero fun i _ => ?_
  set e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i 1 with he
  set φ : EuclideanSpace ℝ (Fin n) → ℝ := fun p' => langevinGibbsEuclid m β U q p' with hφ
  have hφd : ∀ p', HasFDerivAt φ (φ p' • ((-β / (2 * m)) • (2 • innerSL ℝ p'))) p' := by
    intro p'
    simpa [hφ, langevinGibbsEuclid, langevinHamiltonianEuclid] using
      hasFDerivAt_maxwellEuclid m β (U q) p'
  have hφe : ∀ p', fderiv ℝ φ p' e = φ p' * (-β / m * p' i) := by
    intro p'
    rw [(hφd p').fderiv]
    simp only [smul_apply, smul_eq_mul, he, innerSL_apply_apply,
      EuclideanSpace.inner_single_right, one_mul, nsmul_eq_mul, Nat.cast_ofNat, conj_trivial]
    field_simp
  have hproj : ∀ p', HasFDerivAt (fun p'' : EuclideanSpace ℝ (Fin n) => p'' i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) p' :=
    fun p' => (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ).hasFDerivAt
  have hq : HasFDerivAt (fun q' => langevinGibbsEuclid m β U q' p)
      (langevinGibbsEuclid m β U q p • (-β) • fderiv ℝ U q) q := by
    have h := (((hU q).hasFDerivAt.const_add (‖p‖ ^ 2 / (2 * m))).const_mul (-β)).exp
    exact h
  have hpφ : HasFDerivAt (fun p' => p' i * φ p')
      (p i • fderiv ℝ φ p + φ p • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) p :=
    (hproj p).mul (hφd p).differentiableAt.hasFDerivAt
  have hsec : (fun p' => fderiv ℝ (fun p'' => langevinGibbsEuclid m β U q p'') p' e) =
      fun p' => φ p' * (-β / m * p' i) := funext hφe
  have hsecd : HasFDerivAt (fun p' => φ p' * (-β / m * p' i))
      (φ p • ((-β / m) • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)) +
        (-β / m * p i) • fderiv ℝ φ p) p :=
    (hφd p).differentiableAt.hasFDerivAt.mul ((hproj p).const_mul (-β / m))
  have hφp : fderiv ℝ (fun p' => langevinGibbsEuclid m β U q p') p e =
      φ p * (-β / m * p i) := hφe p
  rw [hsec, hsecd.fderiv, hpφ.fderiv, hq.fderiv, hφp]
  simp only [add_apply, smul_apply, smul_eq_mul, he, EuclideanSpace.coe_proj,
    PiLp.single_apply, ite_true]
  simp only [hφ, langevinGibbsEuclid]
  field_simp
  ring

end Coelestis.ClassicalDynamics
