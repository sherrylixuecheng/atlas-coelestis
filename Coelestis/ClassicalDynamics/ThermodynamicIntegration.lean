import ChemPaperLib.StatisticalMechanics.BoltzmannGibbs
import Mathlib.Analysis.Convex.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# MD-12 · Thermodynamic integration on a finite state space

**Theory (Kirkwood 1935).** Let the energy of every microstate depend on a coupling parameter
`λ`. The Helmholtz free energy `F(λ) = -(1/β) log Σₓ exp(-β U_λ(x))` then changes with `λ` at the
rate of the canonical average of `∂U/∂λ`:

  `dF/dλ = ⟨∂U/∂λ⟩_λ`,

and integrating from `λ = 0` to `λ = 1` gives the thermodynamic integration formula
`F(1) - F(0) = ∫₀¹ ⟨∂U/∂λ⟩_λ dλ`. For the linear (alchemical) path
`U_λ = (1 - λ) U₀ + λ U₁` the integrand is `⟨U₁ - U₀⟩_λ`, its slope is
`-β Var_λ(U₁ - U₀) ≤ 0`, so `F` is concave in `λ`.

**Setting.** A nonempty finite set `X` of microstates (classical configurations or energy
levels counted with their degeneracy as separate states), a fixed inverse temperature `β > 0`,
and a real energy family `U : ℝ → X → ℝ`. Partition function, Boltzmann probabilities and free
energy are those of FormalChem (`ChemPaperLib.StatisticalMechanics.BoltzmannGibbs`: `Z`, `boltz`,
`freeEnergy`), applied to the energies `U λ`. The canonical average of an observable `A` is
`canonicalAvg β E A = Σₓ boltz β E x * A x`.

**Assumptions.** For the derivative formula: at the given `λ`, every `λ ↦ U λ x` has derivative
`dU λ x`. For the integrated formula: this holds at every `λ ∈ [0, 1]` (two-sided derivatives,
also at the endpoints) and every `λ ↦ dU λ x` is continuous on `[0, 1]` (a C¹ family).

**Not covered.** Continuous configuration spaces (Boltzmann integrals), quantum Hamiltonians
`H(λ)` (Hellmann–Feynman for `tr e^{-βH}`), endpoint singularities (soft-core potentials,
particle creation with `U → ∞`), and numerical quadrature error.

**Proof sketch.** `Z(λ)` is a finite sum of `exp(-β U_λ(x))`, with derivative
`Σₓ exp(-β U_λ(x)) (-β ∂U/∂λ)`; dividing by `Z` and by `-β` gives the average. The integrated
form is the fundamental theorem of calculus, the integrand being continuous on `[0, 1]`. On the
linear path, differentiating the Boltzmann weights gives `-β` times the variance.

Catalogue id MD-12 (propositions MD-12.1 to MD-12.5).
-/

namespace Coelestis.ClassicalDynamics

open ChemPaperLib.StatisticalMechanics.BoltzmannGibbs
open scoped BigOperators

variable {X : Type*} [Fintype X] [Nonempty X]

/-- Canonical average `⟨A⟩ = Σₓ p(x) A(x)` of an observable `A` in the Boltzmann distribution of
the energies `E` at inverse temperature `β`. -/
noncomputable def canonicalAvg (β : ℝ) (E A : X → ℝ) : ℝ := ∑ x, boltz β E x * A x

/-- Canonical variance `⟨(A - ⟨A⟩)²⟩` of an observable `A`. -/
noncomputable def canonicalVar (β : ℝ) (E A : X → ℝ) : ℝ :=
  ∑ x, boltz β E x * (A x - canonicalAvg β E A) ^ 2

/-- Linear interpolation `U_λ = (1 - λ) U₀ + λ U₁` between two energy functions. -/
def linearPath (U₀ U₁ : X → ℝ) (l : ℝ) : X → ℝ := fun x => (1 - l) * U₀ x + l * U₁ x

omit [Nonempty X] in
private theorem Z_hasDerivAt_param (β : ℝ) (U : ℝ → X → ℝ) (dU : X → ℝ) (l : ℝ)
    (hU : ∀ x, HasDerivAt (fun s => U s x) (dU x) l) :
    HasDerivAt (fun s => Z β (U s)) (∑ x, Real.exp (-(β * U l x)) * (-(β * dU x))) l :=
  HasDerivAt.fun_sum (u := Finset.univ) fun x _ => ((hU x).const_mul β).neg.exp

omit [Nonempty X] in
private theorem canonicalAvg_eq_div (β : ℝ) (E A : X → ℝ) :
    canonicalAvg β E A = (∑ x, Real.exp (-(β * E x)) * A x) / Z β E := by
  unfold canonicalAvg boltz
  rw [Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- **MD-12.1 · Thermodynamic integration, differential form.** If every microstate energy
`U λ x` has derivative `dU λ x` at `λ`, then the free energy `F(λ) = -(1/β) log Z(λ)` has
derivative `⟨∂U/∂λ⟩_λ` at `λ`. -/
theorem freeEnergy_hasDerivAt_canonicalAvg (β : ℝ) (hβ : 0 < β) (U dU : ℝ → X → ℝ) (l : ℝ)
    (hU : ∀ x, HasDerivAt (fun s => U s x) (dU l x) l) :
    HasDerivAt (fun s => freeEnergy β (U s)) (canonicalAvg β (U l) (dU l)) l := by
  have hZ := Z_hasDerivAt_param β U (dU l) l hU
  have hpos := Z_pos β (U l) hβ
  apply ((hZ.log hpos.ne').const_mul (-(1 / β))).congr_deriv
  rw [canonicalAvg_eq_div]
  have hsum : ∑ x, Real.exp (-(β * U l x)) * (-(β * dU l x)) =
      -β * ∑ x, Real.exp (-(β * U l x)) * dU l x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hsum]
  field_simp

/-- **MD-12.2 · Thermodynamic integration, integrated form.** For a C¹ family of energies on
`[0, 1]` (derivative `dU λ x` at every `λ ∈ [0, 1]`, continuous in `λ` there),
`F(1) - F(0) = ∫₀¹ ⟨∂U/∂λ⟩_λ dλ`. -/
theorem freeEnergy_sub_eq_integral_canonicalAvg (β : ℝ) (hβ : 0 < β) (U dU : ℝ → X → ℝ)
    (hU : ∀ l ∈ Set.Icc (0 : ℝ) 1, ∀ x, HasDerivAt (fun s => U s x) (dU l x) l)
    (hdU : ∀ x, ContinuousOn (fun l => dU l x) (Set.Icc 0 1)) :
    freeEnergy β (U 1) - freeEnergy β (U 0) =
      ∫ l in (0 : ℝ)..1, canonicalAvg β (U l) (dU l) := by
  have huIcc : Set.uIcc (0 : ℝ) 1 = Set.Icc 0 1 := Set.uIcc_of_le zero_le_one
  have hUc : ∀ x, ContinuousOn (fun l => U l x) (Set.Icc 0 1) :=
    fun x l hl => (hU l hl x).continuousAt.continuousWithinAt
  have hexp : ∀ x, ContinuousOn (fun l => Real.exp (-(β * U l x))) (Set.Icc 0 1) :=
    fun x => Real.continuous_exp.comp_continuousOn ((continuousOn_const.mul (hUc x)).neg)
  have hZc : ContinuousOn (fun l => Z β (U l)) (Set.Icc 0 1) :=
    continuousOn_finsetSum _ fun x _ => hexp x
  have hcont : ContinuousOn (fun l => canonicalAvg β (U l) (dU l)) (Set.Icc 0 1) := by
    have : (fun l => canonicalAvg β (U l) (dU l)) =
        fun l => (∑ x, Real.exp (-(β * U l x)) * dU l x) / Z β (U l) := by
      funext l; exact canonicalAvg_eq_div β (U l) (dU l)
    rw [this]
    exact (continuousOn_finsetSum _ fun x _ => (hexp x).mul (hdU x)).div hZc
      fun l _ => (Z_pos β (U l) hβ).ne'
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s => freeEnergy β (U s))
    (fun l hl => freeEnergy_hasDerivAt_canonicalAvg β hβ U dU l (hU l (huIcc ▸ hl)))
    (ContinuousOn.intervalIntegrable (huIcc ▸ hcont))]

omit [Fintype X] [Nonempty X] in
private theorem linearPath_hasDerivAt (U₀ U₁ : X → ℝ) (l : ℝ) (x : X) :
    HasDerivAt (fun s => linearPath U₀ U₁ s x) (U₁ x - U₀ x) l := by
  unfold linearPath
  apply ((((hasDerivAt_id l).const_sub 1).mul_const (U₀ x)).add
    ((hasDerivAt_id l).mul_const (U₁ x))).congr_deriv
  ring

/-- **MD-12.3 · Linear-path thermodynamic integration.** For `U_λ = (1 - λ) U₀ + λ U₁`,
`F[U₁] - F[U₀] = ∫₀¹ ⟨U₁ - U₀⟩_λ dλ`. -/
theorem freeEnergy_sub_eq_integral_linearPath (β : ℝ) (hβ : 0 < β) (U₀ U₁ : X → ℝ) :
    freeEnergy β U₁ - freeEnergy β U₀ =
      ∫ l in (0 : ℝ)..1, canonicalAvg β (linearPath U₀ U₁ l) (fun x => U₁ x - U₀ x) := by
  have h := freeEnergy_sub_eq_integral_canonicalAvg β hβ (linearPath U₀ U₁)
    (fun _ x => U₁ x - U₀ x) (fun l _ x => linearPath_hasDerivAt U₀ U₁ l x)
    (fun _ => continuousOn_const)
  have h1 : linearPath U₀ U₁ 1 = U₁ := by funext x; simp [linearPath]
  have h0 : linearPath U₀ U₁ 0 = U₀ := by funext x; simp [linearPath]
  rwa [h1, h0] at h

private theorem boltz_hasDerivAt_param (β : ℝ) (hβ : 0 < β) (U : ℝ → X → ℝ) (dU : X → ℝ)
    (l : ℝ) (hU : ∀ x, HasDerivAt (fun s => U s x) (dU x) l) (x : X) :
    HasDerivAt (fun s => boltz β (U s) x)
      (boltz β (U l) x * (-(β * (dU x - canonicalAvg β (U l) dU)))) l := by
  have hpos := Z_pos β (U l) hβ
  apply ((((hU x).const_mul β).neg.exp).div (Z_hasDerivAt_param β U dU l hU) hpos.ne').congr_deriv
  rw [canonicalAvg_eq_div]
  have hsum : ∑ x, Real.exp (-(β * U l x)) * (-(β * dU x)) =
      -β * ∑ x, Real.exp (-(β * U l x)) * dU x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hsum]
  unfold boltz
  simp only [Pi.neg_apply]
  field_simp
  ring

/-- **MD-12.4 · Curvature on the linear path.** The slope `⟨U₁ - U₀⟩_λ` of the free energy
along the linear path has derivative `-β Var_λ(U₁ - U₀)`. -/
theorem canonicalAvg_linearPath_hasDerivAt (β : ℝ) (hβ : 0 < β) (U₀ U₁ : X → ℝ) (l : ℝ) :
    HasDerivAt (fun s => canonicalAvg β (linearPath U₀ U₁ s) (fun x => U₁ x - U₀ x))
      (-(β * canonicalVar β (linearPath U₀ U₁ l) (fun x => U₁ x - U₀ x))) l := by
  set A : X → ℝ := fun x => U₁ x - U₀ x with hA
  set E := linearPath U₀ U₁ l
  have hb := boltz_hasDerivAt_param β hβ (linearPath U₀ U₁) A l
    (fun x => linearPath_hasDerivAt U₀ U₁ l x)
  apply (HasDerivAt.fun_sum (u := Finset.univ) fun x _ => (hb x).mul_const (A x)).congr_deriv
  set m := canonicalAvg β E A
  have hone := boltz_sum_one β E hβ
  have hvar : canonicalVar β E A = ∑ x, boltz β E x * (A x - m) * A x := by
    unfold canonicalVar
    have hzero : ∑ x, boltz β E x * (A x - m) * m = 0 := by
      rw [← Finset.sum_mul]
      have : ∑ x, boltz β E x * (A x - m) = m - m := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hone, one_mul]
        rfl
      rw [this]; ring
    rw [← sub_zero (∑ x, boltz β E x * (A x - m) * A x), ← hzero, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hvar, Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- **MD-12.5 · Concavity of the free energy on the linear path.** `λ ↦ F[(1 - λ) U₀ + λ U₁]`
is concave on `ℝ`, since its second derivative is `-β Var_λ(U₁ - U₀) ≤ 0`. -/
theorem freeEnergy_linearPath_concaveOn (β : ℝ) (hβ : 0 < β) (U₀ U₁ : X → ℝ) :
    ConcaveOn ℝ Set.univ (fun l => freeEnergy β (linearPath U₀ U₁ l)) := by
  have hF : ∀ l, HasDerivAt (fun s => freeEnergy β (linearPath U₀ U₁ s))
      (canonicalAvg β (linearPath U₀ U₁ l) (fun x => U₁ x - U₀ x)) l :=
    fun l => freeEnergy_hasDerivAt_canonicalAvg β hβ (linearPath U₀ U₁)
      (fun _ x => U₁ x - U₀ x) l (fun x => linearPath_hasDerivAt U₀ U₁ l x)
  have hderiv : deriv (fun s => freeEnergy β (linearPath U₀ U₁ s)) =
      fun l => canonicalAvg β (linearPath U₀ U₁ l) (fun x => U₁ x - U₀ x) :=
    funext fun l => (hF l).deriv
  refine Antitone.concaveOn_univ_of_deriv (fun l => (hF l).differentiableAt) ?_
  rw [hderiv]
  have h2 := canonicalAvg_linearPath_hasDerivAt β hβ U₀ U₁
  refine antitone_of_deriv_nonpos (fun l => (h2 l).differentiableAt) fun l => ?_
  rw [(h2 l).deriv]
  have : 0 ≤ canonicalVar β (linearPath U₀ U₁ l) (fun x => U₁ x - U₀ x) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (boltz_pos β _ hβ x).le (sq_nonneg _)
  nlinarith

end Coelestis.ClassicalDynamics
