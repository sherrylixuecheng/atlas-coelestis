import Coelestis.DFT.OptimizedEffectivePotential

/-!
# DF-20 · First-order orbital response for the optimized effective potential (proof)

**Theory.** In the optimized-effective-potential (OEP) method (Sharp and Horton 1953; Talman and
Shadwick 1976) the change of an occupied Kohn–Sham orbital under a local perturbation `w` has the
occupied-to-virtual components `⟨a|δφ_i⟩ = ⟨a|w|i⟩ / (ε_i − ε_a)` (first-order nondegenerate
perturbation theory). DF-20.1 took this as the hypothesis `hresponse`. Here it is derived from the
Kohn–Sham eigenvalue equation along a differentiable eigenpair branch.

**Setting.** One real spin channel on a finite lattice `S` with counting measure. The Kohn–Sham
Hamiltonian is `H(v) = H₀ + diag v` with `H₀` real symmetric (kinetic and any fixed potential) and
`v` the local potential. Occupied orbitals are indexed by `O`, virtual ones by `A`.

**Assumptions (explicit hypotheses).**
* `hSym`: `H₀` is symmetric.
* `hvirt`: each virtual orbital `ψ_a` solves `H(v) ψ_a = ε_a ψ_a` (no normalization needed).
* `hbranch`: along the line `v + t w` the occupied orbitals `φ(t)_i` and energies `ε(t)_i` solve
  `H(v + t w) φ(t)_i = ε(t)_i φ(t)_i` for all `t` near `0`.
* `hφ`, `hε`: the branch is differentiable at `t = 0`, sitewise.
* `hgap`: `ε(0)_i ≠ ε_a` for all occupied `i` and virtual `a`.
The response is `response w i a = Σ_x ψ_a(x) φ'_i(x)`, the virtual component of the derivative.

**Version.** Finite lattice, real orbitals, the eigenpair branch given (not constructed).

**Proof sketch.** Differentiate the eigenvalue equation at `t = 0`:
`H(v) φ' + w φ = ε' φ + ε φ'`. Project on `ψ_a` and move `H(v)` onto `ψ_a` by symmetry, which gives
`ε_a ⟨ψ_a, φ'⟩ + ⟨ψ_a, w φ⟩ = ε' ⟨ψ_a, φ⟩ + ε ⟨ψ_a, φ'⟩`. Occupied and virtual eigenvectors with
different eigenvalues are orthogonal by the same symmetry, so `⟨ψ_a, φ⟩ = 0`.

**Not covered (the remaining gap of DF-20).** Existence and differentiability of the eigenpair
branch for a simple occupied eigenvalue (the draft shared lemma
`Coelestis.Shared.exists_simple_unit_eigenpair_branch` gives it for `t ↦ H₀ + diag (v + t w)`;
the bridge from `EuclideanSpace ℝ S` operators to the sitewise sums here is not written); the energy
hypothesis `henergy`, i.e. the chain rule for the exact-exchange energy through the orbitals
together with the cancellation of the occupied–occupied rotations; existence and uniqueness of a
minimizing potential; the continuum integral equation.

Catalogue id: DF-20 (new propositions DF-20.2 to DF-20.4). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.DFT

open scoped BigOperators Topology

variable {S O A : Type*} [Fintype S] [Fintype O] [Fintype A]

/-- Moving a symmetric matrix from one side of a lattice pairing to the other. -/
private theorem sum_mul_sum_symm (H₀ : S → S → ℝ) (hSym : ∀ x y, H₀ x y = H₀ y x)
    (f g : S → ℝ) :
    ∑ x, g x * ∑ y, H₀ x y * f y = ∑ y, f y * ∑ x, H₀ y x * g x := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [hSym x y]
  ring

/-- **DF-20.2 · Orthogonality of occupied and virtual Kohn–Sham orbitals.** Eigenvectors of the
symmetric lattice Hamiltonian `H₀ + diag v` with different eigenvalues are orthogonal. -/
theorem oep_orbital_orthogonal (H₀ : S → S → ℝ) (hSym : ∀ x y, H₀ x y = H₀ y x) (v : S → ℝ)
    (φ ψ : S → ℝ) (εφ εψ : ℝ)
    (hφ : ∀ x, (∑ y, H₀ x y * φ y) + v x * φ x = εφ * φ x)
    (hψ : ∀ x, (∑ y, H₀ x y * ψ y) + v x * ψ x = εψ * ψ x)
    (hgap : εφ - εψ ≠ 0) :
    ∑ x, ψ x * φ x = 0 := by
  have hswap := sum_mul_sum_symm H₀ hSym φ ψ
  have hl : ∑ x, ψ x * ∑ y, H₀ x y * φ y = ∑ x, ψ x * (εφ * φ x - v x * φ x) :=
    Finset.sum_congr rfl fun x _ => by rw [show (∑ y, H₀ x y * φ y) = εφ * φ x - v x * φ x by
      linarith [hφ x]]
  have hr : ∑ y, φ y * ∑ x, H₀ y x * ψ x = ∑ y, φ y * (εψ * ψ y - v y * ψ y) :=
    Finset.sum_congr rfl fun y _ => by rw [show (∑ x, H₀ y x * ψ x) = εψ * ψ y - v y * ψ y by
      linarith [hψ y]]
  have hdiff : (εφ - εψ) * ∑ x, ψ x * φ x = 0 := by
    have : ∑ x, ψ x * (εφ * φ x - v x * φ x) - ∑ y, φ y * (εψ * ψ y - v y * ψ y) = 0 := by
      rw [← hl, ← hr, hswap, sub_self]
    rw [← Finset.sum_sub_distrib] at this
    rw [Finset.mul_sum, ← this]
    exact Finset.sum_congr rfl fun x _ => by ring
  exact (mul_eq_zero.mp hdiff).resolve_left hgap

/-- **DF-20.3 · First-order orbital response from the Kohn–Sham eigenvalue equation.** Along a
differentiable eigenpair branch of `H₀ + diag (v + t w)`, the virtual component of the derivative of
each occupied orbital satisfies `⟨ψ_a, φ'_i⟩ (ε_i − ε_a) = ⟨a|w|i⟩ = Σ_x φ_i(x) ψ_a(x) w(x)`, which is
the hypothesis `hresponse` of DF-20.1 with `transition i a x = φ_i(x) ψ_a(x)`. -/
theorem oep_response_of_eigenBranch (H₀ : S → S → ℝ) (hSym : ∀ x y, H₀ x y = H₀ y x)
    (v w : S → ℝ) (ψ : A → S → ℝ) (εvirt : A → ℝ)
    (hvirt : ∀ a x, (∑ y, H₀ x y * ψ a y) + v x * ψ a x = εvirt a * ψ a x)
    (φ : ℝ → O → S → ℝ) (εb : ℝ → O → ℝ) (φ' : O → S → ℝ) (ε' : O → ℝ)
    (hbranch : ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i x,
      (∑ y, H₀ x y * φ t i y) + (v x + w x * t) * φ t i x = εb t i * φ t i x)
    (hφ : ∀ i x, HasDerivAt (fun t => φ t i x) (φ' i x) 0)
    (hε : ∀ i, HasDerivAt (fun t => εb t i) (ε' i) 0)
    (hgap : ∀ i a, εb 0 i - εvirt a ≠ 0) :
    ∀ i a, (∑ x, ψ a x * φ' i x) * (εb 0 i - εvirt a) =
      oepLocalElement (fun i a x => φ 0 i x * ψ a x) w i a := by
  intro i a
  -- the derivative of the eigenvalue equation at `t = 0`, site by site
  have hD : ∀ x, (∑ y, H₀ x y * φ' i y) + (w x * φ 0 i x + v x * φ' i x) -
      (ε' i * φ 0 i x + εb 0 i * φ' i x) = 0 := by
    intro x
    have hd := ((HasDerivAt.sum (u := Finset.univ) fun y _ => (hφ i y).const_mul (H₀ x y)).add
      ((((hasDerivAt_id' (0 : ℝ)).const_mul (w x)).const_add (v x)).mul (hφ i x))).sub
      ((hε i).mul (hφ i x))
    have h := hd.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq
      (hbranch.mono fun t ht => by
        simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Finset.sum_apply]
        linear_combination ht i x))
    linear_combination h
  -- orthogonality of `ψ_a` and `φ(0)_i`
  have hbase : ∀ x, (∑ y, H₀ x y * φ 0 i y) + v x * φ 0 i x = εb 0 i * φ 0 i x := by
    intro x
    have := hbranch.self_of_nhds i x
    rwa [mul_zero, add_zero] at this
  have hortho := oep_orbital_orthogonal H₀ hSym v (φ 0 i) (ψ a) (εb 0 i) (εvirt a) hbase
    (hvirt a) (hgap i a)
  -- move `H₀` onto the virtual orbital
  have hswap := sum_mul_sum_symm H₀ hSym (φ' i) (ψ a)
  have hr : ∑ y, φ' i y * ∑ x, H₀ y x * ψ a x =
      ∑ y, φ' i y * (εvirt a * ψ a y - v y * ψ a y) :=
    Finset.sum_congr rfl fun y _ => by rw [show (∑ x, H₀ y x * ψ a x) =
      εvirt a * ψ a y - v y * ψ a y by linarith [hvirt a y]]
  have hsplit : ∀ x, φ 0 i x * ψ a x * w x - ψ a x * φ' i x * (εb 0 i - εvirt a) =
      ψ a x * ((∑ y, H₀ x y * φ' i y) + (w x * φ 0 i x + v x * φ' i x) -
        (ε' i * φ 0 i x + εb 0 i * φ' i x)) -
      (ψ a x * (∑ y, H₀ x y * φ' i y) - φ' i x * (εvirt a * ψ a x - v x * ψ a x)) +
      ε' i * (ψ a x * φ 0 i x) := fun x => by ring
  have hzero : ∑ x, ψ a x * ((∑ y, H₀ x y * φ' i y) + (w x * φ 0 i x + v x * φ' i x) -
      (ε' i * φ 0 i x + εb 0 i * φ' i x)) = 0 :=
    Finset.sum_eq_zero fun x _ => by rw [hD x, mul_zero]
  have htot : ∑ x, (φ 0 i x * ψ a x * w x - ψ a x * φ' i x * (εb 0 i - εvirt a)) = 0 := by
    rw [Finset.sum_congr rfl fun x (_ : x ∈ Finset.univ) => hsplit x, Finset.sum_add_distrib,
      Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hortho, hswap, hr, hzero]
    ring
  rw [Finset.sum_sub_distrib, ← Finset.sum_mul] at htot
  show (∑ x, ψ a x * φ' i x) * (εb 0 i - εvirt a) = ∑ x, φ 0 i x * ψ a x * w x
  linear_combination -htot

/-- **DF-20.4 · Lattice OEP equation with the orbital response derived.** DF-20.1 with the
response hypothesis discharged by DF-20.3: for every direction `w` an eigenpair branch of
`H₀ + diag (v + t w)` through the occupied orbitals `φ₀` and energies `εocc` is given, and the
response is the virtual component of its derivative. The energy-derivative hypothesis `henergy`
remains. -/
theorem oep_equation_of_eigenBranch (H₀ : S → S → ℝ) (hSym : ∀ x y, H₀ x y = H₀ y x)
    (v : S → ℝ) (ψ : A → S → ℝ) (εvirt : A → ℝ)
    (hvirt : ∀ a x, (∑ y, H₀ x y * ψ a y) + v x * ψ a x = εvirt a * ψ a x)
    (φ₀ : O → S → ℝ) (εocc : O → ℝ)
    (φ : (S → ℝ) → ℝ → O → S → ℝ) (εb : (S → ℝ) → ℝ → O → ℝ)
    (φ' : (S → ℝ) → O → S → ℝ) (ε' : (S → ℝ) → O → ℝ)
    (hbranch : ∀ w, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i x,
      (∑ y, H₀ x y * φ w t i y) + (v x + w x * t) * φ w t i x = εb w t i * φ w t i x)
    (hφ : ∀ w i x, HasDerivAt (fun t => φ w t i x) (φ' w i x) 0)
    (hε : ∀ w i, HasDerivAt (fun t => εb w t i) (ε' w i) 0)
    (hφ₀ : ∀ w, φ w 0 = φ₀) (hεocc : ∀ w, εb w 0 = εocc)
    (exchange : A → O → ℝ) (energy : (S → ℝ) → ℝ)
    (hmin : IsLocalMin energy v) (hgap : ∀ i a, εocc i - εvirt a ≠ 0)
    (henergy : ∀ w, HasDerivAt (fun t : ℝ => energy (v + t • w))
      (∑ i, ∑ a, 2 * (∑ x, ψ a x * φ' w i x) *
        (exchange a i - oepLocalElement (fun i a x => φ₀ i x * ψ a x) v i a)) 0) :
    ∀ x, ∑ y, oepKernel (fun i a x => φ₀ i x * ψ a x) εocc εvirt x y * v y =
      oepExchangeSource (fun i a x => φ₀ i x * ψ a x) εocc εvirt exchange x := by
  refine oep_equation_of_isLocalMin (fun i a x => φ₀ i x * ψ a x) εocc εvirt exchange energy v
    (fun w i a => ∑ x, ψ a x * φ' w i x) hmin hgap (fun w i a => ?_) henergy
  have h := oep_response_of_eigenBranch H₀ hSym v w ψ εvirt hvirt (φ w) (εb w) (φ' w) (ε' w)
    (hbranch w) (hφ w) (hε w) (fun i a => by rw [hεocc w]; exact hgap i a) i a
  rw [hφ₀ w, hεocc w] at h
  exact h

end Coelestis.DFT
