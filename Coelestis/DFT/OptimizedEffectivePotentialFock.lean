import Coelestis.DFT.OptimizedEffectivePotentialResponse
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# DF-20 · Exchange-only OEP equation from the Hartree–Fock energy expression (proof)

**Theory.** In the exchange-only optimized-effective-potential method (Sharp and Horton 1953;
Talman and Shadwick 1976) the local potential is chosen to minimize the Hartree–Fock energy
expression evaluated on the Kohn–Sham orbitals of that potential. DF-20.4 still assumed the
directional derivative of this energy (`henergy`). Here the energy is the explicit Hartree–Fock
expression and its derivative is computed: the chain rule through the orbitals gives
`dE = 2 Σ_i ⟨δφ_i, F φ_i⟩` with `F = H₀ + v_H − K` the Fock operator; the occupied–occupied
rotations cancel because the orbitals stay orthonormal and `F` is symmetric; the remaining
occupied–virtual components give the contraction with `⟨a|F|i⟩ = ⟨a|v_H − K|i⟩ − ⟨a|v|i⟩`.

**Setting.** One real spin channel on a finite lattice `S` with counting measure. `H₀` is the
symmetric one-body Hamiltonian (kinetic and external), `U` a symmetric two-body interaction. For
real orbitals `φ_i` with density matrix `P(x,y) = Σ_i φ_i(x) φ_i(y)` the energy is
`Σ_i ⟨φ_i, H₀ φ_i⟩ + ½ Σ_{x,y} U(x,y) (P(x,x) P(y,y) − P(x,y)²)` (Hartree plus exact exchange).
The Kohn–Sham Hamiltonian of a local potential `v` (Hartree plus exchange part) is `H₀ + diag v`.

**Assumptions (explicit hypotheses).**
* `hSym`, `hUSym`: `H₀` and `U` are symmetric.
* `hvirt`: virtual orbitals `ψ_a` are eigenvectors of `H₀ + diag v`.
* `hbranch`, `hortho`: the selected occupied orbitals `Φ v'` and energies `Λ v'` of nearby
  potentials `v' = v + t w` solve the eigenvalue equation and are orthonormal.
* `hcomplete`: at `v` the occupied and virtual orbitals resolve the identity.
* `hφ`, `hε`: the orbitals and energies are differentiable along each line through `v`.
* `hmin`: `v` is a local minimizer of the energy of the selected orbitals.
* `hgap`: nonzero occupied–virtual gaps.

**Version.** Finite lattice, real orbitals, one spin channel; the eigenpair branch is assumed.

**Not covered.** Existence and differentiability of the eigenpair branch (simple-eigenvalue
perturbation theory), existence and uniqueness of a minimizing potential, the continuum integral
equation and spin-unpolarized systems.

Catalogue id: DF-20 (proposed DF-20.5). Written by Claude Opus 5.5 medium.
-/

set_option autoImplicit false

namespace Coelestis.DFT

open scoped BigOperators Topology

variable {S O A : Type*} [Fintype S] [Fintype O] [Fintype A]

/-- Occupied one-particle density matrix `P(x,y) = Σ_i φ_i(x) φ_i(y)` of real orbitals. -/
def oepDensityMatrix (φ : O → S → ℝ) (x y : S) : ℝ :=
  ∑ i, φ i x * φ i y

/-- Hartree–Fock energy expression of real orbitals in one spin channel on a lattice:
one-body energy plus Hartree minus exchange. -/
noncomputable def oepFockEnergy (H₀ U : S → S → ℝ) (φ : O → S → ℝ) : ℝ :=
  (∑ i, ∑ x, φ i x * ∑ y, H₀ x y * φ i y) +
    (1 / 2 : ℝ) * ∑ x, ∑ y, U x y *
      (oepDensityMatrix φ x x * oepDensityMatrix φ y y - oepDensityMatrix φ x y ^ 2)

/-- Action of the Hartree plus nonlocal exchange part of the Fock operator on `f`. -/
def oepHxAction (U : S → S → ℝ) (φ : O → S → ℝ) (f : S → ℝ) (x : S) : ℝ :=
  (∑ y, U x y * oepDensityMatrix φ y y) * f x - ∑ y, U x y * oepDensityMatrix φ x y * f y

/-- Occupied-to-virtual matrix element `⟨ψ_a| v_H − K |φ_i⟩`. -/
def oepHxElement (U : S → S → ℝ) (φ : O → S → ℝ) (ψ : A → S → ℝ) (a : A) (i : O) : ℝ :=
  ∑ x, ψ a x * oepHxAction U φ (φ i) x

/-- Cross term `Σ_i φ'_i(x) φ_i(y)` of a density-matrix derivative. -/
private def oepCross (φ' φ : O → S → ℝ) (x y : S) : ℝ :=
  ∑ i, φ' i x * φ i y

omit [Fintype S] in
theorem oepDensityMatrix_symm (φ : O → S → ℝ) (x y : S) :
    oepDensityMatrix φ x y = oepDensityMatrix φ y x :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

/-- Moving a symmetric kernel across a lattice pairing. -/
theorem oep_pairing_swap (H : S → S → ℝ) (hSym : ∀ x y, H x y = H y x) (f g : S → ℝ) :
    ∑ x, g x * ∑ y, H x y * f y = ∑ x, f x * ∑ y, H x y * g y := by
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  rw [hSym x y]
  ring

/-- Swapping the two lattice variables of a double sum with a symmetric weight. -/
theorem oep_double_swap (U : S → S → ℝ) (hUSym : ∀ x y, U x y = U y x) (F : S → S → ℝ) :
    ∑ x, ∑ y, U x y * F x y = ∑ x, ∑ y, U x y * F y x := by
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by rw [hUSym]

omit [Fintype S] in
theorem hasDerivAt_oepDensityMatrix (φ : ℝ → O → S → ℝ) (φ' : O → S → ℝ)
    (hφ : ∀ i x, HasDerivAt (fun t => φ t i x) (φ' i x) 0) (x y : S) :
    HasDerivAt (fun t => oepDensityMatrix (φ t) x y)
      (oepCross φ' (φ 0) x y + oepCross φ' (φ 0) y x) 0 := by
  refine (HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hφ i x).fun_mul (hφ i y)).congr_deriv ?_
  rw [oepCross, oepCross, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The two-body part of the energy derivative. -/
theorem oep_pair_derivative (U : S → S → ℝ) (hUSym : ∀ x y, U x y = U y x)
    (φ φ' : O → S → ℝ) :
    (1 / 2 : ℝ) * ∑ x, ∑ y, U x y *
      ((oepCross φ' φ x x + oepCross φ' φ x x) * oepDensityMatrix φ y y +
        oepDensityMatrix φ x x * (oepCross φ' φ y y + oepCross φ' φ y y) -
        2 * oepDensityMatrix φ x y * (oepCross φ' φ x y + oepCross φ' φ y x)) =
      2 * ∑ i, ∑ x, φ' i x * oepHxAction U φ (φ i) x := by
  have h1 := oep_double_swap U hUSym fun x y => oepDensityMatrix φ x x * oepCross φ' φ y y
  have h2 := oep_double_swap U hUSym fun x y => oepDensityMatrix φ x y * oepCross φ' φ y x
  simp only [oepDensityMatrix_symm φ _ _] at h2
  have hL : (1 / 2 : ℝ) * ∑ x, ∑ y, U x y *
      ((oepCross φ' φ x x + oepCross φ' φ x x) * oepDensityMatrix φ y y +
        oepDensityMatrix φ x x * (oepCross φ' φ y y + oepCross φ' φ y y) -
        2 * oepDensityMatrix φ x y * (oepCross φ' φ x y + oepCross φ' φ y x)) =
      (∑ x, ∑ y, U x y * (oepCross φ' φ x x * oepDensityMatrix φ y y)) +
      (∑ x, ∑ y, U x y * (oepDensityMatrix φ x x * oepCross φ' φ y y)) -
      (∑ x, ∑ y, U x y * (oepDensityMatrix φ x y * oepCross φ' φ x y)) -
      (∑ x, ∑ y, U x y * (oepDensityMatrix φ x y * oepCross φ' φ y x)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ => by ring
  have hR : ∑ i, ∑ x, φ' i x * oepHxAction U φ (φ i) x =
      (∑ x, ∑ y, U x y * (oepCross φ' φ x x * oepDensityMatrix φ y y)) -
      (∑ x, ∑ y, U x y * (oepDensityMatrix φ x y * oepCross φ' φ x y)) := by
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    simp only [oepHxAction, oepCross, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum,
      Finset.sum_mul]
    congr 1
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun i _ => by ring
  have h1' : ∑ x, ∑ y, U x y * (oepDensityMatrix φ x x * oepCross φ' φ y y) =
      ∑ x, ∑ y, U x y * (oepCross φ' φ x x * oepDensityMatrix φ y y) :=
    h1.trans (Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring)
  rw [hL, hR, h1', h2]
  ring

/-- **Chain rule for the Hartree–Fock energy expression.** Along a differentiable family of
orbitals, `dE = 2 Σ_i ⟨φ'_i, (H₀ + v_H − K) φ_i⟩`. -/
theorem hasDerivAt_oepFockEnergy (H₀ U : S → S → ℝ) (hSym : ∀ x y, H₀ x y = H₀ y x)
    (hUSym : ∀ x y, U x y = U y x) (φ : ℝ → O → S → ℝ) (φ' : O → S → ℝ)
    (hφ : ∀ i x, HasDerivAt (fun t => φ t i x) (φ' i x) 0) :
    HasDerivAt (fun t => oepFockEnergy H₀ U (φ t))
      (2 * ∑ i, ∑ x, φ' i x * ((∑ y, H₀ x y * φ 0 i y) + oepHxAction U (φ 0) (φ 0 i) x))
      0 := by
  have hP := hasDerivAt_oepDensityMatrix φ φ' hφ
  have hkin : HasDerivAt (fun t => ∑ i, ∑ x, φ t i x * ∑ y, H₀ x y * φ t i y)
      (∑ i, ∑ x, (φ' i x * ∑ y, H₀ x y * φ 0 i y + φ 0 i x * ∑ y, H₀ x y * φ' i y)) 0 :=
    HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun x _ =>
      (hφ i x).fun_mul (HasDerivAt.fun_sum fun y _ => (hφ i y).const_mul (H₀ x y))
  have hpair : HasDerivAt (fun t => (1 / 2 : ℝ) * ∑ x, ∑ y, U x y *
      (oepDensityMatrix (φ t) x x * oepDensityMatrix (φ t) y y - oepDensityMatrix (φ t) x y ^ 2))
      ((1 / 2 : ℝ) * ∑ x, ∑ y, U x y *
      ((oepCross φ' (φ 0) x x + oepCross φ' (φ 0) x x) * oepDensityMatrix (φ 0) y y +
        oepDensityMatrix (φ 0) x x * (oepCross φ' (φ 0) y y + oepCross φ' (φ 0) y y) -
        2 * oepDensityMatrix (φ 0) x y * (oepCross φ' (φ 0) x y + oepCross φ' (φ 0) y x))) 0 := by
    refine HasDerivAt.const_mul _ (HasDerivAt.fun_sum fun x _ => HasDerivAt.fun_sum fun y _ =>
      HasDerivAt.const_mul _ ?_)
    refine (((hP x x).fun_mul (hP y y)).fun_sub ((hP x y).fun_pow 2)).congr_deriv ?_
    simp only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one]
  refine (hkin.fun_add hpair).congr_deriv ?_
  have hk : ∑ i, ∑ x, (φ' i x * ∑ y, H₀ x y * φ 0 i y + φ 0 i x * ∑ y, H₀ x y * φ' i y) =
      2 * ∑ i, ∑ x, φ' i x * ∑ y, H₀ x y * φ 0 i y := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_add_distrib, oep_pairing_swap H₀ hSym (φ' i) (φ 0 i)]
    ring
  rw [hk, oep_pair_derivative U hUSym (φ 0) φ', ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun x _ => by ring

/-- Exchanging the orbital sum with the two lattice sums. -/
theorem oep_sum_outer {I : Type*} [Fintype I] (φ : I → S → ℝ) (f g : S → ℝ) :
    (∑ j, (∑ y, φ j y * f y) * ∑ x, φ j x * g x) =
      ∑ x, ∑ y, (∑ j, φ j x * φ j y) * f y * g x := by
  calc (∑ j, (∑ y, φ j y * f y) * ∑ x, φ j x * g x)
      = ∑ j, ∑ y, ∑ x, φ j y * f y * (φ j x * g x) := by simp only [Finset.sum_mul_sum]
    _ = ∑ y, ∑ j, ∑ x, φ j y * f y * (φ j x * g x) := Finset.sum_comm
    _ = ∑ y, ∑ x, ∑ j, φ j y * f y * (φ j x * g x) :=
        Finset.sum_congr rfl fun y _ => Finset.sum_comm
    _ = ∑ x, ∑ y, ∑ j, φ j y * f y * (φ j x * g x) := Finset.sum_comm
    _ = ∑ x, ∑ y, (∑ j, φ j x * φ j y) * f y * g x :=
        Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
          rw [Finset.sum_mul, Finset.sum_mul]
          exact Finset.sum_congr rfl fun j _ => by ring

/-- Expansion of a pairing in a resolution of the identity. -/
theorem oep_pairing_resolve [DecidableEq S] (φ : O → S → ℝ) (ψ : A → S → ℝ)
    (hcomplete : ∀ x y, (∑ j, φ j x * φ j y) + (∑ a, ψ a x * ψ a y) = if x = y then 1 else 0)
    (f g : S → ℝ) :
    ∑ x, f x * g x = (∑ j, (∑ y, φ j y * f y) * ∑ x, φ j x * g x) +
      ∑ a, (∑ y, ψ a y * f y) * ∑ x, ψ a x * g x := by
  rw [oep_sum_outer, oep_sum_outer, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.sum_add_distrib]
  have hpt : ∀ y, (∑ j, φ j x * φ j y) * f y * g x + (∑ a, ψ a x * ψ a y) * f y * g x =
      (if x = y then 1 else 0) * f y * g x := fun y => by rw [← hcomplete x y]; ring
  rw [Finset.sum_congr rfl fun y _ => hpt y]
  simp

/-- **DF-20.5 · Exchange-only lattice OEP equation from the Hartree–Fock energy expression.** If a
local potential `v` locally minimizes the Hartree–Fock energy of the selected occupied Kohn–Sham
orbitals of `H₀ + diag v`, then `v` satisfies the lattice OEP equation with source
`⟨a|v_H − K|i⟩`. Compared with DF-20.4, the energy-derivative hypothesis `henergy` is derived from
the explicit energy, orthonormality of the orbitals along each line and completeness at `v`. -/
theorem oep_equation_of_fockEnergy [DecidableEq S] [DecidableEq O] (H₀ U : S → S → ℝ)
    (hSym : ∀ x y, H₀ x y = H₀ y x) (hUSym : ∀ x y, U x y = U y x) (v : S → ℝ)
    (ψ : A → S → ℝ) (εvirt : A → ℝ)
    (hvirt : ∀ a x, (∑ y, H₀ x y * ψ a y) + v x * ψ a x = εvirt a * ψ a x)
    (Φ : (S → ℝ) → O → S → ℝ) (Λ : (S → ℝ) → O → ℝ)
    (φ' : (S → ℝ) → O → S → ℝ) (ε' : (S → ℝ) → O → ℝ)
    (hbranch : ∀ w, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i x,
      (∑ y, H₀ x y * Φ (v + t • w) i y) + (v + t • w) x * Φ (v + t • w) i x =
        Λ (v + t • w) i * Φ (v + t • w) i x)
    (hortho : ∀ w, ∀ᶠ t in 𝓝 (0 : ℝ), ∀ i j,
      ∑ x, Φ (v + t • w) i x * Φ (v + t • w) j x = if i = j then 1 else 0)
    (hcomplete : ∀ x y,
      (∑ j, Φ v j x * Φ v j y) + (∑ a, ψ a x * ψ a y) = if x = y then 1 else 0)
    (hφ : ∀ w i x, HasDerivAt (fun t : ℝ => Φ (v + t • w) i x) (φ' w i x) 0)
    (hε : ∀ w i, HasDerivAt (fun t : ℝ => Λ (v + t • w) i) (ε' w i) 0)
    (hmin : IsLocalMin (fun v' => oepFockEnergy H₀ U (Φ v')) v)
    (hgap : ∀ i a, Λ v i - εvirt a ≠ 0) :
    ∀ x, ∑ y, oepKernel (fun i a x => Φ v i x * ψ a x) (Λ v) εvirt x y * v y =
      oepExchangeSource (fun i a x => Φ v i x * ψ a x) (Λ v) εvirt
        (oepHxElement U (Φ v) ψ) x := by
  have hv0 : ∀ w : S → ℝ, v + (0 : ℝ) • w = v := fun w => by rw [zero_smul, add_zero]
  -- Fock matrix elements between occupied orbitals are symmetric
  have hFsymm : ∀ i j, ∑ x, Φ v j x * ((∑ y, H₀ x y * Φ v i y) + oepHxAction U (Φ v) (Φ v i) x) =
      ∑ x, Φ v i x * ((∑ y, H₀ x y * Φ v j y) + oepHxAction U (Φ v) (Φ v j) x) := by
    intro i j
    have hK := oep_pairing_swap (fun x y => U x y * oepDensityMatrix (Φ v) x y)
      (fun x y => by rw [hUSym, oepDensityMatrix_symm]) (Φ v i) (Φ v j)
    have hH := oep_pairing_swap H₀ hSym (Φ v i) (Φ v j)
    simp only [oepHxAction, mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    rw [hH, hK]
    congr 2
    exact Finset.sum_congr rfl fun x _ => by ring
  -- occupied and virtual orbitals are orthogonal at `v`
  have hbase : ∀ i x, (∑ y, H₀ x y * Φ v i y) + v x * Φ v i x = Λ v i * Φ v i x := by
    intro i x
    have := (hbranch 0).self_of_nhds i x
    simpa only [smul_zero, add_zero, zero_smul] using this
  have hov : ∀ i a, ∑ x, ψ a x * Φ v i x = 0 := fun i a =>
    oep_orbital_orthogonal H₀ hSym v (Φ v i) (ψ a) (Λ v i) (εvirt a) (hbase i) (hvirt a) (hgap i a)
  refine oep_equation_of_eigenBranch H₀ hSym v ψ εvirt hvirt (Φ v) (Λ v)
    (fun w t => Φ (v + t • w)) (fun w t => Λ (v + t • w)) φ' ε'
    (fun w => (hbranch w).mono fun t ht i x => by
      have := ht i x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this
      linear_combination this)
    hφ hε (fun w => by simp only [hv0]) (fun w => by simp only [hv0])
    (oepHxElement U (Φ v) ψ) (fun v' => oepFockEnergy H₀ U (Φ v')) hmin hgap ?_
  intro w
  have hE := hasDerivAt_oepFockEnergy H₀ U hSym hUSym (fun t => Φ (v + t • w)) (φ' w) (hφ w)
  simp only [hv0] at hE
  refine hE.congr_deriv ?_
  -- antisymmetry of the occupied–occupied components of the derivative
  have hanti : ∀ i j, (∑ x, Φ v j x * φ' w i x) + ∑ x, Φ v i x * φ' w j x = 0 := by
    intro i j
    have hd := HasDerivAt.fun_sum (u := Finset.univ) fun x _ => (hφ w i x).fun_mul (hφ w j x)
    have h0 := hd.unique
      ((hasDerivAt_const (0 : ℝ) (if i = j then (1 : ℝ) else 0)).congr_of_eventuallyEq
      ((hortho w).mono fun t ht => ht i j))
    simp only [hv0] at h0
    rw [← Finset.sum_add_distrib, ← h0]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hoo : ∑ i, ∑ j, (∑ y, Φ v j y * φ' w i y) *
      ∑ x, Φ v j x * ((∑ y, H₀ x y * Φ v i y) + oepHxAction U (Φ v) (Φ v i) x) = 0 := by
    have hswap := Finset.sum_comm (s := (Finset.univ : Finset O)) (t := Finset.univ)
      (f := fun i j => (∑ y, Φ v j y * φ' w i y) *
        ∑ x, Φ v j x * ((∑ y, H₀ x y * Φ v i y) + oepHxAction U (Φ v) (Φ v i) x))
    have hneg : ∑ j, ∑ i, (∑ y, Φ v j y * φ' w i y) *
        ∑ x, Φ v j x * ((∑ y, H₀ x y * Φ v i y) + oepHxAction U (Φ v) (Φ v i) x) =
        -∑ i, ∑ j, (∑ y, Φ v j y * φ' w i y) *
        ∑ x, Φ v j x * ((∑ y, H₀ x y * Φ v i y) + oepHxAction U (Φ v) (Φ v i) x) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hFsymm i j, show (∑ y, Φ v j y * φ' w i y) = -∑ y, Φ v i y * φ' w j y by
        linarith [hanti i j]]
      ring
    linarith [hswap.trans hneg]
  have hvirtElem : ∀ i a,
      ∑ x, ψ a x * ((∑ y, H₀ x y * Φ v i y) + oepHxAction U (Φ v) (Φ v i) x) =
        oepHxElement U (Φ v) ψ a i -
          oepLocalElement (fun i a x => Φ v i x * ψ a x) v i a := by
    intro i a
    have h1 : ∑ x, ψ a x * ((∑ y, H₀ x y * Φ v i y) + oepHxAction U (Φ v) (Φ v i) x) =
        ∑ x, (Λ v i * (ψ a x * Φ v i x) - Φ v i x * ψ a x * v x +
          ψ a x * oepHxAction U (Φ v) (Φ v i) x) :=
      Finset.sum_congr rfl fun x _ => by
        rw [show (∑ y, H₀ x y * Φ v i y) = Λ v i * Φ v i x - v x * Φ v i x by
          linarith [hbase i x]]
        ring
    rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hov, oepHxElement,
      oepLocalElement]
    ring
  calc 2 * ∑ i, ∑ x, φ' w i x * ((∑ y, H₀ x y * Φ v i y) + oepHxAction U (Φ v) (Φ v i) x)
      = 2 * ((∑ i, ∑ j, (∑ y, Φ v j y * φ' w i y) *
          ∑ x, Φ v j x * ((∑ y, H₀ x y * Φ v i y) + oepHxAction U (Φ v) (Φ v i) x)) +
        ∑ i, ∑ a, (∑ y, ψ a y * φ' w i y) *
          ∑ x, ψ a x * ((∑ y, H₀ x y * Φ v i y) + oepHxAction U (Φ v) (Φ v i) x)) := by
        rw [← Finset.sum_add_distrib]
        exact congrArg (2 * ·) (Finset.sum_congr rfl fun i _ =>
          oep_pairing_resolve (Φ v) ψ hcomplete (φ' w i)
            (fun x => (∑ y, H₀ x y * Φ v i y) + oepHxAction U (Φ v) (Φ v i) x))
    _ = ∑ i, ∑ a, 2 * (∑ x, ψ a x * φ' w i x) *
          (oepHxElement U (Φ v) ψ a i -
            oepLocalElement (fun i a x => Φ v i x * ψ a x) v i a) := by
        rw [hoo, zero_add, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [hvirtElem]
        ring

end Coelestis.DFT
