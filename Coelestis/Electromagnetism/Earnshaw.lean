import Mathlib.Analysis.InnerProductSpace.Harmonic.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Calculus.DerivativeTest
import Coelestis.NuclearPhysics.Yukawa

/-!
# EL-19 · Earnshaw's theorem (proof)

**Theory.** In a region free of charge the electrostatic potential `φ` satisfies Laplace's equation
`Δφ = 0`. A point test charge `q` in this field has potential energy `U = qφ`, and a point of stable
equilibrium would be a strict local minimum of `U`. Earnshaw's theorem says there is none: a harmonic
function (and `qφ` is harmonic for every `q`) has no strict local minimum and no strict local maximum.

**Setting.** `E` is a finite-dimensional real inner product space of dimension `n ≥ 1` (physical
space is `EuclideanSpace ℝ (Fin 3)`), `Δ` and `HarmonicAt` are Mathlib's Laplacian and harmonicity
(`C²` at `x₀` and `Δφ = 0` on a neighbourhood of `x₀`). Stable equilibrium is the strict local
minimum `∀ᶠ y in 𝓝[≠] x₀, q φ x₀ < q φ y` (`IsStableEquilibrium`). Assumption, explicit as a
hypothesis: the potential is harmonic at the point, i.e. the sources lie outside a neighbourhood of it.
For finitely many fixed point charges `Q_k` at `a_k` in `ℝ³` (`coulombPotential`, SI form
`Σ_k Q_k/(4π ε₀ ‖x − a_k‖)`) this hypothesis is proved at every `x₀ ≠ a_k`.

**Proof sketch.** Weak maximum principle by perturbation, which covers degenerate critical points
(the Hessian-trace argument alone would only exclude nondegenerate minima). Suppose `f(x₀) < f(y)` for
`0 < ‖y − x₀‖ ≤ r`, with `f` harmonic on the closed ball. Let `m > f(x₀)` be the minimum of `f` on the
sphere of radius `r` and `g = f − c‖· − x₀‖²` with `c = (m − f(x₀))/(2r²) > 0`. Then `g(x₀) = f(x₀)`
while `g ≥ f(x₀) + (m − f(x₀))/2` on the sphere, so `g` attains its minimum over the closed ball at an
interior point `z`, a local minimum. There the second derivative is positive semidefinite (restrict to
lines `t ↦ g(z + t v)` and use Mathlib's one-variable second-derivative test), so `Δg(z) ≥ 0`; but
`Δg(z) = Δf(z) − 2cn = −2cn < 0`. The maximum case follows from `−f`. Harmonicity of `1/‖x − a‖` in
`ℝ³` uses the radial Laplacian `laplacian_radial` proved for NP-05 (Yukawa, mass zero).

**Not covered.** The mean-value property and the strong maximum principle; non-strict (neutral)
equilibria, which do occur (a constant potential); stability in the dynamical (Lyapunov) sense for the
equations of motion; continuous charge distributions; diamagnetic, magnetic, quantum and dynamic
(Paul trap, EL-43) evasions; conductors and dielectrics; the original 1842 argument for inverse-square
forces between several free particles.

Catalogue id EL-19 (propositions EL-19.1 – EL-19.10).
-/

namespace Coelestis.Electromagnetism

open InnerProductSpace Laplacian Filter Topology Set Metric
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
/-- **Second derivative along a line.** For `f` twice continuously differentiable at `y`, the
second derivative of `t ↦ f (y + t v)` at `t = 0` is the second Fréchet derivative `D²f(y)(v, v)`. -/
theorem deriv_deriv_line {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y) (v : E) :
    deriv (deriv fun t : ℝ => f (y + t • v)) 0 = iteratedFDeriv ℝ 2 f y ![v, v] := by
  set L : ℝ →L[ℝ] E := (ContinuousLinearMap.id ℝ ℝ).smulRight v with hL
  set φ : E → ℝ := fun z => f (z + y) with hφdef
  have hφ : ContDiffAt ℝ 2 φ 0 := by
    have hadd : ContDiffAt ℝ 2 (fun z : E => z + y) 0 :=
      (contDiff_id.add contDiff_const).contDiffAt
    have hf' : ContDiffAt ℝ 2 f ((0 : E) + y) := by simpa using hf
    exact hf'.comp 0 hadd
  obtain ⟨u, hu, hφu⟩ := hφ.contDiffOn le_rfl (by simp)
  obtain ⟨U, hUu, hUo, hU0⟩ := _root_.mem_nhds_iff.mp hu
  have hφU := hφu.mono hUu
  have hU0' : L 0 ∈ U := by simpa using hU0
  have hpre : IsOpen (L ⁻¹' U) := hUo.preimage L.continuous
  have key := L.iteratedFDerivWithin_comp_right hφU hUo.uniqueDiffOn hpre.uniqueDiffOn hU0'
    (i := 2) le_rfl
  rw [iteratedFDerivWithin_of_isOpen 2 hpre (show (0 : ℝ) ∈ L ⁻¹' U from hU0'),
    iteratedFDerivWithin_of_isOpen 2 hUo hU0'] at key
  have hfun : (fun t : ℝ => f (y + t • v)) = φ ∘ L := by
    funext t; simp [φ, L, add_comm]
  have h2 : deriv (deriv fun t : ℝ => f (y + t • v)) = iteratedDeriv 2 (fun t : ℝ => f (y + t • v)) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [h2, iteratedDeriv_eq_iteratedFDeriv, hfun, key]
  simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply, map_zero, φ,
    iteratedFDeriv_comp_add_right, zero_add]
  congr 1
  funext i
  fin_cases i <;> simp [L]

omit [FiniteDimensional ℝ E] in
/-- **Second-order necessary condition.** At a local minimum `y` of a function that is `C²` at `y`,
the second derivative is positive semidefinite: `D²f(y)(v, v) ≥ 0` for every direction `v`. -/
theorem iteratedFDeriv_two_nonneg_of_isLocalMin {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y)
    (hMin : IsLocalMin f y) (v : E) : 0 ≤ iteratedFDeriv ℝ 2 f y ![v, v] := by
  rw [← deriv_deriv_line hf v]
  set h : ℝ → ℝ := fun t => f (y + t • v) with hh
  have hcont : Continuous fun t : ℝ => y + t • v := continuous_const.add (continuous_id.smul continuous_const)
  have hhMin : IsLocalMin h 0 := by
    have : IsLocalMin f (y + (0 : ℝ) • v) := by simpa using hMin
    exact IsLocalMin.comp_continuous (g := fun t : ℝ => y + t • v) (b := 0) this hcont.continuousAt
  have hhc : ContinuousAt h 0 := by
    have : ContinuousAt f (y + (0 : ℝ) • v) := by simpa using hf.continuousAt
    exact ContinuousAt.comp (g := f) (f := fun t : ℝ => y + t • v) (x := 0) this hcont.continuousAt
  by_contra hneg
  push Not at hneg
  have hhMax : IsLocalMax h 0 := isLocalMax_of_deriv_deriv_neg hneg hhMin.deriv_eq_zero hhc
  have hconst : h =ᶠ[𝓝 0] fun _ => h 0 := by
    filter_upwards [hhMin, hhMax] with t h1 h2 using le_antisymm h2 h1
  have : deriv (deriv h) 0 = 0 := by
    rw [hconst.deriv.deriv_eq]
    simp
  linarith

/-- At a local minimum of a function that is `C²` there, the Laplacian is nonnegative. -/
theorem laplacian_nonneg_of_isLocalMin {f : E → ℝ} {y : E} (hf : ContDiffAt ℝ 2 f y)
    (hMin : IsLocalMin f y) : 0 ≤ Δ f y := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  exact Finset.sum_nonneg fun i _ => iteratedFDeriv_two_nonneg_of_isLocalMin hf hMin _

omit [FiniteDimensional ℝ E] in
/-- `D²(c ‖· − x₀‖²)(z)(v, v) = 2 c ‖v‖²`. -/
theorem iteratedFDeriv_two_normSq_sub (c : ℝ) (x₀ z v : E) :
    iteratedFDeriv ℝ 2 (fun y : E => c * ‖y - x₀‖ ^ 2) z ![v, v] = 2 * c * ‖v‖ ^ 2 := by
  have hQ : ContDiff ℝ 2 (fun y : E => c * ‖y - x₀‖ ^ 2) :=
    contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))
  rw [← deriv_deriv_line hQ.contDiffAt v]
  have h1 : (fun t : ℝ => c * ‖z + t • v - x₀‖ ^ 2) =
      fun t => c * ‖z - x₀‖ ^ 2 + 2 * c * ⟪z - x₀, v⟫_ℝ * t + c * ‖v‖ ^ 2 * t ^ 2 := by
    funext t
    rw [show z + t • v - x₀ = (z - x₀) + t • v by abel, norm_add_sq_real, norm_smul,
      real_inner_smul_right, Real.norm_eq_abs, mul_pow, sq_abs]
    ring
  have hd : ∀ t : ℝ, HasDerivAt
      (fun t : ℝ => c * ‖z - x₀‖ ^ 2 + 2 * c * ⟪z - x₀, v⟫_ℝ * t + c * ‖v‖ ^ 2 * t ^ 2)
      (2 * c * ⟪z - x₀, v⟫_ℝ + c * ‖v‖ ^ 2 * (2 * t)) t := by
    intro t
    have h := (((hasDerivAt_id' t).const_mul (2 * c * ⟪z - x₀, v⟫_ℝ)).const_add
      (c * ‖z - x₀‖ ^ 2)).add ((hasDerivAt_pow 2 t).const_mul (c * ‖v‖ ^ 2))
    convert h using 1
    norm_num
  have h2 : deriv (fun t : ℝ => c * ‖z + t • v - x₀‖ ^ 2) =
      fun t => 2 * c * ⟪z - x₀, v⟫_ℝ + c * ‖v‖ ^ 2 * (2 * t) := by
    rw [h1]
    funext t
    exact (hd t).deriv
  rw [h2]
  have h3 := (((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_mul (c * ‖v‖ ^ 2)).const_add
    (2 * c * ⟪z - x₀, v⟫_ℝ)
  rw [h3.deriv]
  ring

/-- `Δ (c ‖x − x₀‖²) = 2 c n` on an `n`-dimensional real inner product space. -/
theorem laplacian_normSq_sub (c : ℝ) (x₀ z : E) :
    Δ (fun y : E => c * ‖y - x₀‖ ^ 2) z = 2 * c * Module.finrank ℝ E := by
  rw [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
  simp only [iteratedFDeriv_two_normSq_sub, OrthonormalBasis.norm_eq_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  simp
  ring

/-- **No strict local minimum of a harmonic function.** If `f` is harmonic at `x₀` (`C²` near `x₀`
with vanishing Laplacian there) in a nonzero-dimensional space, then `x₀` is not a strict local
minimum: it is not the case that `f x₀ < f y` for all `y ≠ x₀` near `x₀`. Degenerate critical
points are included. -/
theorem harmonicAt_not_strictLocalMin [Nontrivial E] {f : E → ℝ} {x₀ : E}
    (hf : HarmonicAt f x₀) : ¬ ∀ᶠ y in 𝓝[≠] x₀, f x₀ < f y := by
  intro hStrict
  have hev : ∀ᶠ y in 𝓝 x₀, ContDiffAt ℝ 2 f y ∧ Δ f y = 0 ∧ (y ≠ x₀ → f x₀ < f y) := by
    have h1 := hf.1.eventually (by simp)
    have h3 := eventually_nhdsWithin_iff.mp hStrict
    filter_upwards [h1, hf.2, h3] with y hy1 hy2 hy3
    exact ⟨hy1, by simpa using hy2, fun hne => hy3 hne⟩
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp hev
  set r := ε / 2 with hr
  have hr0 : 0 < r := by positivity
  have hsub : ∀ y ∈ closedBall x₀ r, dist y x₀ < ε := fun y hy => by
    rw [mem_closedBall] at hy; linarith
  have hcontOn : ContinuousOn f (closedBall x₀ r) := fun y hy =>
    (hball (hsub y hy)).1.continuousAt.continuousWithinAt
  obtain ⟨s, hs, hsMin⟩ := (isCompact_sphere x₀ r).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hr0.le) (hcontOn.mono sphere_subset_closedBall)
  have hsx : s ≠ x₀ := by
    intro h; rw [h, mem_sphere, dist_self] at hs; linarith
  have hgap : f x₀ < f s := (hball (hsub s (sphere_subset_closedBall hs))).2.2 hsx
  set c := (f s - f x₀) / (2 * r ^ 2) with hcdef
  have hc : 0 < c := by
    have : 0 < f s - f x₀ := by linarith
    positivity
  have hcr : c * r ^ 2 = (f s - f x₀) / 2 := by
    rw [hcdef]; field_simp
  have hQ : ContDiff ℝ 2 (fun y : E => c * ‖y - x₀‖ ^ 2) :=
    contDiff_const.mul ((contDiff_norm_sq ℝ).comp (contDiff_id.sub contDiff_const))
  set g : E → ℝ := f - fun y : E => c * ‖y - x₀‖ ^ 2 with hgdef
  have hgcont : ContinuousOn g (closedBall x₀ r) := hcontOn.sub hQ.continuous.continuousOn
  obtain ⟨z, hz, hzMin⟩ := (isCompact_closedBall x₀ r).exists_isMinOn
    ⟨x₀, mem_closedBall_self hr0.le⟩ hgcont
  have hzle : g z ≤ f x₀ := by
    have := hzMin (mem_closedBall_self hr0.le)
    simpa [g] using this
  have hzball : z ∈ ball x₀ r := by
    rcases (mem_closedBall.mp hz).lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      have h1 : f s ≤ f z := hsMin (show z ∈ sphere x₀ r from heq)
      have h2 : ‖z - x₀‖ = r := by rw [← dist_eq_norm]; exact heq
      have h3 : g z = f z - c * r ^ 2 := by simp [g, h2]
      linarith
  have hzLocMin : IsLocalMin g z :=
    hzMin.isLocalMin (mem_of_superset (isOpen_ball.mem_nhds hzball) ball_subset_closedBall)
  have hfz := hball (hsub z (ball_subset_closedBall hzball))
  have hgC : ContDiffAt ℝ 2 g z := hfz.1.sub hQ.contDiffAt
  have hlap := laplacian_nonneg_of_isLocalMin hgC hzLocMin
  rw [hgdef, hfz.1.laplacian_sub hQ.contDiffAt, hfz.2.1, laplacian_normSq_sub] at hlap
  have hn : (0 : ℝ) < Module.finrank ℝ E := by exact_mod_cast Module.finrank_pos
  nlinarith

/-- **No strict local maximum of a harmonic function.** -/
theorem harmonicAt_not_strictLocalMax [Nontrivial E] {f : E → ℝ} {x₀ : E}
    (hf : HarmonicAt f x₀) : ¬ ∀ᶠ y in 𝓝[≠] x₀, f y < f x₀ := by
  intro hMax
  apply harmonicAt_not_strictLocalMin hf.neg
  filter_upwards [hMax] with y hy
  simpa using hy

/-- A point `x₀` is a *stable equilibrium* of a test charge `q` in the electrostatic potential `φ`
when it is a strict local minimum of the potential energy `q φ`. -/
def IsStableEquilibrium (q : ℝ) (φ : E → ℝ) (x₀ : E) : Prop :=
  ∀ᶠ y in 𝓝[≠] x₀, q * φ x₀ < q * φ y

/-- **Earnshaw's theorem.** A test charge `q` (of either sign, or zero) has no stable equilibrium at
a point near which the electrostatic potential `φ` is harmonic, i.e. where there is no charge. -/
theorem earnshaw [Nontrivial E] (q : ℝ) {φ : E → ℝ} {x₀ : E} (hφ : HarmonicAt φ x₀) :
    ¬ IsStableEquilibrium q φ x₀ :=
  harmonicAt_not_strictLocalMin (f := fun y => q * φ y) (hφ.const_smul (c := q))

/-- A finite sum of functions harmonic at `x` is harmonic at `x`. -/
theorem harmonicAt_finset_sum {ι : Type*} (s : Finset ι) {g : ι → E → ℝ} {x : E}
    (hHarm : ∀ k ∈ s, HarmonicAt (g k) x) : HarmonicAt (fun y => ∑ k ∈ s, g k y) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    have h := (hHarm k (Finset.mem_insert_self k s)).add
      (ih fun j hj => hHarm j (Finset.mem_insert_of_mem hj))
    convert h using 1
    funext y
    simp [Finset.sum_insert hk]

/-- `Δ (x ↦ c/‖x − a‖) = 0` in `ℝ³` away from `a`. -/
theorem laplacian_inv_norm_sub (c : ℝ) (a : EuclideanSpace ℝ (Fin 3))
    {y : EuclideanSpace ℝ (Fin 3)} (hy : y ≠ a) :
    Δ (fun x : EuclideanSpace ℝ (Fin 3) => c * ‖x - a‖⁻¹) y = 0 := by
  have htrans : Δ (fun x : EuclideanSpace ℝ (Fin 3) => c * ‖x - a‖⁻¹) y =
      Δ (fun x : EuclideanSpace ℝ (Fin 3) => c * ‖x‖⁻¹) (y - a) := by
    simp only [laplacian_eq_iteratedFDeriv_stdOrthonormalBasis]
    simp [iteratedFDeriv_comp_sub' (f := fun x : EuclideanSpace ℝ (Fin 3) => c * ‖x‖⁻¹)]
  rw [htrans]
  have hF : ∀ r : ℝ, 0 < r → HasDerivAt (fun r : ℝ => c * r⁻¹) (c * -(r ^ 2)⁻¹) r :=
    fun r hr => (hasDerivAt_inv hr.ne').const_mul c
  have hF' : ∀ r : ℝ, 0 < r → HasDerivAt (fun r : ℝ => c * -(r ^ 2)⁻¹)
      (c * -(-(↑2 * r ^ (2 - 1) * 1) / (r ^ 2) ^ 2)) r :=
    fun r hr => (((hasDerivAt_id' r).pow 2).inv (pow_ne_zero 2 hr.ne')).neg.const_mul c
  have hya : y - a ≠ 0 := sub_ne_zero.mpr hy
  rw [Coelestis.NuclearPhysics.laplacian_radial (F := fun r : ℝ => c * r⁻¹) hF hF' hya,
    finrank_euclideanSpace_fin]
  have hr : 0 < ‖y - a‖ := norm_pos_iff.mpr hya
  field_simp
  ring

/-- `x ↦ c/‖x − a‖` is harmonic in `ℝ³` away from `a`. -/
theorem harmonicAt_inv_norm_sub (c : ℝ) {a x₀ : EuclideanSpace ℝ (Fin 3)} (hx₀ : x₀ ≠ a) :
    HarmonicAt (fun x : EuclideanSpace ℝ (Fin 3) => c * ‖x - a‖⁻¹) x₀ := by
  refine ⟨?_, ?_⟩
  · have hn : ContDiffAt ℝ 2 (fun x : EuclideanSpace ℝ (Fin 3) => ‖x - a‖) x₀ :=
      (contDiffAt_norm ℝ (sub_ne_zero.mpr hx₀)).comp x₀ (contDiffAt_id.sub contDiffAt_const)
    exact contDiffAt_const.mul (hn.inv (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx₀)))
  · filter_upwards [isOpen_ne.mem_nhds hx₀] with y hy
    exact laplacian_inv_norm_sub c a hy

/-- Electrostatic potential `Σ_k Q_k / (4π ε₀ ‖x − a_k‖)` of point charges `Q_k` at `a_k` in
`ℝ³` (SI units). -/
noncomputable def coulombPotential {N : ℕ} (ε₀ : ℝ) (Q : Fin N → ℝ)
    (a : Fin N → EuclideanSpace ℝ (Fin 3)) (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∑ k, Q k / (4 * Real.pi * ε₀ * ‖x - a k‖)

/-- With positive vacuum permittivity, the potential of finitely many point charges is harmonic at
every point away from them. -/
theorem harmonicAt_coulombPotential {N : ℕ} (ε₀ : ℝ) (hε₀ : 0 < ε₀) (Q : Fin N → ℝ)
    (a : Fin N → EuclideanSpace ℝ (Fin 3)) {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hAway : ∀ k, x₀ ≠ a k) : HarmonicAt (coulombPotential ε₀ Q a) x₀ := by
  have h := harmonicAt_finset_sum (x := x₀) Finset.univ
    (g := fun k x => Q k / (4 * Real.pi * ε₀) * ‖x - a k‖⁻¹)
    fun k _ => harmonicAt_inv_norm_sub _ (hAway k)
  convert h using 1
  funext x
  unfold coulombPotential
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [div_mul_eq_div_div, div_eq_mul_inv]

/-- **Earnshaw's theorem for point charges.** For positive vacuum permittivity, in the field of
finitely many fixed point charges in `ℝ³`, a test charge has no stable equilibrium at any point
other than the charges' positions. -/
theorem earnshaw_coulomb {N : ℕ} (q ε₀ : ℝ) (hε₀ : 0 < ε₀) (Q : Fin N → ℝ)
    (a : Fin N → EuclideanSpace ℝ (Fin 3)) {x₀ : EuclideanSpace ℝ (Fin 3)}
    (hAway : ∀ k, x₀ ≠ a k) : ¬ IsStableEquilibrium q (coulombPotential ε₀ Q a) x₀ :=
  earnshaw q (harmonicAt_coulombPotential ε₀ hε₀ Q a hAway)

end Coelestis.Electromagnetism
