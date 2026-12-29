import Mathlib
import Coelestis.AMOPhysics.DiscreteGrossPitaevskiiGroundState

/-!
# AM-27 · Finite-lattice Gross–Pitaevskii ground state: connected hopping, complex phase, trap

Setting: a nonempty finite lattice `ι`, an arbitrary real site potential `V`, a symmetric
nonnegative hopping matrix `w` whose positive entries connect the lattice, and a repulsive
on-site coupling `g > 0`. Real amplitudes use `discreteGPEnergy` (AM-42). Complex amplitudes
`ψ : ι → ℂ` of unit squared mass `∑ ‖ψ i‖ ^ 2 = 1` use

`discreteGPEnergyComplex V w g ψ = ∑ (V i ‖ψ i‖² + g/2 ‖ψ i‖⁴) - ∑∑ w i j Re (conj (ψ i) ψ j)`,

which equals `discreteGPEnergy` on real amplitudes.

`DiscreteGrossPitaevskiiGroundState` proves uniqueness only up to a real sign and only when
every pair of distinct sites is joined by positive hopping. That excludes the nearest-neighbour
hopping of a finite-difference Laplacian. This module removes both restrictions:

* `discrete_gp_minimizer_connected`: a supplied positive stationary state is the unique real
  minimizer up to sign when the hopping graph is only connected (the density term forces
  `v i ^ 2 = u i ^ 2`, the hopping term forces equal ratios along edges, and connectivity
  carries the common sign across the lattice).
* `discrete_gp_ground_state_unique_connected`: existence, positivity, stationarity and real
  uniqueness up to sign on a connected lattice.
* `discrete_gp_complex_ground_state`: for complex amplitudes the positive ground state is a
  minimizer, and the minimizers are exactly its multiples by a unit complex number (uniqueness
  up to a global phase). Proof: `|ψ|` lowers the energy (`Re (conj a b) ≤ |a| |b|`), so `|ψ|`
  is a real minimizer and equals `u`; equality in the hopping term along each edge gives
  `ψ j u i = ψ i u j`, and connectivity makes `ψ i / u i` constant.
* `discrete_gp_complex_minimizer_stationary`: every complex minimizer solves the complex
  stationary equation `V ψ - w ψ + g |ψ|² ψ = μ ψ`.
* `discrete_gp_harmonic_chain_ground_state`: the same conclusion for the finite-difference
  harmonic trap on `n + 1` grid points with spacing `a` and Dirichlet walls
  (`fdHarmonicPotential`, nearest-neighbour hopping `1 / (2 a²)`, units `ħ = m = 1`).

Not covered: the continuum problem on `ℝ³` (existence in `H¹`, decay and regularity of the
minimizer, the Euler–Lagrange equation as a PDE), convergence of the lattice ground state to the
continuum one as `a → 0` and `n a → ∞`, and the dilute many-body limit.
-/

set_option autoImplicit false

namespace Coelestis.AMOPhysics

open scoped BigOperators ComplexConjugate

variable {ι : Type*} [Fintype ι]

/-- Discrete Gross–Pitaevskii energy with complex amplitudes. The hopping sum runs over
ordered pairs and uses `Re (conj (ψ i) * ψ j)`. -/
noncomputable def discreteGPEnergyComplex (V : ι → ℝ) (w : ι → ι → ℝ) (g : ℝ)
    (ψ : ι → ℂ) : ℝ :=
  (∑ i, (V i * ‖ψ i‖ ^ 2 + g / 2 * ‖ψ i‖ ^ 4)) - ∑ i, ∑ j, w i j * (conj (ψ i) * ψ j).re

/-- Nearest-neighbour hopping of strength `τ` on the chain `0, 1, …, n`. -/
def chainHopping (n : ℕ) (τ : ℝ) (i j : Fin (n + 1)) : ℝ :=
  if (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i then τ else 0

/-- Finite-difference harmonic trap on the grid `x i = a (i - n / 2)`: the diagonal kinetic
term `1 / a²` of `-½ Δ` plus `½ ω² x²` (units `ħ = m = 1`). -/
noncomputable def fdHarmonicPotential (n : ℕ) (a ω : ℝ) (i : Fin (n + 1)) : ℝ :=
  1 / a ^ 2 + ω ^ 2 / 2 * (a * ((i : ℝ) - n / 2)) ^ 2

/-! ### Real amplitudes on a connected lattice -/

/-- A positive stationary state is the unique real minimizer up to sign when the hopping graph
is connected and the on-site coupling is repulsive. -/
theorem discrete_gp_minimizer_connected (V : ι → ℝ) (w : ι → ι → ℝ) (g μ : ℝ)
    (u v : ι → ℝ) (hsymm : ∀ i j, w i j = w j i) (hw : ∀ i j, 0 ≤ w i j)
    (hconnected : ∀ i j, Relation.ReflTransGen (fun a b => 0 < w a b) i j)
    (hg : 0 < g) (hu : ∀ i, 0 < u i) (hMass : ∑ i, v i ^ 2 = ∑ i, u i ^ 2)
    (hStationary : ∀ i, V i * u i - (∑ j, w i j * u j) + g * u i ^ 3 = μ * u i) :
    discreteGPEnergy V w g u ≤ discreteGPEnergy V w g v ∧
      (discreteGPEnergy V w g v = discreteGPEnergy V w g u ↔ v = u ∨ v = -u) := by
  let A (i j : ι) := w i j * (u i * u j) / 2 * (v i / u i - v j / u j) ^ 2
  let B (i : ι) := g / 2 * (v i ^ 2 - u i ^ 2) ^ 2
  have hA (i j : ι) : 0 ≤ A i j :=
    mul_nonneg (div_nonneg (mul_nonneg (hw i j) (mul_nonneg (hu i).le (hu j).le))
      (by norm_num)) (sq_nonneg _)
  have hB (i : ι) : 0 ≤ B i := by
    dsimp [B]
    positivity
  have hAsum (i : ι) : 0 ≤ ∑ j, A i j := Finset.sum_nonneg fun j _ => hA i j
  have hAA : 0 ≤ ∑ i, ∑ j, A i j := Finset.sum_nonneg fun i _ => hAsum i
  have hBB : 0 ≤ ∑ i, B i := Finset.sum_nonneg fun i _ => hB i
  have hgap : discreteGPEnergy V w g v - discreteGPEnergy V w g u =
      (∑ i, ∑ j, A i j) + ∑ i, B i :=
    discrete_gp_energy_gap V w g μ u v hsymm hu hMass hStationary
  refine ⟨sub_nonneg.mp (hgap.symm ▸ add_nonneg hAA hBB), ?_⟩
  constructor
  · intro hEq
    have hAzero : (∑ i, ∑ j, A i j) = 0 := by linarith
    have hBzero : (∑ i, B i) = 0 := by linarith
    have hEdge (i j : ι) (hij : 0 < w i j) : v i / u i = v j / u j := by
      have hRow : (∑ k, A i k) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hAsum k)).mp hAzero i
          (Finset.mem_univ i)
      have hTerm : A i j = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hA i k)).mp hRow j
          (Finset.mem_univ j)
      have hCoeff : 0 < w i j * (u i * u j) / 2 :=
        div_pos (mul_pos hij (mul_pos (hu i) (hu j))) (by norm_num)
      dsimp [A] at hTerm
      have hDiff : v i / u i - v j / u j = 0 := by
        rcases mul_eq_zero.mp hTerm with h | h
        · exact (ne_of_gt hCoeff h).elim
        · nlinarith
      exact sub_eq_zero.mp hDiff
    classical
    by_cases hI : Nonempty ι
    · let i₀ := Classical.choice hI
      have hRatio (i : ι) : v i / u i = v i₀ / u i₀ := by
        induction hconnected i₀ i with
        | refl => rfl
        | tail _ hbc ih => exact (hEdge _ _ hbc).symm.trans ih
      have hTerm : B i₀ = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hB k)).mp hBzero i₀
          (Finset.mem_univ i₀)
      have hDensity : v i₀ ^ 2 = u i₀ ^ 2 := by
        dsimp [B] at hTerm
        rcases mul_eq_zero.mp hTerm with h | h
        · linarith
        · have hDensityZero : v i₀ ^ 2 - u i₀ ^ 2 = 0 := by nlinarith
          linarith
      have hSign : v i₀ = u i₀ ∨ v i₀ = -u i₀ := by
        have hProduct : (v i₀ - u i₀) * (v i₀ + u i₀) = 0 := by nlinarith
        exact (mul_eq_zero.mp hProduct).imp sub_eq_zero.mp eq_neg_of_add_eq_zero_left
      rcases hSign with h | h
      · left
        funext i
        apply (div_eq_one_iff_eq (ne_of_gt (hu i))).mp
        rw [hRatio i, h, div_self (ne_of_gt (hu i₀))]
      · right
        funext i
        have hi := hRatio i
        rw [h, neg_div, div_self (ne_of_gt (hu i₀))] at hi
        simpa using (div_eq_iff (ne_of_gt (hu i))).mp hi
    · exact Or.inl (funext fun i => False.elim (hI ⟨i⟩))
  · rintro (rfl | rfl)
    · rfl
    · simp [discreteGPEnergy, show Even (4 : ℕ) from ⟨2, rfl⟩]

/-- On a connected finite lattice with repulsive coupling, the GP ground state exists, is strictly
positive and stationary, and every normalized real minimizer equals it up to an overall sign. -/
theorem discrete_gp_ground_state_unique_connected [Nonempty ι]
    (V : ι → ℝ) (w : ι → ι → ℝ) (g : ℝ)
    (hsymm : ∀ i j, w i j = w j i) (hw : ∀ i j, 0 ≤ w i j)
    (hconnected : ∀ i j, Relation.ReflTransGen (fun a b => 0 < w a b) i j) (hg : 0 < g) :
    ∃ u : ι → ℝ, (∀ i, 0 < u i) ∧ ∑ i, u i ^ 2 = 1 ∧
      (∃ μ : ℝ, ∀ i, V i * u i - (∑ j, w i j * u j) + g * u i ^ 3 = μ * u i) ∧
      ∀ v : ι → ℝ, ∑ i, v i ^ 2 = 1 →
        discreteGPEnergy V w g u ≤ discreteGPEnergy V w g v ∧
          (discreteGPEnergy V w g v = discreteGPEnergy V w g u ↔ v = u ∨ v = -u) := by
  obtain ⟨u, hpos, hu, -, μ, hstat⟩ :=
    discrete_gp_positive_ground_state_exists V w g hsymm hw hconnected
  refine ⟨u, hpos, hu, ⟨μ, hstat⟩, fun v hv => ?_⟩
  exact discrete_gp_minimizer_connected V w g μ u v hsymm hw hconnected hg hpos
    (by rw [hv, hu]) hstat

/-! ### Complex amplitudes -/

/-- On real amplitudes the complex energy is the real energy. -/
lemma discreteGPEnergyComplex_ofReal (V : ι → ℝ) (w : ι → ι → ℝ) (g : ℝ) (v : ι → ℝ) :
    discreteGPEnergyComplex V w g (fun i => (v i : ℂ)) = discreteGPEnergy V w g v := by
  have h4 : ∀ x : ℝ, |x| ^ 4 = x ^ 4 := fun x => by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, pow_mul, sq_abs]
  have hre : ∀ i j, (conj (v i : ℂ) * (v j : ℂ)).re = v i * v j := fun i j => by
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  simp only [discreteGPEnergyComplex, discreteGPEnergy, Complex.norm_real, Real.norm_eq_abs,
    sq_abs, h4, hre, mul_assoc]

/-- Multiplying every amplitude by a unit complex number leaves the energy unchanged. -/
lemma discreteGPEnergyComplex_phase (V : ι → ℝ) (w : ι → ι → ℝ) (g : ℝ) (ψ : ι → ℂ)
    (c : ℂ) (hc : ‖c‖ = 1) :
    discreteGPEnergyComplex V w g (fun i => c * ψ i) = discreteGPEnergyComplex V w g ψ := by
  have hcc : conj c * c = 1 := by
    rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, hc]
    norm_num
  have hprod : ∀ i j, conj (c * ψ i) * (c * ψ j) = conj (ψ i) * ψ j := fun i j => by
    rw [map_mul]
    linear_combination (conj (ψ i) * ψ j) * hcc
  simp only [discreteGPEnergyComplex, norm_mul, hc, one_mul, hprod]

/-- Replacing complex amplitudes by their moduli does not raise the energy. -/
lemma discreteGPEnergy_norm_le (V : ι → ℝ) (w : ι → ι → ℝ) (g : ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (ψ : ι → ℂ) :
    discreteGPEnergy V w g (fun i => ‖ψ i‖) ≤ discreteGPEnergyComplex V w g ψ := by
  simp only [discreteGPEnergy, discreteGPEnergyComplex]
  have h : ∑ i, ∑ j, w i j * (conj (ψ i) * ψ j).re ≤ ∑ i, ∑ j, w i j * ‖ψ i‖ * ‖ψ j‖ := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hw i j)
    calc (conj (ψ i) * ψ j).re ≤ ‖conj (ψ i) * ψ j‖ := Complex.re_le_norm _
      _ = ‖ψ i‖ * ‖ψ j‖ := by rw [norm_mul, Complex.norm_conj]
  linarith

/-- Equality in the modulus bound forces `Re (conj (ψ i) ψ j) = |ψ i| |ψ j|` on every edge. -/
lemma discreteGPEnergy_norm_eq_edge (V : ι → ℝ) (w : ι → ι → ℝ) (g : ℝ)
    (hw : ∀ i j, 0 ≤ w i j) (ψ : ι → ℂ)
    (hEq : discreteGPEnergyComplex V w g ψ = discreteGPEnergy V w g (fun i => ‖ψ i‖))
    (i j : ι) (hij : 0 < w i j) : (conj (ψ i) * ψ j).re = ‖ψ i‖ * ‖ψ j‖ := by
  let D (i j : ι) := w i j * (‖ψ i‖ * ‖ψ j‖ - (conj (ψ i) * ψ j).re)
  have hD (i j : ι) : 0 ≤ D i j := by
    refine mul_nonneg (hw i j) (sub_nonneg.mpr ?_)
    calc (conj (ψ i) * ψ j).re ≤ ‖conj (ψ i) * ψ j‖ := Complex.re_le_norm _
      _ = ‖ψ i‖ * ‖ψ j‖ := by rw [norm_mul, Complex.norm_conj]
  have hDsum : ∑ i, ∑ j, D i j = 0 := by
    have hsplit : ∑ i, ∑ j, D i j =
        (∑ i, ∑ j, w i j * ‖ψ i‖ * ‖ψ j‖) - ∑ i, ∑ j, w i j * (conj (ψ i) * ψ j).re := by
      simp only [D, mul_sub, ← Finset.sum_sub_distrib, mul_assoc]
    simp only [discreteGPEnergy, discreteGPEnergyComplex] at hEq
    rw [hsplit]
    linarith
  have hRow : ∑ k, D i k = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun a _ => Finset.sum_nonneg fun b _ => hD a b)).mp
      hDsum i (Finset.mem_univ i)
  have hTerm : D i j = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hD i b)).mp hRow j (Finset.mem_univ j)
  rcases mul_eq_zero.mp hTerm with h | h
  · exact (hij.ne' h).elim
  · linarith

/-- Two complex amplitudes with prescribed moduli `r`, `s` and `Re (conj z₁ z₂) = r s` are
proportional: `z₂ r = z₁ s`. -/
lemma complex_aligned_of_re_eq {z₁ z₂ : ℂ} {r s : ℝ} (h₁ : ‖z₁‖ = r) (h₂ : ‖z₂‖ = s)
    (hre : (conj z₁ * z₂).re = r * s) : z₂ * (r : ℂ) = z₁ * (s : ℂ) := by
  have e₁ : z₁.re ^ 2 + z₁.im ^ 2 = r ^ 2 := by
    rw [← h₁, Complex.sq_norm, Complex.normSq_apply]
    ring
  have e₂ : z₂.re ^ 2 + z₂.im ^ 2 = s ^ 2 := by
    rw [← h₂, Complex.sq_norm, Complex.normSq_apply]
    ring
  have e₃ : z₁.re * z₂.re + z₁.im * z₂.im = r * s := by
    rw [← hre]
    simp [Complex.mul_re]
  have hsum : (z₂.re * r - z₁.re * s) ^ 2 + (z₂.im * r - z₁.im * s) ^ 2 = 0 := by
    linear_combination r ^ 2 * e₂ + s ^ 2 * e₁ - 2 * r * s * e₃
  have hx := sq_nonneg (z₂.re * r - z₁.re * s)
  have hy := sq_nonneg (z₂.im * r - z₁.im * s)
  have hre0 : z₂.re * r - z₁.re * s = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
    (by linarith)
  have him0 : z₂.im * r - z₁.im * s = 0 := pow_eq_zero_iff (n := 2) (by norm_num) |>.mp
    (by linarith)
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    linarith
  · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero]
    linarith

/-- On a connected finite lattice with repulsive coupling, the positive GP ground state minimizes
the complex energy at unit mass, and the complex minimizers are exactly its multiples by a unit
complex number: uniqueness up to a global phase. -/
theorem discrete_gp_complex_ground_state [Nonempty ι]
    (V : ι → ℝ) (w : ι → ι → ℝ) (g : ℝ)
    (hsymm : ∀ i j, w i j = w j i) (hw : ∀ i j, 0 ≤ w i j)
    (hconnected : ∀ i j, Relation.ReflTransGen (fun a b => 0 < w a b) i j) (hg : 0 < g) :
    ∃ u : ι → ℝ, (∀ i, 0 < u i) ∧ ∑ i, u i ^ 2 = 1 ∧
      (∃ μ : ℝ, ∀ i, V i * u i - (∑ j, w i j * u j) + g * u i ^ 3 = μ * u i) ∧
      ∀ ψ : ι → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 →
        discreteGPEnergyComplex V w g (fun i => (u i : ℂ)) ≤ discreteGPEnergyComplex V w g ψ ∧
          (discreteGPEnergyComplex V w g ψ =
              discreteGPEnergyComplex V w g (fun i => (u i : ℂ)) ↔
            ∃ c : ℂ, ‖c‖ = 1 ∧ ψ = fun i => c * (u i : ℂ)) := by
  obtain ⟨u, hpos, hu, ⟨μ, hstat⟩, hreal⟩ :=
    discrete_gp_ground_state_unique_connected V w g hsymm hw hconnected hg
  refine ⟨u, hpos, hu, ⟨μ, hstat⟩, fun ψ hψ => ?_⟩
  rw [discreteGPEnergyComplex_ofReal]
  have hmod := hreal (fun i => ‖ψ i‖) hψ
  have hle : discreteGPEnergy V w g u ≤ discreteGPEnergyComplex V w g ψ :=
    hmod.1.trans (discreteGPEnergy_norm_le V w g hw ψ)
  refine ⟨hle, ?_, ?_⟩
  · intro hEq
    have hnorm := discreteGPEnergy_norm_le V w g hw ψ
    have hEa : discreteGPEnergy V w g (fun i => ‖ψ i‖) = discreteGPEnergy V w g u :=
      le_antisymm (hnorm.trans hEq.le) hmod.1
    have hEc : discreteGPEnergyComplex V w g ψ = discreteGPEnergy V w g (fun i => ‖ψ i‖) := by
      rw [hEq, hEa]
    have hAbs : ∀ i, ‖ψ i‖ = u i := by
      rcases hmod.2.mp hEa with h | h
      · exact fun i => congrFun h i
      · obtain ⟨i₀⟩ := ‹Nonempty ι›
        have hi := congrFun h i₀
        simp only [Pi.neg_apply] at hi
        linarith [norm_nonneg (ψ i₀), hpos i₀]
    have hEdge (i j : ι) (hij : 0 < w i j) : ψ j * (u i : ℂ) = ψ i * (u j : ℂ) := by
      have hre := discreteGPEnergy_norm_eq_edge V w g hw ψ hEc i j hij
      rw [hAbs i, hAbs j] at hre
      exact complex_aligned_of_re_eq (hAbs i) (hAbs j) hre
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hu0 : (u i₀ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos i₀).ne'
    refine ⟨ψ i₀ / (u i₀ : ℂ), ?_, ?_⟩
    · rw [norm_div, hAbs i₀, Complex.norm_of_nonneg (hpos i₀).le, div_self (hpos i₀).ne']
    · funext i
      induction hconnected i₀ i with
      | refl => exact (div_mul_cancel₀ _ hu0).symm
      | @tail b c _ hbc ih =>
        have hub : (u b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos b).ne'
        apply mul_right_cancel₀ hub
        rw [hEdge b c hbc, ih]
        ring
  · rintro ⟨c, hc, rfl⟩
    rw [discreteGPEnergyComplex_phase V w g _ c hc, discreteGPEnergyComplex_ofReal]

/-- On a connected finite lattice with repulsive coupling, every complex minimizer of the energy
at unit mass solves the complex stationary GP equation with a real chemical potential. -/
theorem discrete_gp_complex_minimizer_stationary [Nonempty ι]
    (V : ι → ℝ) (w : ι → ι → ℝ) (g : ℝ)
    (hsymm : ∀ i j, w i j = w j i) (hw : ∀ i j, 0 ≤ w i j)
    (hconnected : ∀ i j, Relation.ReflTransGen (fun a b => 0 < w a b) i j) (hg : 0 < g)
    (ψ : ι → ℂ) (hψ : ∑ i, ‖ψ i‖ ^ 2 = 1)
    (hmin : IsMinOn (discreteGPEnergyComplex V w g) {φ : ι → ℂ | ∑ i, ‖φ i‖ ^ 2 = 1} ψ) :
    ∃ μ : ℝ, ∀ i, (V i : ℂ) * ψ i - (∑ j, (w i j : ℂ) * ψ j) + (g * ‖ψ i‖ ^ 2 : ℝ) * ψ i =
      (μ : ℂ) * ψ i := by
  obtain ⟨u, hpos, hu, ⟨μ, hstat⟩, hmin'⟩ :=
    discrete_gp_complex_ground_state V w g hsymm hw hconnected hg
  have huMass : ∑ i, ‖(u i : ℂ)‖ ^ 2 = 1 := by
    simpa [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hu
  have hle := (isMinOn_iff.mp hmin) _ huMass
  obtain ⟨c, hc, rfl⟩ := ((hmin' ψ hψ).2).mp (le_antisymm hle (hmin' ψ hψ).1)
  refine ⟨μ, fun i => ?_⟩
  have hnorm : ‖c * (u i : ℂ)‖ = u i := by
    rw [norm_mul, hc, one_mul, Complex.norm_of_nonneg (hpos i).le]
  have hsum : ∑ j, (w i j : ℂ) * (c * (u j : ℂ)) = c * ((∑ j, w i j * u j : ℝ) : ℂ) := by
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hs : ((V i * u i - (∑ j, w i j * u j) + g * u i ^ 3 : ℝ) : ℂ) = ((μ * u i : ℝ) : ℂ) := by
    rw [hstat i]
  push_cast at hs
  rw [hnorm, hsum]
  push_cast
  linear_combination c * hs

/-! ### Finite-difference harmonic trap -/

/-- Positive nearest-neighbour hopping connects the chain `0, 1, …, n`. -/
lemma chainHopping_connected (n : ℕ) (τ : ℝ) (hτ : 0 < τ) (i j : Fin (n + 1)) :
    Relation.ReflTransGen (fun a b => 0 < chainHopping n τ a b) i j := by
  have hedge : ∀ k (hk : k + 1 < n + 1),
      0 < chainHopping n τ ⟨k, by omega⟩ ⟨k + 1, hk⟩ ∧
        0 < chainHopping n τ ⟨k + 1, hk⟩ ⟨k, by omega⟩ := by
    intro k hk
    simp [chainHopping, hτ]
  have hup : ∀ k (hk : k < n + 1),
      Relation.ReflTransGen (fun a b => 0 < chainHopping n τ a b) ⟨0, by omega⟩ ⟨k, hk⟩ ∧
        Relation.ReflTransGen (fun a b => 0 < chainHopping n τ a b) ⟨k, hk⟩ ⟨0, by omega⟩ := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨Relation.ReflTransGen.refl, Relation.ReflTransGen.refl⟩
    | succ k ih =>
      intro hk
      obtain ⟨h₁, h₂⟩ := ih (by omega)
      obtain ⟨e₁, e₂⟩ := hedge k hk
      exact ⟨h₁.tail e₁, Relation.ReflTransGen.head e₂ h₂⟩
  exact (hup i.1 i.2).2.trans (hup j.1 j.2).1

/-- Finite-difference harmonic trap with Dirichlet walls and repulsive coupling: the positive
lattice ground state exists, is stationary, and is the unique complex minimizer at unit mass up to
a global phase. -/
theorem discrete_gp_harmonic_chain_ground_state (n : ℕ) (a ω g : ℝ) (ha : a ≠ 0)
    (hg : 0 < g) :
    ∃ u : Fin (n + 1) → ℝ, (∀ i, 0 < u i) ∧ ∑ i, u i ^ 2 = 1 ∧
      (∃ μ : ℝ, ∀ i, fdHarmonicPotential n a ω i * u i -
          (∑ j, chainHopping n (1 / (2 * a ^ 2)) i j * u j) + g * u i ^ 3 = μ * u i) ∧
      ∀ ψ : Fin (n + 1) → ℂ, ∑ i, ‖ψ i‖ ^ 2 = 1 →
        discreteGPEnergyComplex (fdHarmonicPotential n a ω) (chainHopping n (1 / (2 * a ^ 2))) g
            (fun i => (u i : ℂ)) ≤
          discreteGPEnergyComplex (fdHarmonicPotential n a ω)
            (chainHopping n (1 / (2 * a ^ 2))) g ψ ∧
          (discreteGPEnergyComplex (fdHarmonicPotential n a ω)
                (chainHopping n (1 / (2 * a ^ 2))) g ψ =
              discreteGPEnergyComplex (fdHarmonicPotential n a ω)
                (chainHopping n (1 / (2 * a ^ 2))) g (fun i => (u i : ℂ)) ↔
            ∃ c : ℂ, ‖c‖ = 1 ∧ ψ = fun i => c * (u i : ℂ)) := by
  have hτ : 0 < 1 / (2 * a ^ 2) := by positivity
  refine discrete_gp_complex_ground_state _ _ g ?_ ?_ (chainHopping_connected n _ hτ) hg
  · intro i j
    simp only [chainHopping, or_comm]
  · intro i j
    simp only [chainHopping]
    split_ifs <;> linarith

end Coelestis.AMOPhysics
