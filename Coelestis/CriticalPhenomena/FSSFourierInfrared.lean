import Mathlib
import Coelestis.CriticalPhenomena.FSSGaussianDominationInfrared

/-!
# CP-18 · Fourier-space infrared bound on the periodic box

**Theory.** Fröhlich–Simon–Spencer infrared bound in momentum space for a nearest-neighbour
N-vector type model on a finite periodic box. For a nonzero momentum `p` and a spin
component `k₀`, the cosine and sine Fourier modes of `σ^{k₀}` have second moments bounded by
`(2/β)/λ_p` times the squared norm of the mode, and the complex Fourier amplitude obeys
`E |Σ_x e^{iθ_p(x)} σ_x^{k₀}|² ≤ (2/β)/λ_p · |V|`.

**Setting and assumptions.** Vertex set `V = (ZMod L)^d` with `L` even and nonzero; coupling
`fssFITorusCoupling β` (`β` on nearest-neighbour pairs `y - x = ±e_i`, `0` otherwise) with
`β > 0`; a single-spin space `S` with a finite nonzero a priori measure `μ₀`; a measurable
spin map `σ : S → ℝ^N` with bounded components. The Gibbs measure `fssFIGibbsMeasure` and the
coupling repeat, under new names and with identical bodies, the definitions of
`FSSGaussianDomination`.

**Conventions.** The phase of `x` at momentum `p` is `θ_p(x) = 2π ⟨p, x⟩.val / L` with
`⟨p, x⟩ = Σ_j p_j x_j ∈ ZMod L`, so it is well defined on the torus. Bonds are oriented pairs
`(x, y)` with `y - x = ±e_i`, as subtype elements; for `L > 2` each unordered pair is counted
twice, for `L = 2` (where `e_i = -e_i`) once. The eigenvalue `fssFIEigenvalue p` is the sum
of `2(1 - cos θ_p(z))` over the neighbour displacements `z`; for `L > 2` it equals
`4 Σ_j (1 - cos(2π p_j.val / L))`, so that `(2/β)/λ_p = 1/(β Σ_j 2(1 - cos(2π p_j/L)))`.

**Results.**
* `fssFICosMode_shift`, `fssFISinMode_shift`: `u(x+z) + u(x-z) = 2 cos θ_p(z) u(x)`.
* `fssFITorusBond_weakForm`: such translation eigenfunctions satisfy the weak eigen-equation
  of the oriented-bond Laplacian with eigenvalue `Σ_{z neighbour} 2(1 - c z)`.
* `fssFICosMode_weakForm`, `fssFISinMode_weakForm`: cosine and sine modes are weak
  eigenmodes with eigenvalue `fssFIEigenvalue p`.
* `fssFIEigenvalue_pos`: `λ_p > 0` for `p ≠ 0`.
* `fssFIEigenvalue_eq_of_two_lt`: the closed form of `λ_p` for `L > 2`.
* `fssTorusGibbs_cosModeSecondMoment_le`, `fssTorusGibbs_sinModeSecondMoment_le`: the real
  mode bounds `E[(Σ_x u_x σ_x^{k₀})²] ≤ (2/β)/λ_p Σ_x u_x²`.
* `fssTorusGibbs_fourierSecondMoment_le`: the complex form with right side
  `(2/β)/λ_p · |V|`.

**Proof sketch.** Additivity of `⟨p, ·⟩` and periodicity of `cos`, `sin` give
`cos θ(a + b) = cos(θ a + θ b)`, hence the shift identities. Writing the bond sum as
`Σ_z Σ_x` over neighbour displacements and summing by parts turns the weak form into
`Σ_x v_x (2u_x - u_{x+z} - u_{x-z})`. The second-moment bounds are the eigenmode bound of the
Gaussian-domination glue (`fssTorusGibbs_modeSecondMoment_le`). When a mode vanishes
identically (the sine mode when `2p = 0`) the bound holds with right side `0`.

**Not covered.** The two-point function `Ĝ(p)` as a function of the translation-invariant
correlation, odd `L`, the zero mode `p = 0`, unbounded spins, the thermodynamic limit,
the infrared sum rule and long-range order.

Catalogue: CP-18.
-/

set_option autoImplicit false

open MeasureTheory

namespace Coelestis.CriticalPhenomena

variable {d L : ℕ}

/-- Inhomogeneous Gibbs integral, identical to `fssGDGibbsIntegral`. -/
noncomputable def fssFIGibbsIntegral {V S : Type*} [Fintype V] [MeasurableSpace S]
    (μ₀ : Measure S) {N : ℕ} (σ : S → Fin N → ℝ) (J : V → V → ℝ) (h : V → Fin N → ℝ) : ℝ :=
  ∫ ω : V → S, Real.exp (-(1 / 4 : ℝ) * ∑ x, ∑ y, J x y *
      ∑ k, ((σ (ω x) k - h x k) - (σ (ω y) k - h y k)) ^ 2) ∂(Measure.pi fun _ => μ₀)

open Classical in
/-- Nearest-neighbour coupling on `(ZMod L)^d`, identical to `fssGDTorusCoupling`. -/
noncomputable def fssFITorusCoupling {d L : ℕ} (β : ℝ) (x y : Fin d → ZMod L) : ℝ :=
  if ∃ i, y - x = Pi.single i 1 ∨ x - y = Pi.single i 1 then β else 0

/-- Normalised Gibbs measure, identical to `fssGDGibbsMeasure`. -/
noncomputable def fssFIGibbsMeasure {V S : Type*} [Fintype V] [MeasurableSpace S]
    (μ₀ : Measure S) {N : ℕ} (σ : S → Fin N → ℝ) (J : V → V → ℝ) : Measure (V → S) :=
  (Measure.pi fun _ => μ₀).withDensity fun ω => ENNReal.ofReal
    (Real.exp (-(1 / 4 : ℝ) * ∑ x, ∑ y, J x y * ∑ k, (σ (ω x) k - σ (ω y) k) ^ 2) /
      fssFIGibbsIntegral μ₀ σ J 0)

/-- Oriented nearest-neighbour bonds `(x, y)`, `y - x = ±e_i`, identical to `fssGDTorusBond`. -/
abbrev fssFITorusBond (d L : ℕ) : Type :=
  {p : (Fin d → ZMod L) × (Fin d → ZMod L) //
    ∃ i, p.2 - p.1 = Pi.single i 1 ∨ p.1 - p.2 = Pi.single i 1}

/-- The pairing `⟨p, x⟩ = Σ_j p_j x_j` in `ZMod L`. -/
def fssFIPairing (p x : Fin d → ZMod L) : ZMod L := ∑ j, p j * x j

/-- The angle `2π a.val / L` of a residue `a : ZMod L`. -/
noncomputable def fssFIAngle (a : ZMod L) : ℝ := 2 * Real.pi * (a.val : ℝ) / L

/-- Cosine Fourier mode `x ↦ cos(2π ⟨p, x⟩.val / L)`. -/
noncomputable def fssFICosMode (p : Fin d → ZMod L) (x : Fin d → ZMod L) : ℝ :=
  Real.cos (fssFIAngle (fssFIPairing p x))

/-- Sine Fourier mode `x ↦ sin(2π ⟨p, x⟩.val / L)`. -/
noncomputable def fssFISinMode (p : Fin d → ZMod L) (x : Fin d → ZMod L) : ℝ :=
  Real.sin (fssFIAngle (fssFIPairing p x))

open Classical in
/-- Eigenvalue of the oriented-bond Laplacian at momentum `p`: the sum of
`2(1 - cos θ_p(z))` over the neighbour displacements `z = ±e_i`. -/
noncomputable def fssFIEigenvalue [NeZero L] (p : Fin d → ZMod L) : ℝ :=
  ∑ z : Fin d → ZMod L, if ∃ i, z = Pi.single i 1 ∨ -z = Pi.single i 1 then
    2 * (1 - Real.cos (fssFIAngle (fssFIPairing p z))) else 0

private theorem fssFIAngle_add [NeZero L] (a b : ZMod L) :
    ∃ n : ℕ, fssFIAngle (a + b) = fssFIAngle a + fssFIAngle b - n * (2 * Real.pi) := by
  refine ⟨(a.val + b.val) / L, ?_⟩
  have hL : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne L)
  have hdiv := Nat.mod_add_div (a.val + b.val) L
  have : ((a + b).val : ℝ) = a.val + b.val - L * ((a.val + b.val) / L : ℕ) := by
    rw [ZMod.val_add]
    have := congrArg (fun n : ℕ => (n : ℝ)) hdiv
    push_cast at this
    linarith
  unfold fssFIAngle
  rw [this]
  field_simp

private theorem fssFI_cos_add [NeZero L] (a b : ZMod L) :
    Real.cos (fssFIAngle (a + b)) = Real.cos (fssFIAngle a + fssFIAngle b) := by
  obtain ⟨n, hn⟩ := fssFIAngle_add a b
  rw [hn, Real.cos_sub_nat_mul_two_pi]

private theorem fssFI_sin_add [NeZero L] (a b : ZMod L) :
    Real.sin (fssFIAngle (a + b)) = Real.sin (fssFIAngle a + fssFIAngle b) := by
  obtain ⟨n, hn⟩ := fssFIAngle_add a b
  rw [hn, Real.sin_sub_nat_mul_two_pi]

private theorem fssFIAngle_neg [NeZero L] (a : ZMod L) :
    ∃ n : ℕ, fssFIAngle (-a) = -fssFIAngle a + n * (2 * Real.pi) := by
  obtain ⟨n, hn⟩ := fssFIAngle_add a (-a)
  refine ⟨n, ?_⟩
  have h0 : fssFIAngle (0 : ZMod L) = 0 := by simp [fssFIAngle]
  rw [add_neg_cancel, h0] at hn
  linarith

private theorem fssFI_cos_neg [NeZero L] (a : ZMod L) :
    Real.cos (fssFIAngle (-a)) = Real.cos (fssFIAngle a) := by
  obtain ⟨n, hn⟩ := fssFIAngle_neg a
  rw [hn, Real.cos_add_nat_mul_two_pi, Real.cos_neg]

private theorem fssFI_sin_neg [NeZero L] (a : ZMod L) :
    Real.sin (fssFIAngle (-a)) = -Real.sin (fssFIAngle a) := by
  obtain ⟨n, hn⟩ := fssFIAngle_neg a
  rw [hn, Real.sin_add_nat_mul_two_pi, Real.sin_neg]

private theorem fssFIPairing_add (p x z : Fin d → ZMod L) :
    fssFIPairing p (x + z) = fssFIPairing p x + fssFIPairing p z := by
  simp [fssFIPairing, mul_add, Finset.sum_add_distrib]

private theorem fssFIPairing_sub (p x z : Fin d → ZMod L) :
    fssFIPairing p (x - z) = fssFIPairing p x + -fssFIPairing p z := by
  simp [fssFIPairing, sub_eq_add_neg, mul_add, Finset.sum_add_distrib, Finset.sum_neg_distrib]

/-- Shift identity of the cosine mode: `u(x+z) + u(x-z) = 2 cos θ_p(z) u(x)`. -/
theorem fssFICosMode_shift [NeZero L] (p x z : Fin d → ZMod L) :
    fssFICosMode p (x + z) + fssFICosMode p (x - z) =
      2 * Real.cos (fssFIAngle (fssFIPairing p z)) * fssFICosMode p x := by
  unfold fssFICosMode
  rw [fssFIPairing_add, fssFIPairing_sub, fssFI_cos_add, fssFI_cos_add, Real.cos_add,
    Real.cos_add, fssFI_cos_neg, fssFI_sin_neg]
  ring

/-- Shift identity of the sine mode: `u(x+z) + u(x-z) = 2 cos θ_p(z) u(x)`. -/
theorem fssFISinMode_shift [NeZero L] (p x z : Fin d → ZMod L) :
    fssFISinMode p (x + z) + fssFISinMode p (x - z) =
      2 * Real.cos (fssFIAngle (fssFIPairing p z)) * fssFISinMode p x := by
  unfold fssFISinMode
  rw [fssFIPairing_add, fssFIPairing_sub, fssFI_sin_add, fssFI_sin_add, Real.sin_add,
    Real.sin_add, fssFI_cos_neg, fssFI_sin_neg]
  ring

private theorem fssFI_translate_sum [NeZero L] (u v : (Fin d → ZMod L) → ℝ) (c : ℝ)
    (z : Fin d → ZMod L) (hShift : ∀ x, u (x + z) + u (x - z) = 2 * c * u x) :
    (∑ x, (u (x + z) - u x) * (v (x + z) - v x)) = 2 * (1 - c) * ∑ x, u x * v x := by
  have h1 : (∑ x, u (x + z) * v (x + z)) = ∑ x, u x * v x :=
    Equiv.sum_comp (Equiv.addRight z) (fun x => u x * v x)
  have h2 : (∑ x, u x * v (x + z)) = ∑ x, u (x - z) * v x := by
    rw [← Equiv.sum_comp (Equiv.subRight z) (fun x => u x * v (x + z))]
    simp
  have h3 : (∑ x, (u (x + z) - u x) * (v (x + z) - v x)) =
      (∑ x, u (x + z) * v (x + z)) + ∑ x, (u x * v x - u (x + z) * v x - u x * v (x + z)) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [h3, h1, Finset.sum_sub_distrib, Finset.sum_sub_distrib, h2, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have := hShift x
  linear_combination (-(v x)) * this

/-- A translation eigenfunction (`u(x+z) + u(x-z) = 2 c(z) u(x)`) satisfies the weak
eigen-equation of the oriented-bond Laplacian, with eigenvalue `Σ_{z = ±e_i} 2(1 - c z)`. -/
theorem fssFITorusBond_weakForm [NeZero L] (u : (Fin d → ZMod L) → ℝ)
    (c : (Fin d → ZMod L) → ℝ)
    (hShift : ∀ x z, u (x + z) + u (x - z) = 2 * c z * u x) (v : (Fin d → ZMod L) → ℝ) :
    (∑ e : fssFITorusBond d L, (u e.1.2 - u e.1.1) * (v e.1.2 - v e.1.1)) =
      (∑ z : Fin d → ZMod L, if ∃ i, z = Pi.single i 1 ∨ -z = Pi.single i 1 then
        2 * (1 - c z) else 0) * ∑ x, u x * v x := by
  classical
  rw [Finset.sum_mul]
  have hP : ∀ x z : Fin d → ZMod L, ((∃ i, (x, x + z).2 - (x, x + z).1 = Pi.single i 1 ∨
      (x, x + z).1 - (x, x + z).2 = Pi.single i 1) ↔
      ∃ i, z = Pi.single i 1 ∨ -z = Pi.single i 1) := by
    intro x z
    simp only [add_sub_cancel_left, sub_add_cancel_left]
  rw [← Finset.sum_subtype (Finset.univ.filter fun q : (Fin d → ZMod L) × (Fin d → ZMod L) =>
      ∃ i, q.2 - q.1 = Pi.single i 1 ∨ q.1 - q.2 = Pi.single i 1) (by simp)
      (fun q => (u q.2 - u q.1) * (v q.2 - v q.1)),
    Finset.sum_filter, Fintype.sum_prod_type]
  rw [Finset.sum_congr rfl fun x _ => (Equiv.sum_comp (Equiv.addLeft x) _).symm]
  simp only [Equiv.coe_addLeft]
  simp only [hP]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  split_ifs with hz
  · exact fssFI_translate_sum u v (c z) z fun x => hShift x z
  · simp


/-- The cosine mode is a weak eigenmode of the oriented-bond Laplacian with eigenvalue `λ_p`. -/
theorem fssFICosMode_weakForm [NeZero L] (p : Fin d → ZMod L) (v : (Fin d → ZMod L) → ℝ) :
    (∑ e : fssFITorusBond d L,
        (fssFICosMode p e.1.2 - fssFICosMode p e.1.1) * (v e.1.2 - v e.1.1)) =
      fssFIEigenvalue p * ∑ x, fssFICosMode p x * v x := by
  unfold fssFIEigenvalue
  convert fssFITorusBond_weakForm (fssFICosMode p) _ (fssFICosMode_shift p) v

/-- The sine mode is a weak eigenmode of the oriented-bond Laplacian with eigenvalue `λ_p`. -/
theorem fssFISinMode_weakForm [NeZero L] (p : Fin d → ZMod L) (v : (Fin d → ZMod L) → ℝ) :
    (∑ e : fssFITorusBond d L,
        (fssFISinMode p e.1.2 - fssFISinMode p e.1.1) * (v e.1.2 - v e.1.1)) =
      fssFIEigenvalue p * ∑ x, fssFISinMode p x * v x := by
  unfold fssFIEigenvalue
  convert fssFITorusBond_weakForm (fssFISinMode p) _ (fssFISinMode_shift p) v

private theorem fssFIPairing_single (p : Fin d → ZMod L) (i : Fin d) :
    fssFIPairing p (Pi.single i 1) = p i := by
  simp [fssFIPairing, Pi.single_apply]

/-- `λ_p > 0` for every nonzero momentum `p`. -/
theorem fssFIEigenvalue_pos [NeZero L] {p : Fin d → ZMod L} (hp : p ≠ 0) :
    0 < fssFIEigenvalue p := by
  classical
  obtain ⟨j, hj⟩ : ∃ j, p j ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hp (funext hcon)
  unfold fssFIEigenvalue
  have hnn : ∀ z ∈ (Finset.univ : Finset (Fin d → ZMod L)), 0 ≤ (if ∃ i, z = Pi.single i 1 ∨
      -z = Pi.single i 1 then 2 * (1 - Real.cos (fssFIAngle (fssFIPairing p z))) else 0) := by
    intro z _
    split_ifs
    · nlinarith [Real.cos_le_one (fssFIAngle (fssFIPairing p z))]
    · exact le_rfl
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum hnn (Finset.mem_univ (Pi.single j 1)))
  rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨j, Or.inl rfl⟩), fssFIPairing_single]
  have hL : (0 : ℝ) < L := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne L))
  have hval : (0 : ℝ) < (p j).val := Nat.cast_pos.mpr (ZMod.val_pos.mpr hj)
  have hlt : ((p j).val : ℝ) < L := Nat.cast_lt.mpr (ZMod.val_lt (p j))
  have hpos : 0 < fssFIAngle (p j) := by
    unfold fssFIAngle; positivity
  have hlt2 : fssFIAngle (p j) < 2 * Real.pi := by
    unfold fssFIAngle
    rw [div_lt_iff₀ hL]
    have := Real.pi_pos
    nlinarith
  have hne : Real.cos (fssFIAngle (p j)) ≠ 1 := by
    intro hc
    rw [Real.cos_eq_one_iff_of_lt_of_lt (by linarith [Real.pi_pos]) hlt2] at hc
    linarith
  have := Real.cos_le_one (fssFIAngle (p j))
  have : Real.cos (fssFIAngle (p j)) < 1 := lt_of_le_of_ne this hne
  linarith

/-- Closed form for `L > 2`: `λ_p = 4 Σ_j (1 - cos(2π p_j.val / L))`. -/
theorem fssFIEigenvalue_eq_of_two_lt [NeZero L] (hL : 2 < L) (p : Fin d → ZMod L) :
    fssFIEigenvalue p = 4 * ∑ j, (1 - Real.cos (2 * Real.pi * ((p j).val : ℝ) / L)) := by
  classical
  have : Fact (1 < L) := ⟨by omega⟩
  have hone : (1 : ZMod L) ≠ 0 := one_ne_zero
  have htwo : (1 : ZMod L) ≠ -1 := by
    intro h
    have h2 : ((2 : ℕ) : ZMod L) = 0 := by
      push_cast
      linear_combination h
    rw [ZMod.natCast_eq_zero_iff] at h2
    have := Nat.le_of_dvd (by norm_num) h2
    omega
  let g : Fin d ⊕ Fin d → (Fin d → ZMod L) :=
    Sum.elim (fun i => Pi.single i 1) (fun i => -Pi.single i 1)
  have hg : Function.Injective g := by
    rintro (i | i) (j | j) h <;> simp only [g, Sum.elim_inl, Sum.elim_inr, neg_inj] at h
    · have := congrFun h i
      by_cases hij : i = j
      · rw [hij]
      · simp [hij] at this
    · have := congrFun h i
      by_cases hij : i = j
      · subst hij; simp at this; exact absurd this htwo
      · simp [hij] at this
    · have := congrFun h j
      by_cases hij : i = j
      · subst hij; simp at this; exact absurd this.symm htwo
      · simp [Ne.symm hij] at this
    · have := congrFun h i
      by_cases hij : i = j
      · rw [hij]
      · simp [hij] at this
  have himage : (Finset.univ.filter fun z : Fin d → ZMod L =>
      ∃ i, z = Pi.single i 1 ∨ -z = Pi.single i 1) = Finset.univ.image g := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨i, hi | hi⟩
      · exact ⟨Sum.inl i, hi.symm⟩
      · exact ⟨Sum.inr i, by simp [g, ← hi]⟩
    · rintro ⟨i | i, rfl⟩
      · exact ⟨i, Or.inl rfl⟩
      · exact ⟨i, Or.inr (by simp [g])⟩
  unfold fssFIEigenvalue
  rw [← Finset.sum_filter, himage, Finset.sum_image fun a _ b _ h => hg h,
    Fintype.sum_sum_type, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hneg : fssFIPairing p (-Pi.single j 1) = -p j := by
    rw [← zero_sub, fssFIPairing_sub, fssFIPairing_single]
    simp [fssFIPairing]
  simp only [g, Sum.elim_inl, Sum.elim_inr, hneg, fssFIPairing_single, fssFI_cos_neg]
  unfold fssFIAngle
  ring


variable {N : ℕ}

/-- Infrared bound for the cosine mode:
`E[(Σ_x cos θ_p(x) σ_x^{k₀})²] ≤ (2/β)/λ_p Σ_x cos² θ_p(x)`. -/
theorem fssTorusGibbs_cosModeSecondMoment_le [NeZero L] (hEven : Even L)
    {S : Type*} [MeasurableSpace S] (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hσb : ∃ c, ∀ s k, |σ s k| ≤ c)
    {β : ℝ} (hβ : 0 < β) (k₀ : Fin N) {p : Fin d → ZMod L} (hp : p ≠ 0) :
    (∫ ω, (∑ x, fssFICosMode p x * σ (ω x) k₀) ^ 2
        ∂(fssFIGibbsMeasure μ₀ σ (fssFITorusCoupling β))) ≤
      2 / β / fssFIEigenvalue p * ∑ x, fssFICosMode p x ^ 2 :=
  fssTorusGibbs_modeSecondMoment_le hEven μ₀ hσm hσb hβ k₀ _ (fssFIEigenvalue_pos hp)
    (fssFICosMode_weakForm p)

/-- Infrared bound for the sine mode:
`E[(Σ_x sin θ_p(x) σ_x^{k₀})²] ≤ (2/β)/λ_p Σ_x sin² θ_p(x)`. -/
theorem fssTorusGibbs_sinModeSecondMoment_le [NeZero L] (hEven : Even L)
    {S : Type*} [MeasurableSpace S] (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hσb : ∃ c, ∀ s k, |σ s k| ≤ c)
    {β : ℝ} (hβ : 0 < β) (k₀ : Fin N) {p : Fin d → ZMod L} (hp : p ≠ 0) :
    (∫ ω, (∑ x, fssFISinMode p x * σ (ω x) k₀) ^ 2
        ∂(fssFIGibbsMeasure μ₀ σ (fssFITorusCoupling β))) ≤
      2 / β / fssFIEigenvalue p * ∑ x, fssFISinMode p x ^ 2 :=
  fssTorusGibbs_modeSecondMoment_le hEven μ₀ hσm hσb hβ k₀ _ (fssFIEigenvalue_pos hp)
    (fssFISinMode_weakForm p)

private theorem fssFI_modeSq_integrable [NeZero L] {S : Type*} [MeasurableSpace S]
    (μ : Measure ((Fin d → ZMod L) → S)) [IsFiniteMeasure μ]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hσb : ∃ c, ∀ s k, |σ s k| ≤ c)
    (k₀ : Fin N) (u : (Fin d → ZMod L) → ℝ) :
    Integrable (fun ω => (∑ x, u x * σ (ω x) k₀) ^ 2) μ := by
  obtain ⟨c, hc⟩ := hσb
  have hmeas : Measurable fun ω : (Fin d → ZMod L) → S => (∑ x, u x * σ (ω x) k₀) ^ 2 := by
    have : ∀ x, Measurable fun ω : (Fin d → ZMod L) → S => σ (ω x) k₀ := fun x =>
      (measurable_pi_apply k₀).comp (hσm.comp (measurable_pi_apply x))
    fun_prop
  refine Integrable.of_bound hmeas.aestronglyMeasurable ((∑ x, |u x| * c) ^ 2)
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_pow]
  have hle : |∑ x, u x * σ (ω x) k₀| ≤ ∑ x, |u x| * c := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hc _ _) (abs_nonneg _)
  exact pow_le_pow_left₀ (abs_nonneg _) hle 2

/-- Fourier-space infrared bound:
`E|Σ_x e^{iθ_p(x)} σ_x^{k₀}|² ≤ (2/β)/λ_p · |V|` for `p ≠ 0`. -/
theorem fssTorusGibbs_fourierSecondMoment_le [NeZero L] (hEven : Even L)
    {S : Type*} [MeasurableSpace S] (μ₀ : Measure S) [IsFiniteMeasure μ₀] [NeZero μ₀]
    {σ : S → Fin N → ℝ} (hσm : Measurable σ) (hσb : ∃ c, ∀ s k, |σ s k| ≤ c)
    {β : ℝ} (hβ : 0 < β) (k₀ : Fin N) {p : Fin d → ZMod L} (hp : p ≠ 0) :
    (∫ ω, ‖∑ x, Complex.exp (↑(fssFIAngle (fssFIPairing p x)) * Complex.I) *
        (σ (ω x) k₀ : ℂ)‖ ^ 2 ∂(fssFIGibbsMeasure μ₀ σ (fssFITorusCoupling β))) ≤
      2 / β / fssFIEigenvalue p * Fintype.card (Fin d → ZMod L) := by
  have hJ : ∀ x y : Fin d → ZMod L, 0 ≤ fssGDTorusCoupling β x y := by
    intro x y; unfold fssGDTorusCoupling; split_ifs <;> linarith
  have : IsProbabilityMeasure
      (fssFIGibbsMeasure μ₀ σ (fssFITorusCoupling (d := d) (L := L) β)) :=
    fssGDGibbsMeasure_isProbability μ₀ hσm _ hJ
  have hsplit : ∀ ω : (Fin d → ZMod L) → S,
      ‖∑ x, Complex.exp (↑(fssFIAngle (fssFIPairing p x)) * Complex.I) * (σ (ω x) k₀ : ℂ)‖ ^ 2 =
        (∑ x, fssFICosMode p x * σ (ω x) k₀) ^ 2 + (∑ x, fssFISinMode p x * σ (ω x) k₀) ^ 2 := by
    intro ω
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum]
    simp only [Complex.mul_re, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
      zero_add, fssFICosMode, fssFISinMode]
    ring
  simp_rw [hsplit]
  rw [integral_add (fssFI_modeSq_integrable _ hσm hσb k₀ _)
    (fssFI_modeSq_integrable _ hσm hσb k₀ _)]
  have hc := fssTorusGibbs_cosModeSecondMoment_le hEven μ₀ hσm hσb hβ k₀ hp
  have hs := fssTorusGibbs_sinModeSecondMoment_le hEven μ₀ hσm hσb hβ k₀ hp
  have hcard : (∑ x, fssFICosMode p x ^ 2) + ∑ x, fssFISinMode p x ^ 2 =
      Fintype.card (Fin d → ZMod L) := by
    rw [← Finset.sum_add_distrib]
    simp [fssFICosMode, fssFISinMode, Real.cos_sq_add_sin_sq]
  calc _ ≤ 2 / β / fssFIEigenvalue p * ∑ x, fssFICosMode p x ^ 2 +
        2 / β / fssFIEigenvalue p * ∑ x, fssFISinMode p x ^ 2 := add_le_add hc hs
    _ = _ := by rw [← mul_add, hcard]

end Coelestis.CriticalPhenomena
