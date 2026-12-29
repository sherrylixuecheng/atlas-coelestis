import Coelestis.NuclearPhysics.IsobaricMultipletMass
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# NP-18 · Second-order mixing of two equal-isospin multiplets

The two multiplets share the same nonzero raising coefficients. Complex amplitudes are
represented by real and imaginary parts on two copies of the real weight space for each
multiplet. The full perturbation preserves each paired weight sector and its triple
commutator with the full raising operator vanishes. Compressing to the real and imaginary
parts of the off-diagonal coupling gives the first-order quadratic law on each copy.

At each weight the Hermitian two-state Hamiltonian has unperturbed levels `e₀ < e₁`,
real diagonal perturbations `a,b`, complex lower-left coupling `z`, and strength `strength`.
The exact diagonal gap is `e₁ − e₀ + strength(b−a)`. The second-order coefficient about the
lower unperturbed level is `−|z|²/(e₁−e₀)`. Inserting the quadratic coupling gives the
explicit cubic and quartic coefficients of the mixed mass shift. The model is confined to
two equal-isospin multiplets and does not model unequal isospins or multiple gaps.

Catalogue id: NP-18. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

namespace Coelestis.NuclearPhysics

open Complex Filter Matrix Topology
open scoped ComplexConjugate

/-- Two complex multiplet amplitudes represented as four copies of the real weight space. -/
abbrev IsobaricPairSpace (V : Type*) := (V × V) × (V × V)

/-- Realification of the lower and upper amplitudes at one weight vector. -/
def isobaricPairState {V : Type*} [SMul ℝ V] (s : V) (u v : ℂ) : IsobaricPairSpace V :=
  ((u.re • s, u.im • s), (v.re • s, v.im • s))

/-- The full raising operator acts by the same real weight operator in every copy. -/
def isobaricPairRaise {V : Type*} [AddCommGroup V] [Module ℝ V]
    (raise : Module.End ℝ V) : Module.End ℝ (IsobaricPairSpace V) :=
  (raise.prodMap raise).prodMap (raise.prodMap raise)

/-- The charge-preserving Hermitian matrix in one paired sector. -/
noncomputable def isobaricMixedBlock (e₀ e₁ a b : ℝ) (z : ℂ) (strength : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((e₀ + strength * a : ℝ) : ℂ), (strength : ℂ) * conj z;
    (strength : ℂ) * z, ((e₁ + strength * b : ℝ) : ℂ)]

/-- The exact diagonal separation at strength `strength`, retaining diagonal shifts. -/
noncomputable def isobaricMixedGap (e₀ e₁ a b strength : ℝ) : ℝ := e₁ - e₀ + strength * (b - a)

/-- The square-root discriminant of the two-state Hamiltonian. -/
noncomputable def isobaricMixedDiscriminant (e₀ e₁ a b : ℝ) (z : ℂ) (strength : ℝ) : ℝ :=
  Real.sqrt ((isobaricMixedGap e₀ e₁ a b strength) ^ 2 + 4 * strength ^ 2 * Complex.normSq z)

/-- Lower exact eigenvalue of the two-state Hamiltonian. -/
noncomputable def isobaricMixedLower (e₀ e₁ a b : ℝ) (z : ℂ) (strength : ℝ) : ℝ :=
  e₀ + strength * a + (isobaricMixedGap e₀ e₁ a b strength - isobaricMixedDiscriminant e₀ e₁ a b z strength) / 2

/-- Upper exact eigenvalue of the two-state Hamiltonian. -/
noncomputable def isobaricMixedUpper (e₀ e₁ a b : ℝ) (z : ℂ) (strength : ℝ) : ℝ :=
  e₀ + strength * a + (isobaricMixedGap e₀ e₁ a b strength + isobaricMixedDiscriminant e₀ e₁ a b z strength) / 2

/-- The explicit real quartic from the squared modulus of a quadratic coupling. -/
noncomputable def isobaricMixQuartic (A B C : ℂ) (gap t : ℝ) : ℝ :=
  -(Complex.normSq A + 2 * (A * conj B).re * t +
    (Complex.normSq B + 2 * (A * conj C).re) * t ^ 2 +
    2 * (B * conj C).re * t ^ 3 + Complex.normSq C * t ^ 4) / gap

private theorem isobaric_compressed_rank_quadratic {V : Type*} [AddCommGroup V] [Module ℝ V]
    (n : ℕ) (raise : Module.End ℝ V) (K : Module.End ℝ (IsobaricPairSpace V))
    (π : IsobaricPairSpace V →ₗ[ℝ] V) (state : ℕ → V) (ladder shift : ℕ → ℝ)
    (hState : ∀ i ≤ n, state i ≠ 0) (hLadder : ∀ i < n, ladder i ≠ 0)
    (hRaise : ∀ i < n, raise (state i) = ladder i • state (i + 1))
    (hProject : ∀ x, π (isobaricPairRaise raise x) = raise (π x))
    (hShift : ∀ i ≤ n, π (K (isobaricPairState (state i) 1 0)) = shift i • state i)
    (hRank : ⁅isobaricPairRaise raise, ⁅isobaricPairRaise raise, ⁅isobaricPairRaise raise, K⁆⁆⁆ = 0) :
    ∃ a b c : ℝ, ∀ i ≤ n,
      let t := (i : ℝ) - (n : ℝ) / 2
      shift i = a + b * t + c * t ^ 2 := by
  let ι : V →ₗ[ℝ] IsobaricPairSpace V :=
    (LinearMap.inl ℝ (V × V) (V × V)).comp (LinearMap.inl ℝ V V)
  let R := isobaricPairRaise raise
  let compress (A : Module.End ℝ (IsobaricPairSpace V)) : Module.End ℝ V := π.comp (A.comp ι)
  have hInject (x : V) : R (ι x) = ι (raise x) := by
    change ((raise x, raise 0), (raise 0, raise 0)) = ((raise x, 0), (0, 0))
    simp
  have hCompress (A : Module.End ℝ (IsobaricPairSpace V)) : compress ⁅R, A⁆ = ⁅raise, compress A⁆ := by
    ext x
    change π (R (A (ι x)) - A (R (ι x))) = raise (π (A (ι x))) - π (A (ι (raise x)))
    rw [map_sub, hProject, hInject]
  have hCompressed : ⁅raise, ⁅raise, ⁅raise, compress K⁆⁆⁆ = 0 := by
    rw [← hCompress, ← hCompress, ← hCompress]
    change compress ⁅isobaricPairRaise raise, ⁅isobaricPairRaise raise, ⁅isobaricPairRaise raise, K⁆⁆⁆ = 0
    rw [hRank]
    ext x
    simp [compress]
  have hCompressedShift (i : ℕ) (hi : i ≤ n) : compress K (state i) = (shift i - 0) • state i := by
    have hι (x : V) : ι x = isobaricPairState x 1 0 := by
      simp [ι, isobaricPairState]
      rfl
    change π (K (ι (state i))) = _
    rw [hι, hShift i hi, sub_zero]
  exact isobaric_multiplet_mass_equation n raise (compress K) state ladder shift 0
    hState hLadder hRaise hCompressedShift hCompressed

/-- Compression of the actual full rank condition forces the coupling's real and imaginary
parts to be quadratic in the same centered isospin projection. -/
theorem isobaric_equal_ladders_coupling_quadratic {V : Type*} [AddCommGroup V] [Module ℝ V]
    (n : ℕ) (raise : Module.End ℝ V) (K : Module.End ℝ (IsobaricPairSpace V))
    (state : ℕ → V) (ladder : ℕ → ℝ) (z : ℕ → ℂ)
    (hState : ∀ i ≤ n, state i ≠ 0) (hLadder : ∀ i < n, ladder i ≠ 0)
    (hRaise : ∀ i < n, raise (state i) = ladder i • state (i + 1))
    (hCoupling : ∀ i ≤ n, (K (isobaricPairState (state i) 1 0)).2 =
      ((z i).re • state i, (z i).im • state i))
    (hRank : ⁅isobaricPairRaise raise, ⁅isobaricPairRaise raise, ⁅isobaricPairRaise raise, K⁆⁆⁆ = 0) :
    ∃ A B C : ℂ, ∀ i ≤ n,
      let t := (i : ℝ) - (n : ℝ) / 2
      z i = A + B * (t : ℂ) + C * (t : ℂ) ^ 2 := by
  let πre : IsobaricPairSpace V →ₗ[ℝ] V :=
    (LinearMap.fst ℝ V V).comp (LinearMap.snd ℝ (V × V) (V × V))
  let πim : IsobaricPairSpace V →ₗ[ℝ] V :=
    (LinearMap.snd ℝ V V).comp (LinearMap.snd ℝ (V × V) (V × V))
  obtain ⟨ar, br, cr, hr⟩ := isobaric_compressed_rank_quadratic n raise K πre state ladder
    (fun i => (z i).re) hState hLadder hRaise (fun _ => rfl)
    (fun i hi => congrArg Prod.fst (hCoupling i hi)) hRank
  obtain ⟨ai, bi, ci, hi⟩ := isobaric_compressed_rank_quadratic n raise K πim state ladder
    (fun i => (z i).im) hState hLadder hRaise (fun _ => rfl)
    (fun i h => congrArg Prod.snd (hCoupling i h)) hRank
  refine ⟨⟨ar, ai⟩, ⟨br, bi⟩, ⟨cr, ci⟩, fun i h => ?_⟩
  let t := (i : ℝ) - (n : ℝ) / 2
  change z i = ⟨ar, ai⟩ + ⟨br, bi⟩ * (t : ℂ) + ⟨cr, ci⟩ * (t : ℂ) ^ 2
  apply Complex.ext
  · rw [hr i h]
    simp [pow_two, Complex.add_re, Complex.mul_re, Complex.mul_im, t]
  · rw [hi i h]
    simp [pow_two, Complex.add_im, Complex.mul_re, Complex.mul_im, t]

private theorem isobaric_pairState_add_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    (s : V) (u v u' v' : ℂ) (strength : ℝ) :
    isobaricPairState s u v + strength • isobaricPairState s u' v' =
      isobaricPairState s (u + (strength : ℂ) * u') (v + (strength : ℂ) * v') := by
  simp [isobaricPairState, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    add_smul, mul_smul]

/-- The actual paired sector of the full realified Hamiltonian acts by the displayed
Hermitian matrix on its complex amplitudes. -/
theorem isobaric_mixed_block_realization {V : Type*} [AddCommGroup V] [Module ℝ V]
    (H₀ K : Module.End ℝ (IsobaricPairSpace V)) (s : V) (e₀ e₁ a b : ℝ) (z : ℂ)
    (hUnperturbed : ∀ u v : ℂ, H₀ (isobaricPairState s u v) =
      isobaricPairState s ((e₀ : ℂ) * u) ((e₁ : ℂ) * v))
    (hPerturbation : ∀ u v : ℂ, K (isobaricPairState s u v) =
      isobaricPairState s ((a : ℂ) * u + conj z * v) (z * u + (b : ℂ) * v))
    (strength : ℝ) (p : Fin 2 → ℂ) :
    let q := (isobaricMixedBlock e₀ e₁ a b z strength).mulVec p
    (H₀ + strength • K) (isobaricPairState s (p 0) (p 1)) = isobaricPairState s (q 0) (q 1) := by
  dsimp only
  rw [LinearMap.add_apply, LinearMap.smul_apply, hUnperturbed, hPerturbation, isobaric_pairState_add_smul]
  congr 1 <;> simp [isobaricMixedBlock, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- The exact characteristic polynomial has the two displayed real roots, in the stated order. -/
theorem isobaric_mixed_block_charpoly (e₀ e₁ a b : ℝ) (z : ℂ) (strength : ℝ) :
    let lo := isobaricMixedLower e₀ e₁ a b z strength
    let hi := isobaricMixedUpper e₀ e₁ a b z strength
    lo ≤ hi ∧ (isobaricMixedBlock e₀ e₁ a b z strength).charpoly =
      (Polynomial.X - Polynomial.C (lo : ℂ)) * (Polynomial.X - Polynomial.C (hi : ℂ)) := by
  let x := e₀ + strength * a
  let y := e₁ + strength * b
  let W := isobaricMixedGap e₀ e₁ a b strength
  let D := isobaricMixedDiscriminant e₀ e₁ a b z strength
  let lo := isobaricMixedLower e₀ e₁ a b z strength
  let hi := isobaricMixedUpper e₀ e₁ a b z strength
  have hW : W = y - x := by dsimp [W, x, y, isobaricMixedGap]; ring
  have hD : 0 ≤ D := Real.sqrt_nonneg _
  have hDsq : D ^ 2 = W ^ 2 + 4 * strength ^ 2 * Complex.normSq z :=
    Real.sq_sqrt (add_nonneg (sq_nonneg W)
      (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg strength)) (Complex.normSq_nonneg z)))
  have hLo : lo = x + (W - D) / 2 := rfl
  have hHi : hi = x + (W + D) / 2 := rfl
  have hSum : lo + hi = x + y := by rw [hLo, hHi, hW]; ring
  have hProd : lo * hi = x * y - strength ^ 2 * Complex.normSq z := by
    rw [hLo, hHi]
    calc
      _ = (x + W / 2) ^ 2 - D ^ 2 / 4 := by ring
      _ = _ := by rw [hDsq, hW]; ring
  change lo ≤ hi ∧ _
  refine ⟨by rw [hLo, hHi]; linarith, ?_⟩
  have htr : (isobaricMixedBlock e₀ e₁ a b z strength).trace = (lo : ℂ) + (hi : ℂ) := by
    rw [← Complex.ofReal_add, hSum, Complex.ofReal_add, Matrix.trace_fin_two]
    rfl
  have hdet : (isobaricMixedBlock e₀ e₁ a b z strength).det = (lo : ℂ) * (hi : ℂ) := by
    rw [← Complex.ofReal_mul, hProd, Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_mul,
      Complex.ofReal_pow, isobaricMixedBlock, Matrix.det_fin_two_of, ← Complex.mul_conj z]
    change (x : ℂ) * (y : ℂ) - ((strength : ℂ) * conj z) * ((strength : ℂ) * z) = _
    ring
  rw [Matrix.charpoly_fin_two, htr, hdet, map_add, map_mul]
  ring

/-- Rationalization retains the shifted diagonal separation at finite strength, and the
punctured second-order limit uses the positive unperturbed gap. -/
theorem isobaric_mixed_lower_second_order {e₀ e₁ : ℝ} (hGap : e₀ < e₁) (a b : ℝ) (z : ℂ) :
    let W := isobaricMixedGap e₀ e₁ a b
    let D := isobaricMixedDiscriminant e₀ e₁ a b z
    let rem := fun strength => (isobaricMixedLower e₀ e₁ a b z strength - (e₀ + strength * a)) / strength ^ 2
    (∀ strength, strength ≠ 0 → 0 < W strength → rem strength = -(2 * Complex.normSq z) / (D strength + W strength)) ∧
    Tendsto rem (𝓝[≠] (0 : ℝ)) (𝓝 (-Complex.normSq z / (e₁ - e₀))) := by
  let W := isobaricMixedGap e₀ e₁ a b
  let D := isobaricMixedDiscriminant e₀ e₁ a b z
  let rem := fun strength => (isobaricMixedLower e₀ e₁ a b z strength - (e₀ + strength * a)) / strength ^ 2
  change (∀ strength, strength ≠ 0 → 0 < W strength → rem strength = _) ∧ Tendsto rem _ _
  have hRational (strength : ℝ) (hstrength : strength ≠ 0) (hW : 0 < W strength) :
      rem strength = -(2 * Complex.normSq z) / (D strength + W strength) := by
    have hD : 0 ≤ D strength := Real.sqrt_nonneg _
    have hDsq : (D strength) ^ 2 = (W strength) ^ 2 + 4 * strength ^ 2 * Complex.normSq z :=
      Real.sq_sqrt (add_nonneg (sq_nonneg (W strength))
        (mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg strength)) (Complex.normSq_nonneg z)))
    apply (div_eq_div_iff (pow_ne_zero 2 hstrength) (ne_of_gt (add_pos_of_nonneg_of_pos hD hW))).2
    have hLo : isobaricMixedLower e₀ e₁ a b z strength - (e₀ + strength * a) = (W strength - D strength) / 2 := by
      change (e₀ + strength * a + (W strength - D strength) / 2) - (e₀ + strength * a) = _
      ring
    rw [hLo]
    calc
      (W strength - D strength) / 2 * (D strength + W strength) = ((W strength) ^ 2 - (D strength) ^ 2) / 2 := by ring
      _ = _ := by rw [hDsq]; ring
  refine ⟨hRational, ?_⟩
  have hGapPos : 0 < e₁ - e₀ := sub_pos.mpr hGap
  have hW0 : W 0 = e₁ - e₀ := by simp [W, isobaricMixedGap]
  have hD0 : D 0 = e₁ - e₀ := by
    change Real.sqrt ((W 0) ^ 2 + 4 * (0 : ℝ) ^ 2 * Complex.normSq z) = e₁ - e₀
    simpa [hW0] using (Real.sqrt_sq (le_of_lt hGapPos))
  have hWCont : Continuous W := by
    change Continuous (fun strength : ℝ => e₁ - e₀ + strength * (b - a))
    fun_prop
  have hDCont : Continuous D := by
    change Continuous (fun strength : ℝ => Real.sqrt (W strength ^ 2 + 4 * strength ^ 2 * Complex.normSq z))
    fun_prop
  let rat := fun strength : ℝ => -(2 * Complex.normSq z) / (D strength + W strength)
  have hRatCont : ContinuousAt rat (0 : ℝ) := by
    apply continuousAt_const.div (hDCont.continuousAt.add hWCont.continuousAt)
    change D 0 + W 0 ≠ 0
    rw [hD0, hW0]
    positivity
  have hRat0 : rat 0 = -Complex.normSq z / (e₁ - e₀) := by
    dsimp only [rat]
    rw [hW0, hD0, ← two_mul]
    field_simp [ne_of_gt hGapPos]
  have hW0Pos : 0 < W 0 := hW0.symm ▸ hGapPos
  have hLocalPos : ∀ᶠ strength in 𝓝 (0 : ℝ), 0 < W strength :=
    hWCont.continuousAt.tendsto (Ioi_mem_nhds hW0Pos)
  have hEq : rat =ᶠ[𝓝[≠] (0 : ℝ)] rem := by
    filter_upwards [nhdsWithin_le_nhds hLocalPos,
      (self_mem_nhdsWithin : {0}ᶜ ∈ 𝓝[≠] (0 : ℝ))] with strength hW hstrength
    exact (hRational strength (by simpa using hstrength) hW).symm
  have hRatLim : Tendsto rat (𝓝[≠] (0 : ℝ)) (𝓝 (rat 0)) :=
    hRatCont.tendsto.mono_left nhdsWithin_le_nhds
  rw [hRat0] at hRatLim
  exact hRatLim.congr' hEq

private theorem isobaric_normSq_quadratic (A B C : ℂ) (t : ℝ) :
    Complex.normSq (A + B * (t : ℂ) + C * (t : ℂ) ^ 2) =
      Complex.normSq A + 2 * (A * conj B).re * t +
        (Complex.normSq B + 2 * (A * conj C).re) * t ^ 2 +
        2 * (B * conj C).re * t ^ 3 + Complex.normSq C * t ^ 4 := by
  simp only [Complex.normSq_apply, pow_two, Complex.add_re, Complex.add_im, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem isobaric_nonzero_pairState {V : Type*} [AddCommGroup V] [Module ℝ V]
    {s : V} (hs : s ≠ 0) (p : Fin 2 → ℂ) (hp : p ≠ 0) :
    isobaricPairState s (p 0) (p 1) ≠ 0 := by
  intro h
  apply hp
  have h₀r : (p 0).re = 0 :=
    (smul_eq_zero_iff_left hs).mp (congrArg (fun x : IsobaricPairSpace V => x.1.1) h)
  have h₀i : (p 0).im = 0 :=
    (smul_eq_zero_iff_left hs).mp (congrArg (fun x : IsobaricPairSpace V => x.1.2) h)
  have h₁r : (p 1).re = 0 :=
    (smul_eq_zero_iff_left hs).mp (congrArg (fun x : IsobaricPairSpace V => x.2.1) h)
  have h₁i : (p 1).im = 0 :=
    (smul_eq_zero_iff_left hs).mp (congrArg (fun x : IsobaricPairSpace V => x.2.2) h)
  funext j
  fin_cases j
  · exact Complex.ext h₀r h₀i
  · exact Complex.ext h₁r h₁i

private theorem isobaric_lower_block_eigenvector (e₀ e₁ a b : ℝ) (z : ℂ) (strength : ℝ) :
    ∃ p : Fin 2 → ℂ, p ≠ 0 ∧ (isobaricMixedBlock e₀ e₁ a b z strength).mulVec p =
      (isobaricMixedLower e₀ e₁ a b z strength : ℂ) • p := by
  let M := isobaricMixedBlock e₀ e₁ a b z strength
  let lo : ℂ := (isobaricMixedLower e₀ e₁ a b z strength : ℂ)
  have hRoot : M.charpoly.eval lo = 0 := by
    change (isobaricMixedBlock e₀ e₁ a b z strength).charpoly.eval lo = 0
    rw [(isobaric_mixed_block_charpoly e₀ e₁ a b z strength).2]
    simp [lo]
  have hDet : ((lo • (1 : Matrix (Fin 2) (Fin 2) ℂ)) - M).det = 0 := by
    rw [Matrix.smul_one_eq_diagonal, ← Matrix.scalar_apply]
    exact (Matrix.eval_charpoly M lo).symm.trans hRoot
  obtain ⟨p, hp, hMul⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hDet
  refine ⟨p, hp, ?_⟩
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hMul
  exact hMul.symm

/-- The quadratic coupling and quartic second-order coefficient both belong to the actual
full Hamiltonian restricted to each paired weight sector. The lower exact block eigenvalue
is attained by a nonzero state in that sector for every strength. -/
theorem isobaric_equal_ladders_mixing_quartic {V : Type*} [AddCommGroup V] [Module ℝ V]
    (n : ℕ) (raise : Module.End ℝ V) (H₀ K : Module.End ℝ (IsobaricPairSpace V))
    (state : ℕ → V) (ladder a b : ℕ → ℝ) (z : ℕ → ℂ) {e₀ e₁ : ℝ} (hGap : e₀ < e₁)
    (hState : ∀ i ≤ n, state i ≠ 0) (hLadder : ∀ i < n, ladder i ≠ 0)
    (hRaise : ∀ i < n, raise (state i) = ladder i • state (i + 1))
    (hUnperturbed : ∀ i ≤ n, ∀ u v : ℂ, H₀ (isobaricPairState (state i) u v) =
      isobaricPairState (state i) ((e₀ : ℂ) * u) ((e₁ : ℂ) * v))
    (hPerturbation : ∀ i ≤ n, ∀ u v : ℂ, K (isobaricPairState (state i) u v) =
      isobaricPairState (state i) ((a i : ℂ) * u + conj (z i) * v) (z i * u + (b i : ℂ) * v))
    (hRank : ⁅isobaricPairRaise raise, ⁅isobaricPairRaise raise, ⁅isobaricPairRaise raise, K⁆⁆⁆ = 0) :
    ∃ A B C : ℂ, ∀ i ≤ n,
      let t := (i : ℝ) - (n : ℝ) / 2
      let lo := isobaricMixedLower e₀ e₁ (a i) (b i) (z i)
      z i = A + B * (t : ℂ) + C * (t : ℂ) ^ 2 ∧
      (∀ strength : ℝ, ∃ u v : ℂ, let ψ := isobaricPairState (state i) u v
        ψ ≠ 0 ∧ (H₀ + strength • K) ψ = lo strength • ψ) ∧
      Tendsto (fun strength => (lo strength - (e₀ + strength * a i)) / strength ^ 2)
        (𝓝[≠] (0 : ℝ)) (𝓝 (isobaricMixQuartic A B C (e₁ - e₀) t)) := by
  have hCoupling (i : ℕ) (hi : i ≤ n) : (K (isobaricPairState (state i) 1 0)).2 =
      ((z i).re • state i, (z i).im • state i) := by
    simpa [isobaricPairState] using congrArg Prod.snd (hPerturbation i hi 1 0)
  obtain ⟨A, B, C, hABC⟩ := isobaric_equal_ladders_coupling_quadratic n raise K
    state ladder z hState hLadder hRaise hCoupling hRank
  refine ⟨A, B, C, fun i hi => ⟨hABC i hi, ?_, ?_⟩⟩
  · intro strength
    obtain ⟨p, hP, hEig⟩ := isobaric_lower_block_eigenvector e₀ e₁ (a i) (b i) (z i) strength
    refine ⟨p 0, p 1, isobaric_nonzero_pairState (hState i hi) p hP, ?_⟩
    rw [isobaric_mixed_block_realization H₀ K (state i) e₀ e₁ (a i) (b i) (z i)
      (hUnperturbed i hi) (hPerturbation i hi) strength p, hEig]
    simp [isobaricPairState, Complex.mul_re, Complex.mul_im, smul_smul]
  · have hCoefficient : -Complex.normSq (z i) / (e₁ - e₀) =
        isobaricMixQuartic A B C (e₁ - e₀) ((i : ℝ) - (n : ℝ) / 2) := by
      rw [hABC i hi, isobaric_normSq_quadratic]
      rfl
    rw [← hCoefficient]
    exact (isobaric_mixed_lower_second_order hGap (a i) (b i) (z i)).2

end Coelestis.NuclearPhysics
