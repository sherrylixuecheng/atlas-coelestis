import Coelestis.Elasticity.CauchyRelations

/-! EA-03 checks on the fcc nearest-neighbour shell: the twelve vectors `(±1, ±1, 0)` and their
coordinate permutations, with a harmonic spring `φ(r) = (r − √2)² / 2` at its rest length and
primitive-cell volume `Ω = 2` per atom. The shell is cubic and centrosymmetric, the lattice is
stress-free, and the elastic tensor is `cubic 1 (1/2) (1/2)`: `C₁₁ = 1`, `C₁₂ = C₄₄ = 1/2`.
So the Cauchy relation holds while `C₁₁ ≠ C₁₂`. -/

namespace CoelestisTest.Elasticity.CauchyRelations

open Coelestis.Elasticity OMAI.PhyslibBridge.Elasticity

/-- The fcc nearest-neighbour shell in units of half the cube edge, as integer vectors. -/
private def fccInt : Finset (Fin 3 → ℤ) :=
  {![1, 1, 0], ![1, -1, 0], ![-1, 1, 0], ![-1, -1, 0],
   ![1, 0, 1], ![1, 0, -1], ![-1, 0, 1], ![-1, 0, -1],
   ![0, 1, 1], ![0, 1, -1], ![0, -1, 1], ![0, -1, -1]}

private theorem card_fccInt : fccInt.card = 12 := by decide

private theorem mem_fccInt_iff (v : Fin 3 → ℤ) :
    v ∈ fccInt ↔ (∀ i, -1 ≤ v i ∧ v i ≤ 1) ∧ ∑ i, v i ^ 2 = 2 := by
  have hv : v = ![v 0, v 1, v 2] := by
    funext i; fin_cases i <;> rfl
  constructor
  · intro h
    rw [hv] at h
    simp only [fccInt, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h | h | h | h | h | h | h | h | h <;>
    · rw [hv, h]; decide
  · rintro ⟨hb, hs⟩
    obtain ⟨h0l, h0u⟩ := hb 0
    obtain ⟨h1l, h1u⟩ := hb 1
    obtain ⟨h2l, h2u⟩ := hb 2
    rw [Fin.sum_univ_three] at hs
    rw [hv]
    generalize v 0 = a at *
    generalize v 1 = b at *
    generalize v 2 = c at *
    interval_cases a <;> interval_cases b <;> interval_cases c <;> simp_all <;> decide

private def castVec : (Fin 3 → ℤ) ↪ (Fin 3 → ℝ) :=
  ⟨fun v i => (v i : ℝ), fun v w h => funext fun i => by
    have := congrFun h i; simp only at this; exact_mod_cast this⟩

private theorem castVec_apply (v : Fin 3 → ℤ) (i : Fin 3) : castVec v i = (v i : ℝ) := rfl

/-- The fcc nearest-neighbour shell as real vectors. -/
private noncomputable def fcc : Finset (Fin 3 → ℝ) := fccInt.map castVec

private noncomputable def φ (r : ℝ) : ℝ := (r - Real.sqrt 2) ^ 2 / 2
private noncomputable def φ₁ (r : ℝ) : ℝ := r - Real.sqrt 2
private def φ₂ (_ : ℝ) : ℝ := 1

private theorem hφ : ∀ r, 0 < r → HasDerivAt φ (φ₁ r) r := by
  intro r _
  have h := (((hasDerivAt_id r).sub_const (Real.sqrt 2)).pow 2).div_const 2
  exact h.congr_deriv (by simp [φ₁])

private theorem hφ₁ : ∀ r, 0 < r → HasDerivAt φ₁ (φ₂ r) r := by
  intro r _
  exact (hasDerivAt_id r).sub_const (Real.sqrt 2)

private theorem bondLength_fcc (v : Fin 3 → ℤ) (hv : v ∈ fccInt) :
    bondLength (castVec v) = Real.sqrt 2 := by
  have hs := ((mem_fccInt_iff v).1 hv).2
  unfold bondLength
  congr 1
  have : ((∑ i, v i ^ 2 : ℤ) : ℝ) = 2 := by exact_mod_cast hs
  simpa [castVec_apply] using this

private theorem fcc_nonzero : ∀ R ∈ fcc, R ≠ 0 := by
  intro R hR h0
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hR
  have hb := bondLength_fcc v hv
  rw [h0] at hb
  simp [bondLength] at hb
  have := Real.sqrt_pos.2 (show (0 : ℝ) < 2 by norm_num)
  linarith

/-- Witness: the fcc shell is closed under the signed axis permutations. -/
private theorem fcc_cubicStar : CubicStar fcc := by
  intro p s hs R hR
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hR
  have hsign : ∀ i, s i = 1 ∨ s i = -1 := fun i => sq_eq_one_iff.1 (hs i)
  set σ : Fin 3 → ℤ := fun i => if s i = 1 then 1 else -1 with hσ
  have hσs : ∀ i, (σ i : ℝ) = s i := by
    intro i
    rcases hsign i with h | h <;> norm_num [hσ, h]
  have hσ1 : ∀ i, σ i = 1 ∨ σ i = -1 := by
    intro i; simp only [hσ]; split <;> simp
  refine Finset.mem_map.2 ⟨fun a => σ a * v (p a), ?_, ?_⟩
  · obtain ⟨hb, hsq⟩ := (mem_fccInt_iff v).1 hv
    refine (mem_fccInt_iff _).2 ⟨fun i => ?_, ?_⟩
    · obtain ⟨hl, hu⟩ := hb (p i)
      rcases hσ1 i with h | h <;> rw [h] <;> constructor <;> linarith
    · calc ∑ i, (σ i * v (p i)) ^ 2 = ∑ i, v (p i) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rcases hσ1 i with h | h <;> rw [h] <;> ring
        _ = 2 := by rw [Equiv.sum_comp p (fun i => v i ^ 2)]; exact hsq
  · funext a
    simp [castVec_apply, hσs]

/-- Witness: the fcc shell is centrosymmetric. -/
private theorem fcc_centrosymmetric : ∀ R ∈ fcc, -R ∈ fcc := by
  intro R hR
  have h := fcc_cubicStar 1 (fun _ => -1) (fun _ => by norm_num) R hR
  convert h using 1
  funext a
  simp

/-- Witness: the spring at its rest length leaves the fcc lattice stress-free. -/
private theorem fcc_zeroStress :
    ∀ j l, ∑ R ∈ fcc, φ₁ (bondLength R) * (R j * R l) / bondLength R = 0 := by
  intro j l
  refine Finset.sum_eq_zero fun R hR => ?_
  obtain ⟨v, hv, rfl⟩ := Finset.mem_map.1 hR
  simp [bondLength_fcc v hv, φ₁]

private theorem fcc_stiffness (i j k l : Fin 3) :
    pairStiffness fcc φ₁ φ₂ 2 i j k l = ((∑ v ∈ fccInt, v i * v j * v k * v l : ℤ) : ℝ) / 8 := by
  unfold pairStiffness fcc
  rw [Finset.sum_map]
  push_cast
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  rw [bondLength_fcc v hv]
  simp only [φ₁, φ₂, castVec_apply, sub_self, zero_div, sub_zero,
    Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  ring

/-- Known answer: the fcc nearest-neighbour spring model has `C = cubic 1 (1/2) (1/2)`. -/
private theorem fcc_eq_cubic : pairStiffness fcc φ₁ φ₂ 2 = cubic 1 (1/2) (1/2) := by
  rw [pairStiffness_eq_cubic fcc φ₁ φ₂ 2 (by norm_num) fcc_cubicStar,
    fcc_stiffness, fcc_stiffness]
  have h0 : (∑ v ∈ fccInt, v 0 * v 0 * v 0 * v 0 : ℤ) = 8 := by decide
  have h1 : (∑ v ∈ fccInt, v 0 * v 0 * v 1 * v 1 : ℤ) = 4 := by decide
  rw [h0, h1]
  norm_num

/-- Voigt constants: `C₁₁ = 1`, `C₁₂ = C₄₄ = 1/2`; `C₁₁ ≠ C₁₂` but the Cauchy relation holds. -/
example : toVoigt (pairStiffness fcc φ₁ φ₂ 2) 0 0 = 1 ∧
    toVoigt (pairStiffness fcc φ₁ φ₂ 2) 0 1 = 1 / 2 ∧
    toVoigt (pairStiffness fcc φ₁ φ₂ 2) 3 3 = 1 / 2 := by
  rw [fcc_eq_cubic]
  refine ⟨?_, ?_, ?_⟩ <;> norm_num [toVoigt, voigtPair, cubic, kron]

example : toVoigt (pairStiffness fcc φ₁ φ₂ 2) 0 0 ≠ toVoigt (pairStiffness fcc φ₁ φ₂ 2) 0 1 := by
  rw [fcc_eq_cubic]
  simp [toVoigt, voigtPair, cubic, kron]

example : toVoigt (pairStiffness fcc φ₁ φ₂ 2) 0 1 = toVoigt (pairStiffness fcc φ₁ φ₂ 2) 3 3 :=
  cauchy_c12_eq_c44 fcc φ₁ φ₂ 2 (by norm_num) fcc_cubicStar

/-- All hypotheses of the zero-stress derivation hold together for fcc: the energy's second
strain derivative is the cubic tensor `cubic 1 (1/2) (1/2)`. -/
example (A B : Matrix (Fin 3) (Fin 3) ℝ) :
    HasDerivAt (fun s : ℝ => deriv (fun t : ℝ => latticeEnergy fcc φ (s • A + t • B) / 2) 0)
      (∑ i, ∑ j, ∑ k, ∑ l, A i j * B k l * cubic 1 (1/2) (1/2) i j k l) 0 := by
  rw [← fcc_eq_cubic]
  exact hasDerivAt_deriv_latticeEnergy_of_zeroStress fcc φ φ₁ φ₂ 2 (by norm_num)
    fcc_nonzero hφ hφ₁ fcc_zeroStress A B

example (ε : Matrix (Fin 3) (Fin 3) ℝ)
    (hNoCollapse : ∀ R ∈ fcc, R + ε.mulVec R ≠ 0) :
    ∑ R ∈ fcc, (φ₁ (bondLength (R + ε.mulVec R)) / bondLength (R + ε.mulVec R)) •
      (R + ε.mulVec R) = 0 :=
  centralForce_eq_zero fcc fcc_centrosymmetric φ₁ ε hNoCollapse

example : ∑ R ∈ fcc, (φ₁ (bondLength R) / bondLength R) • R = 0 := by
  simpa using centralForce_eq_zero fcc fcc_centrosymmetric φ₁ 0 (by
    intro R hR
    simpa using fcc_nonzero R hR)

end CoelestisTest.Elasticity.CauchyRelations
