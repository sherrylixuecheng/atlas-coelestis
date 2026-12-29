import Coelestis.NuclearPhysics.ElasticMassiveSpinor
import Coelestis.QuantumFieldTheory.SchwingerGordonMoment

/-!
# NP-21 · The conserved spin-half target tensor from the Dirac–Pauli current

Use future massive external target spinors at both momenta, the real Dirac and
Pauli form factors at a fixed spacelike transfer, and the one-photon vertex.
The Gordon identity rewrites the vertex as
`G_M X̸ − F₂ ⟪p+p′,X⟫ₘ/(2M)` between the spinors. Summing over outgoing
spins and averaging over incoming spins, the physical spin completeness
identities and the Clifford traces give the transverse Sachs tensor.

The longitudinal term has sign `−q⊗q` in signature (+,−,−,−) when
`Q² = −q²`; the metric term is `−Q² g`. The older laboratory contraction
uses `+q⊗q`, which gives the same contraction with the transverse
massless lepton tensor. Form factors remain external data.

Catalogue: NP-21. Written by GPT-6.2 Sol medium.
-/

set_option autoImplicit false

open Matrix Fermion.Dirac Coelestis.ParticlePhysics Coelestis.QuantumFieldTheory
open scoped Lorentz.Vector Matrix

namespace Coelestis.NuclearPhysics

/-- Dirac–Pauli current contracted with a real test vector, as a matrix in outgoing and
incoming target spins. The momentum transfer is `p′ − p`. -/
noncomputable def elasticTargetCurrent (M F₁ F₂ : ℝ) (p p' X : Lorentz.Vector)
    (U V : Matrix (Fin 4) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let G := LinearMap.toMatrix chiralBasis chiralBasis (gamma (Sum.inl 0))
  Vᴴ * G * (F₁ • partonSlash X + (F₂ / M) •
    schwingerPauliStructure (partonSlash p') (partonSlash p) (partonSlash X)) * U

/-- Target tensor contracted with test vectors `X, Y`, as a complex spin product with
the average over the two incoming states. -/
noncomputable def elasticTargetSpinAverage (M F₁ F₂ : ℝ) (p p' X Y : Lorentz.Vector)
    (U V : Matrix (Fin 4) (Fin 2) ℂ) : ℂ :=
  (1 / 2 : ℂ) * ∑ s, ∑ t, elasticTargetCurrent M F₁ F₂ p p' X U V t s *
    star (elasticTargetCurrent M F₁ F₂ p p' Y U V t s)

private theorem elastic_target_gamma_zero_adjoint :
    let G := LinearMap.toMatrix chiralBasis chiralBasis (gamma (Sum.inl 0))
    Gᴴ = G := by
  dsimp only
  rw [gamma_toMatrix]
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.conjTranspose_apply, Matrix.cons_val_two, Matrix.cons_val_three]

/-- The on-shell Dirac–Pauli current equals the Gordon current with magnetic coefficient
`F₁+F₂` and scalar coefficient `−F₂ (p+p′)·X/(2M)`. -/
theorem elastic_target_current_gordon (M F₁ F₂ : ℝ) (p p' X : Lorentz.Vector)
    (U V : Matrix (Fin 4) (Fin 2) ℂ) (hM : 0 < M)
    (hU : ElasticMassiveSpinPair M p U) (hV : ElasticMassiveSpinPair M p' V) :
    let G := LinearMap.toMatrix chiralBasis chiralBasis (gamma (Sum.inl 0))
    elasticTargetCurrent M F₁ F₂ p p' X U V =
      Vᴴ * G * ((F₁ + F₂) • partonSlash X -
        (F₂ * ⟪p + p', X⟫ₘ / (2 * M)) • 1) * U := by
  let G := LinearMap.toMatrix chiralBasis chiralBasis (gamma (Sum.inl 0))
  let S := partonSlash p
  let S' := partonSlash p'
  let T := partonSlash X
  let f : Matrix (Fin 4) (Fin 4) ℂ →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ :=
    { toFun := fun A => Vᴴ * G * A * U
      map_add' := by
        intro A B
        rw [Matrix.mul_add, Matrix.add_mul]
      map_smul' := by
        intro c A
        rw [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply] }
  have hGadj : Gᴴ = G := elastic_target_gamma_zero_adjoint
  have hVadj : Vᴴ * S'ᴴ = M • Vᴴ := by
    have h : S' * V = M • V := hV.1
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, star_trivial] using
      congrArg Matrix.conjTranspose h
  have hCovAdj : S'ᴴ * G = G * S' := by
    have h : (G * S')ᴴ = G * S' := elastic_current_dirac_adjoint p'
    rwa [Matrix.conjTranspose_mul, hGadj] at h
  have hOut : (Vᴴ * G) * S' = M • (Vᴴ * G) := by
    rw [Matrix.mul_assoc, ← hCovAdj, ← Matrix.mul_assoc, hVadj, Matrix.smul_mul]
  have hOnP (A : Matrix (Fin 4) (Fin 4) ℂ) : f (S' * A) = M • f A := by
    change (Vᴴ * G) * (S' * A) * U = M • ((Vᴴ * G) * A * U)
    rw [← Matrix.mul_assoc, hOut, Matrix.smul_mul, Matrix.smul_mul]
  have hOnQ (A : Matrix (Fin 4) (Fin 4) ℂ) : f (A * S) = M • f A := by
    have hIn : S * U = M • U := hU.1
    change (Vᴴ * G) * (A * S) * U = M • ((Vᴴ * G) * A * U)
    rw [← Matrix.mul_assoc, Matrix.mul_assoc ((Vᴴ * G) * A) S U, hIn, Matrix.mul_smul]
  have hAnti (a b : Lorentz.Vector) :
      partonSlash a * partonSlash b + partonSlash b * partonSlash a =
        (2 * ⟪a, b⟫ₘ) • 1 := by
    simpa only [← Complex.ofReal_ofNat, ← Complex.ofReal_mul, Complex.coe_smul] using
      parton_slash_anticomm a b
  have hGordon := schwinger_gordon_identity f S' S T M ⟪X, p'⟫ₘ ⟪X, p⟫ₘ hOnP hOnQ
    (hAnti X p') (hAnti X p)
  have hJ : ⟪X, p'⟫ₘ + ⟪X, p⟫ₘ = ⟪p + p', X⟫ₘ := by
    simp only [map_add, ContinuousLinearMap.add_apply, Lorentz.Vector.minkowskiProduct_symm X p,
      Lorentz.Vector.minkowskiProduct_symm X p']
    ring
  rw [hJ] at hGordon
  have hPauli : f (schwingerPauliStructure S' S T) =
      M • f T - (⟪p + p', X⟫ₘ / 2) • f 1 := eq_sub_of_add_eq' hGordon.symm
  change f (F₁ • T + (F₂ / M) • schwingerPauliStructure S' S T) =
    f ((F₁ + F₂) • T - (F₂ * ⟪p + p', X⟫ₘ / (2 * M)) • 1)
  have hCoefficient :
      F₂ / M * (⟪p + p', X⟫ₘ / 2) = F₂ * ⟪p + p', X⟫ₘ / (2 * M) := by
    field_simp [hM.ne']
    <;> ring
  rw [map_add, map_smul, map_smul, hPauli, smul_sub, smul_smul, smul_smul,
    div_mul_cancel₀ _ hM.ne', hCoefficient, map_sub, map_smul, map_smul]
  module

private theorem elastic_slash_trace_two (a b : Lorentz.Vector) :
    Matrix.trace (partonSlash a * partonSlash b) = 4 * (⟪a, b⟫ₘ : ℂ) := by
  have h := congrArg Matrix.trace (parton_slash_anticomm a b)
  rw [Matrix.trace_add, Matrix.trace_mul_comm (partonSlash b) (partonSlash a),
    Matrix.trace_smul, Matrix.trace_one] at h
  norm_num [smul_eq_mul] at h
  linear_combination h / 2

private theorem elastic_slash_chirality (v : Lorentz.Vector) :
    let G := LinearMap.toMatrix chiralBasis chiralBasis gamma5
    G * partonSlash v = -(partonSlash v * G) := by
  dsimp only [partonSlash]
  rw [← LinearMap.toMatrix_mul, gamma5_mul_gammaMatrix, map_neg, LinearMap.toMatrix_mul]

private theorem elastic_trace_anticomm (A : Matrix (Fin 4) (Fin 4) ℂ)
    (hAnti : (LinearMap.toMatrix chiralBasis chiralBasis gamma5) * A =
      -(A * (LinearMap.toMatrix chiralBasis chiralBasis gamma5))) : Matrix.trace A = 0 := by
  let G := LinearMap.toMatrix chiralBasis chiralBasis gamma5
  have hG : G * G = 1 := by
    dsimp only [G]
    rw [← LinearMap.toMatrix_mul, gamma5_mul_self, LinearMap.toMatrix_one]
  have h : Matrix.trace A = -Matrix.trace A := calc
    _ = Matrix.trace (A * G * G) := by rw [mul_assoc, hG, mul_one]
    _ = Matrix.trace (G * A * G) := by rw [Matrix.trace_mul_comm (A * G) G, ← mul_assoc]
    _ = _ := by rw [hAnti, neg_mul, mul_assoc, hG, mul_one, Matrix.trace_neg]
  linear_combination h / 2

private theorem elastic_slash_trace_one (a : Lorentz.Vector) :
    Matrix.trace (partonSlash a) = 0 :=
  elastic_trace_anticomm _ (elastic_slash_chirality a)

private theorem elastic_slash_trace_three (a b c : Lorentz.Vector) :
    Matrix.trace (partonSlash a * partonSlash b * partonSlash c) = 0 := by
  let G := LinearMap.toMatrix chiralBasis chiralBasis gamma5
  have hA : G * partonSlash a = -(partonSlash a * G) := elastic_slash_chirality a
  have hB : G * partonSlash b = -(partonSlash b * G) := elastic_slash_chirality b
  have hC : G * partonSlash c = -(partonSlash c * G) := elastic_slash_chirality c
  apply elastic_trace_anticomm
  change G * (partonSlash a * partonSlash b * partonSlash c) = _
  calc
    _ = (G * partonSlash a) * partonSlash b * partonSlash c := by noncomm_ring
    _ = -(partonSlash a * (G * partonSlash b) * partonSlash c) := by rw [hA]; noncomm_ring
    _ = partonSlash a * partonSlash b * (G * partonSlash c) := by rw [hB]; noncomm_ring
    _ = _ := by rw [hC]; noncomm_ring

set_option maxHeartbeats 1500000 in
private theorem elastic_gordon_trace (M GM bX bY : ℝ) (p p' X Y : Lorentz.Vector) :
    (1 / 2 : ℂ) * Matrix.trace
      ((partonSlash p' + M • 1) * (GM • partonSlash X - bX • 1) *
        (partonSlash p + M • 1) * (GM • partonSlash Y - bY • 1)) =
      ((2 * GM ^ 2 * (⟪p', X⟫ₘ * ⟪p, Y⟫ₘ + ⟪p', Y⟫ₘ * ⟪p, X⟫ₘ +
          (M ^ 2 - ⟪p', p⟫ₘ) * ⟪X, Y⟫ₘ) -
        2 * GM * bY * M * ⟪p + p', X⟫ₘ - 2 * GM * bX * M * ⟪p + p', Y⟫ₘ +
        2 * bX * bY * (⟪p', p⟫ₘ + M ^ 2) : ℝ) : ℂ) := by
  simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_sub, Matrix.sub_mul, Matrix.smul_mul,
    Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one, Matrix.trace_add, Matrix.trace_sub,
    Matrix.trace_smul, elastic_slash_trace_one, elastic_slash_trace_two, elastic_slash_trace_three,
    parton_dirac_current_trace, Matrix.trace_one, Fintype.card_fin, Nat.cast_ofNat,
    map_add, ContinuousLinearMap.add_apply, Lorentz.Vector.minkowskiProduct_symm X p,
    Lorentz.Vector.minkowskiProduct_symm Y p, Lorentz.Vector.minkowskiProduct_symm X p',
    Lorentz.Vector.minkowskiProduct_symm Y p', Complex.real_smul]
  push_cast
  ring

/-- The physical target spin average is the transverse Sachs tensor for two equal-mass
on-shell momenta. Contraction with arbitrary real `X, Y` determines its components. -/
theorem elastic_target_spin_average_eq_sachs (M F₁ F₂ : ℝ)
    (p p' X Y : Lorentz.Vector) (U V : Matrix (Fin 4) (Fin 2) ℂ) (hM : 0 < M)
    (hp : ⟪p, p⟫ₘ = M ^ 2) (hp' : ⟪p', p'⟫ₘ = M ^ 2)
    (hQ : ⟪p' - p, p' - p⟫ₘ ≤ 0)
    (hU : ElasticMassiveSpinPair M p U) (hV : ElasticMassiveSpinPair M p' V) :
    let J := p + p'
    let q := p' - p
    let Qsq := -⟪q, q⟫ₘ
    let τ := Qsq / (4 * M ^ 2)
    let GE := F₁ - τ * F₂
    let GM := F₁ + F₂
    let A := (GE ^ 2 + τ * GM ^ 2) / (1 + τ)
    elasticTargetSpinAverage M F₁ F₂ p p' X Y U V =
      ((A * ⟪J, X⟫ₘ * ⟪J, Y⟫ₘ -
        GM ^ 2 * (⟪q, X⟫ₘ * ⟪q, Y⟫ₘ + Qsq * ⟪X, Y⟫ₘ) : ℝ) : ℂ) := by
  intro J q Qsq τ GE GM A
  let G := LinearMap.toMatrix chiralBasis chiralBasis (gamma (Sum.inl 0))
  let b (Z : Lorentz.Vector) := F₂ * ⟪J, Z⟫ₘ / (2 * M)
  let B (Z : Lorentz.Vector) := GM • partonSlash Z - b Z • (1 : Matrix (Fin 4) (Fin 4) ℂ)
  let current (Z : Lorentz.Vector) := elasticTargetCurrent M F₁ F₂ p p' Z U V
  have hCurrent (Z : Lorentz.Vector) : current Z = Vᴴ * (G * B Z) * U := by
    simpa only [current, G, B, b, GM, J, Matrix.mul_assoc] using
      elastic_target_current_gordon M F₁ F₂ p p' Z U V hM hU hV
  have hHerm : (G * B Y)ᴴ = G * B Y := by
    have hG : Gᴴ = G := elastic_target_gamma_zero_adjoint
    have hY : (G * partonSlash Y)ᴴ = G * partonSlash Y := elastic_current_dirac_adjoint Y
    simp only [B, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_smul, star_trivial, hG, hY]
  have hAdj : (current Y)ᴴ = Uᴴ * (G * B Y) * V := by
    rw [hCurrent, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hHerm,
      Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
  have hGram :
      (∑ s, ∑ t, current X t s * star (current Y t s)) = ((current Y)ᴴ * current X).trace := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm]
  have hSumU : U * Uᴴ * G = partonSlash p + M • 1 := hU.2.2
  have hSumV : V * Vᴴ * G = partonSlash p' + M • 1 := hV.2.2
  have hTrace :
      ((current Y)ᴴ * current X).trace =
        Matrix.trace ((partonSlash p' + M • 1) * B X * (partonSlash p + M • 1) * B Y) := by
    rw [hAdj, hCurrent X]
    calc
      _ = ((Uᴴ * (G * B Y)) * (V * Vᴴ * (G * B X) * U)).trace := by
        simp only [Matrix.mul_assoc]
      _ = ((V * Vᴴ * (G * B X) * U) * (Uᴴ * (G * B Y))).trace := Matrix.trace_mul_comm _ _
      _ = ((V * Vᴴ * G) * B X * ((U * Uᴴ * G) * B Y)).trace := by
        simp only [Matrix.mul_assoc]
      _ = _ := by rw [hSumU, hSumV]; simp only [Matrix.mul_assoc]
  change (1 / 2 : ℂ) * (∑ s, ∑ t, current X t s * star (current Y t s)) = _
  rw [hGram, hTrace]
  simp only [B, elastic_gordon_trace]
  apply Complex.ofReal_inj.mpr
  have hQsq : Qsq = 2 * (⟪p', p⟫ₘ - M ^ 2) := by
    dsimp only [Qsq, q]
    simp only [map_sub, ContinuousLinearMap.sub_apply, Lorentz.Vector.minkowskiProduct_symm p p',
      hp, hp']
    ring
  have hTau : Qsq = 4 * M ^ 2 * τ := by
    dsimp only [τ]
    field_simp [hM.ne']
  have hPP : ⟪p', p⟫ₘ = M ^ 2 + 2 * M ^ 2 * τ := by nlinarith only [hQsq, hTau]
  have hProd :
      ⟪p', X⟫ₘ * ⟪p, Y⟫ₘ + ⟪p', Y⟫ₘ * ⟪p, X⟫ₘ =
        (⟪J, X⟫ₘ * ⟪J, Y⟫ₘ - ⟪q, X⟫ₘ * ⟪q, Y⟫ₘ) / 2 := by
    simp only [J, q, map_add, map_sub, ContinuousLinearMap.add_apply, ContinuousLinearMap.sub_apply]
    ring
  have hA : A = F₁ ^ 2 + τ * F₂ ^ 2 := by
    have hτ : 0 ≤ τ := div_nonneg (neg_nonneg.mpr hQ) (by positivity)
    have hDen : 1 + τ ≠ 0 := by positivity
    dsimp only [A, GE, GM]
    rw [div_eq_iff hDen]
    ring
  rw [hProd, hPP, hA, hTau]
  dsimp only [b, GM]
  field_simp [hM.ne']
  <;> ring

/-- The older longitudinal-sign representative and the conserved spin-half tensor have
identical contractions with the massless elastic lepton tensor. -/
theorem elastic_transverse_target_contraction_eq_lab (k k' J : Lorentz.Vector)
    (A GM : ℝ) (hk : ⟪k, k⟫ₘ = 0) (hk' : ⟪k', k'⟫ₘ = 0) :
    let q := k - k'
    let Qsq := ((2 * ⟪k, k'⟫ₘ : ℝ) : ℂ)
    (A : ℂ) * elasticLeptonTrace k k' J J -
        (GM : ℂ) ^ 2 * (elasticLeptonTrace k k' q q + Qsq * elasticLeptonMetricTrace k k') =
      (A : ℂ) * elasticLeptonTrace k k' J J +
        (GM : ℂ) ^ 2 * (elasticLeptonTrace k k' q q - Qsq * elasticLeptonMetricTrace k k') := by
  intro q Qsq
  rw [show elasticLeptonTrace k k' q q = 0 from elastic_lepton_trace_transverse k k' q hk hk']
  <;> ring

end Coelestis.NuclearPhysics
