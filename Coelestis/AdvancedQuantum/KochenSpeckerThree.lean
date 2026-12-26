import Coelestis.AdvancedQuantum.KochenSpecker
import Gleason.Continuity.Theorem
import Gleason.Harmonic.Sphere.SphericalBridge

/-!
# QA-12 · Kochen–Specker theorem in dimension 3, from Gleason's theorem

**Theory.** Kochen and Specker (1967): there is no noncontextual 0/1 value assignment on the
vectors of a three-dimensional real or complex Hilbert space, i.e. no `v : E → ℕ` with values in
`{0, 1}` and exactly one value 1 in every orthonormal basis (`IsKSAssignment`, defined in
`AdvancedQuantum.KochenSpecker`). This is the original dimension of the theorem; dimensions `≥ 4`
are `kochen_specker` (QA-12.1). Together they give every dimension `≥ 3`.

**Setting.** `E` is a real or complex (`RCLike 𝕜`) inner-product space with `finrank 𝕜 E = 3`;
the same `IsKSAssignment` as in QA-12.1 (values on all vectors, which only strengthens the result).

**Proof sketch (Gleason's route, as Gleason 1957 already remarked).** Fix an orthonormal basis
`e₀, e₁, e₂` of `E` and map the real unit sphere `S² ⊂ ℂ × ℝ ≅ ℝ³` into `E` by real coordinates.
Real orthogonality in `ℝ³` becomes `𝕜`-orthogonality in `E`, so `v` pulled back is a nonnegative
frame function on `S²` (every orthonormal triple has sum 1). By the continuity part of Gleason's
theorem in the vendored `gleason-theorem` library (`s2_nonnegative_frame_continuous`, QA-10), it is
continuous. A frame on `S²` contains a point of value 0 and a point of value 1, so by the
intermediate value theorem on the connected sphere it takes the value `1/2`, impossible for a
natural number.

**Not covered.** Infinite dimension, state-independent inequalities, and explicit finite
Kochen–Specker sets in dimension 3 (Kochen–Specker 117, Peres 33, Conway–Kochen 31); the proof
here is non-constructive through Gleason's continuity theorem.

Catalogue id QA-12 (proposed propositions QA-12.9, QA-12.10).
-/

namespace Coelestis.AdvancedQuantum

open Module
open GleasonS2Bridge SphericalHarmonics

/-- Real coordinates of a point of `ℂ × ℝ ≅ ℝ³`. -/
private noncomputable def ksCoord (p : WithLp 2 (ℂ × ℝ)) : Fin 3 → ℝ :=
  ![p.fst.re, p.fst.im, p.snd]

private lemma real_inner_eq_ksCoord (p q : WithLp 2 (ℂ × ℝ)) :
    inner ℝ p q = ∑ l, ksCoord p l * ksCoord q l := by
  rw [WithLp.prod_inner_apply]
  simp [ksCoord, Fin.sum_univ_three, Complex.inner]
  ring

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]

/-- The real-coordinate map `ℝ³ → E` along an orthonormal triple `e`. -/
private noncomputable def ksEmb (e : Fin 3 → E) (p : WithLp 2 (ℂ × ℝ)) : E :=
  ∑ l, ((ksCoord p l : ℝ) : 𝕜) • e l

private lemma inner_ksEmb {e : Fin 3 → E} (he : Orthonormal 𝕜 e) (p q : WithLp 2 (ℂ × ℝ)) :
    inner 𝕜 (ksEmb (𝕜 := 𝕜) e p) (ksEmb (𝕜 := 𝕜) e q) = ((inner ℝ p q : ℝ) : 𝕜) := by
  rw [ksEmb, ksEmb, he.inner_sum, real_inner_eq_ksCoord]
  simp [RCLike.ofReal_mul]

/-- **QA-12.9 · Kochen–Specker theorem, dimension 3.** On a real or complex inner-product space
of dimension 3 there is no Kochen–Specker value assignment. -/
theorem kochen_specker_three [FiniteDimensional 𝕜 E] (hdim : finrank 𝕜 E = 3) (v : E → ℕ) :
    ¬ IsKSAssignment 𝕜 v := by
  intro hv
  let e : Fin 3 → E := (stdOrthonormalBasis 𝕜 E) ∘ finCongr hdim.symm
  have he : Orthonormal 𝕜 e :=
    (stdOrthonormalBasis 𝕜 E).orthonormal.comp _ (finCongr hdim.symm).injective
  let w : spherePoint3 → ℕ := fun x => v (ksEmb (𝕜 := 𝕜) e x.1)
  have hunit : ∀ x : spherePoint3, inner ℝ x.1 x.1 = 1 := fun x => by
    rw [real_inner_self_eq_norm_sq, x.2]; norm_num
  have hnorm : ∀ x : spherePoint3, ‖ksEmb (𝕜 := 𝕜) e x.1‖ = 1 := fun x => by
    have h := inner_ksEmb he x.1 x.1
    rw [hunit, inner_self_eq_norm_sq_to_K] at h
    have h2 : ‖ksEmb (𝕜 := 𝕜) e x.1‖ ^ 2 = 1 := by exact_mod_cast h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h2
  -- every orthonormal triple of `S²` carries total value 1
  have htriple : ∀ x y z : spherePoint3, inner ℝ x.1 y.1 = 0 → inner ℝ x.1 z.1 = 0 →
      inner ℝ y.1 z.1 = 0 → w x + w y + w z = 1 := by
    intro x y z hxy hxz hyz
    have hon : Orthonormal 𝕜
        ![ksEmb (𝕜 := 𝕜) e x.1, ksEmb (𝕜 := 𝕜) e y.1, ksEmb (𝕜 := 𝕜) e z.1] := by
      rw [orthonormal_iff_ite]
      intro i j
      fin_cases i <;> fin_cases j <;>
        simp [inner_ksEmb he, hnorm, hxy, hxz, hyz, real_inner_comm x.1, real_inner_comm y.1]
    have hsum := hv.sum_eq_one hon (by simp [hdim])
    simpa [Fin.sum_univ_three, w, add_assoc] using hsum
  let f : spherePoint3 → ℝ := fun x => (w x : ℝ)
  have hframe : IsSphereFrameFunction f := by
    intro x y z hxy hxz hyz
    have h1 := htriple x y z hxy hxz hyz
    have h2 := htriple sphereE1 sphereE2 sphereE3 sphereE1_inner_sphereE2
      sphereE1_inner_sphereE3 sphereE2_inner_sphereE3
    simp only [f]
    exact_mod_cast h1.trans h2.symm
  have hcont : Continuous f :=
    s2_nonnegative_frame_continuous f hframe (fun x => Nat.cast_nonneg _)
  -- a point of value 0 and a point of value 1
  have h123 := htriple sphereE1 sphereE2 sphereE3 sphereE1_inner_sphereE2
      sphereE1_inner_sphereE3 sphereE2_inner_sphereE3
  obtain ⟨a, b, ha, hb⟩ : ∃ a b : spherePoint3, w a = 0 ∧ w b = 1 := by
    rcases Nat.eq_zero_or_pos (w sphereE1) with h1 | h1
    · rcases Nat.eq_zero_or_pos (w sphereE2) with h2 | h2
      · exact ⟨sphereE1, sphereE3, h1, by omega⟩
      · exact ⟨sphereE1, sphereE2, h1, by omega⟩
    · exact ⟨sphereE2, sphereE1, by omega, by omega⟩
  -- intermediate value theorem on the connected sphere
  have hconn : PreconnectedSpace S2 := by
    have hrank : 1 < Module.rank ℝ E3 := by
      rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num
    exact isPreconnected_iff_preconnectedSpace.mp
      (isConnected_sphere hrank (0 : E3) zero_le_one).isPreconnected
  have hval : (1 / 2 : ℝ) ∈ Set.range (f ∘ spherePoint3EquivS2.symm) := by
    apply intermediate_value_univ (spherePoint3EquivS2 a) (spherePoint3EquivS2 b)
      (hcont.comp spherePoint3EquivS2.symm.continuous)
    simp [f, ha, hb]
    norm_num
  obtain ⟨y, hy⟩ := hval
  have hle : w (spherePoint3EquivS2.symm y) ≤ 1 := hv.1 _
  simp only [Function.comp, f] at hy
  interval_cases h : w (spherePoint3EquivS2.symm y) <;> norm_num at hy

/-- **QA-12.10 · Kochen–Specker theorem, every dimension `≥ 3`.** On a real or complex
inner-product space of finite dimension at least 3 there is no Kochen–Specker value assignment
(QA-12.9 for dimension 3, QA-12.1 for dimension at least 4). -/
theorem kochen_specker_of_three_le [FiniteDimensional 𝕜 E] (hdim : 3 ≤ finrank 𝕜 E)
    (v : E → ℕ) : ¬ IsKSAssignment 𝕜 v := by
  rcases hdim.eq_or_lt with h | h
  · exact kochen_specker_three h.symm v
  · exact kochen_specker h v

end Coelestis.AdvancedQuantum
