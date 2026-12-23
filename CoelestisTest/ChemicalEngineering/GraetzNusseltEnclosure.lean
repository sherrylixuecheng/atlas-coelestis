import Coelestis.ChemicalEngineering.GraetzNusseltEnclosure
import Coelestis.ChemicalEngineering.GraetzModeExistence

open Coelestis.ChemicalEngineering Set

example : ∃ P : ℝ → ℝ, 0 < P (1/2) ∧ P 1 = 0 := by
  obtain ⟨P,K,D,_,_,_,hp,h⟩ := graetz_lower_certificate
  exact ⟨P,(h (1/2) (by constructor <;> norm_num)).2.2.1,hp⟩

-- The certificate pins the actual first Graetz mode: applying the enclosure theorem to the
-- positive mode constructed in CE-10 gives 7.313 < λ₁ < 7.314 (Nusselt number q/2 ≈ 3.6566).
example : ∃ q : ℝ, ∃ R J : ℝ → ℝ, 0 < q ∧ (∀ r ∈ Ioo (0 : ℝ) 1, 0 < R r) ∧
    R 1 = 0 ∧ (∀ r ∈ Ioo (0 : ℝ) 1, HasDerivAt J (-q * (r * (1 - r ^ 2)) * R r) r) ∧
    7.313 < q ∧ q < 7.314 := by
  obtain ⟨q, R, J, hq, -, hR, hJ, hj, hr, hpos, he⟩ := graetz_positive_mode_exists
  have hEnc := graetz_nusselt_enclosure R J q hR hJ hj hr hpos
    (fun r hr' => by simpa [graetzRadialWeight] using he r hr')
  refine ⟨q, R, J, hq, hpos, hr, fun r hr' => (he r hr').2, ?_, ?_⟩ <;> linarith [hEnc.1, hEnc.2]
