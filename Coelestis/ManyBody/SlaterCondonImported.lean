import QM.ManyBody.Wavefunction.SlaterCondon
/-! MB-31 imported Slater–Condon rules, finite Fock space. -/
namespace Coelestis.ManyBody.Imported
open QM.ManyBody
variable {M : ℕ} (h : Matrix (Fin M) (Fin M) ℂ)
variable (V : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ)
 theorem slaterCondon_diag (S : Finset (Fin M)) :
    inner ℂ (det S) (toFockCLM (ham h V) (det S)) =
      ∑ i ∈ S, h i i + 2⁻¹ * ∑ i ∈ S, ∑ j ∈ S, (V (i, j) (i, j) - V (i, j) (j, i)) := by
  exact QM.ManyBody.slaterCondon_diag h V S
 theorem slaterCondon_single {S : Finset (Fin M)} {i a : Fin M} (hi : i ∈ S) (ha : a ∉ S) :
    inner ℂ (det (insert a (S.erase i))) (toFockCLM (ham h V) (det S)) =
      singleSign S i a * (h a i + 2⁻¹ * ∑ j ∈ S,
        (V (a, j) (i, j) - V (a, j) (j, i) - V (j, a) (i, j) + V (j, a) (j, i))) := by
  exact QM.ManyBody.slaterCondon_single h V hi ha
 theorem slaterCondon_double {S : Finset (Fin M)} {i j a b : Fin M} (hi : i ∈ S) (hj : j ∈ S)
    (hij : i ≠ j) (ha : a ∉ S) (hb : b ∉ S) (hab : a ≠ b) :
    inner ℂ (det (insert a (insert b ((S.erase i).erase j)))) (toFockCLM (ham h V) (det S)) =
      doubleSign S i j a b * (2⁻¹ * (V (a, b) (i, j) - V (a, b) (j, i) - V (b, a) (i, j) + V (b, a) (j, i))) := by
  exact QM.ManyBody.slaterCondon_double h V hi hj hij ha hb hab
 theorem slaterCondon_eq_zero {S T : Finset (Fin M)} (h3 : 3 ≤ (S \ T).card) :
    inner ℂ (det T) (toFockCLM (ham h V) (det S)) = 0 := by
  exact QM.ManyBody.slaterCondon_eq_zero h V h3
end Coelestis.ManyBody.Imported
