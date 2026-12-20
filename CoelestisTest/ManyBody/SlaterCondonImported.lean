import Coelestis.ManyBody.SlaterCondonImported
namespace CoelestisTest.ManyBody.Imported
open Coelestis.ManyBody.Imported
example (h : Matrix (Fin 1) (Fin 1) ℂ) (V : Matrix (Fin 1 × Fin 1) (Fin 1 × Fin 1) ℂ) :
  inner ℂ (QM.ManyBody.det (∅ : Finset (Fin 1))) (QM.ManyBody.toFockCLM (QM.ManyBody.ham h V) (QM.ManyBody.det ∅)) = 0 := by
  simpa using slaterCondon_diag h V (∅ : Finset (Fin 1))
end CoelestisTest.ManyBody.Imported
