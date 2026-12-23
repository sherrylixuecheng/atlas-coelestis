import Coelestis.CriticalPhenomena.MerminWagnerSpinSum

/-! Tests for CP-77: Heisenberg double-commutator sum and transverse intensity budget,
on a single site carrying `X = σˣ/2`, `Y = σʸ`, `Z = σᶻ`. These obey the three bracket
relations of `MWSpinSites` (`⁅X,Y⁆ = i Z`, `⁅X,Z⁆ = -i Y`). -/

open Coelestis.CriticalPhenomena Matrix
open scoped Matrix ComplexConjugate

private noncomputable def halfX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1 / 2; 1 / 2, 0]
private noncomputable def pauliY : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -Complex.I; Complex.I, 0]
private noncomputable def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

private theorem halfX_herm : halfXᴴ = halfX := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    norm_num [halfX, Matrix.conjTranspose_apply, Complex.star_def]

private theorem single_site :
    MWSpinSites (fun _ : Unit => halfX) (fun _ => pauliY) (fun _ => pauliZ) where
  herm := fun _ => halfX_herm
  xx := fun _ _ => by rw [Ring.lie_def, sub_self]
  xy := fun _ => by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [halfX, pauliY, pauliZ, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two,
        Complex.ext_iff] <;> norm_num
  xz := fun _ => by
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [halfX, pauliY, pauliZ, Ring.lie_def, Matrix.mul_apply, Fin.sum_univ_two,
        Complex.ext_iff] <;> norm_num
  xy_off := fun i j hij => absurd (Subsingleton.elim i j) hij
  xz_off := fun i j hij => absurd (Subsingleton.elim i j) hij

/-- CP-77.1 on the concrete site: one self-bond with `J = 1`, field `b = 1`, weight `u = 1`. -/
example :=
  mw_exchange_sum (E := Unit) (fun _ => ()) (fun _ => ()) (fun _ => (1 : ℝ)) 1
    single_site (fun _ => (1 : ℂ))

/-- CP-77.2 with one mode `u = 1` (complete with `c = 1`), uniform Gibbs weights on
`Fin 2`, and the Hermitian site operator `σˣ/2`. -/
example :=
  mw_intensity_budget (fun _ : Fin 2 => (1 / 2 : ℝ)) (fun (_ : Unit) (_ : Unit) => (1 : ℂ)) 1
    (by intro i j; cases i; cases j; simp) (fun _ => halfX) (fun _ => halfX_herm)

/-- The Parseval identity behind the budget, for two modes of weight one (`c = 2`). -/
example (Y : Unit → Matrix (Fin 2) (Fin 2) ℂ) (hy : ∀ i, (Y i)ᴴ = Y i) :
    (∑ k : Bool, ((mwSpinMode (fun _ : Unit => (1:ℂ)) Y)ᴴ *
      mwSpinMode (fun _ => 1) Y + mwSpinMode (fun _ => 1) Y *
      (mwSpinMode (fun _ => 1) Y)ᴴ)) = (2 * ((2:ℝ):ℂ)) • ∑ i, Y i * Y i := by
  exact mw_spin_parseval (fun _ : Bool => fun _ : Unit => 1) 2
    (by intro i j; cases i; cases j; norm_num) Y hy

/-- Known answer: the mode with weight 2 on `σˣ/2` has off-diagonal entry 1. -/
example : mwSpinMode (fun _ : Unit => (2 : ℂ)) (fun _ => halfX) 0 1 = 1 := by
  norm_num [mwSpinMode, halfX, Matrix.sum_apply]

/-- Known answer: the uniform average of `σᶻ` on `Fin 2` vanishes. -/
example : mwAverage (fun _ : Fin 2 => (1 / 2 : ℝ)) pauliZ = 0 := by
  norm_num [mwAverage, pauliZ, Fin.sum_univ_two]
