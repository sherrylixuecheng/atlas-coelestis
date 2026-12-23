import Coelestis.AMOPhysics.FanoElasticBackground

open Coelestis.AMOPhysics

example : (fanoElasticResidue (-1)).im = -1 :=
  fano_elastic_residue_im (-1) (by norm_num [Complex.normSq_apply]) (by norm_num)


-- Non-real unimodular background b = 3/5 + 4/5 i: the residue is -2 - i (q = 2), with
-- imaginary part -1 as the theorem requires.
example : fanoElasticResidue (3 / 5 + 4 / 5 * Complex.I) = -2 - Complex.I := by
  have hden : (3 / 5 + 4 / 5 * Complex.I - 1 : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.im h
    norm_num at this
  unfold fanoElasticResidue
  rw [div_eq_iff hden]
  ring_nf
  rw [Complex.I_sq]
  ring

example : (fanoElasticResidue (3 / 5 + 4 / 5 * Complex.I)).im = -1 :=
  fano_elastic_residue_im _ (by norm_num [Complex.normSq_apply])
    (by
      intro h
      have := congrArg Complex.re h
      norm_num at this)
