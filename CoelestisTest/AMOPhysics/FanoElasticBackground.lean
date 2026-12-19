import Coelestis.AMOPhysics.FanoElasticBackground

open Coelestis.AMOPhysics

example : (fanoElasticResidue (-1)).im = -1 :=
  fano_elastic_residue_im (-1) (by norm_num [Complex.normSq_apply]) (by norm_num)
