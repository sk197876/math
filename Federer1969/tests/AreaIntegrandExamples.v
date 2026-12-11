(** Federer (1969), 5.1.9, p. 528. The empty exterior word
    gives the nonparametric area density of a zero-dimensional graph. *)
From mathcomp Require Import all_boot all_order all_algebra reals.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanLinearMaps FiniteCoordinates ExteriorGrading FiniteExteriorPowers
  ExteriorAlgebra ExteriorPowers GradedComponents SimpleZeroDegree
  CurrentZeroDegreeExteriorLaws InnerExteriorLowDegrees InnerNorm.
From Federer Require Import ParametricAreaIntegrand NonparametricAreaIntegrand.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.

(** Source for [nonparametric_area_empty_source_example]: the
    empty product in the sum of Federer 5.1.9, p. 528. *)
Lemma nonparametric_area_empty_source_example (R : realType) n
    (z : R_n R (0+n)) (L : Hom (R_n R 0) (R_n R n)) :
  nonparametric_integrand (@parametric_area_integrand R (0+n) 0) z L = 1.
Proof.
have he : e_lambda (@coordinate_basis R 0) (ord_tuple 0) =
    exterior_zeroth_inclusion (R_n R 0) 1.
  apply: val_inj.
  change (component_val (e_lambda (@coordinate_basis R 0) (ord_tuple 0)) =
    component_val (exterior_zeroth_inclusion (R_n R 0) 1)).
  by rewrite zeroth_inclusion_val /exterior_scalar scale1r e_lambdaE (tuple0 (ord_tuple 0))
    /= exterior_word_nil.
rewrite /nonparametric_integrand /parametric_integrand_on_maps /parametric_area_integrand
  he exterior_power_map_zeroth_scalar.
apply: inner_norm_value; first exact: ler01.
by rewrite exterior_inner_zeroth mulr1 expr1n.
Qed.
