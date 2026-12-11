(** Giusti (2003), section 10.4, equation (10.61), p. 369.
    The coordinate criterion is applied to the standard vector
    basis and the rank-one basis of the gradient space. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates FieldCoordinateExpansion Hom InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric
  FiniteNormMetricPolish HomCompositionDeterminant EuclideanRankOneInner EllipticCoordinateEnergy
  PartialFunctionBasic MeasureUP MeasurableFunctionUP TotalScalarLpUP.
From Giusti2003 Require Import DirichletFieldMeasurability.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletEuclideanMeasurability.
Variables (R : realType) (E : choiceType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation dotH := (@euclidean_hom_inner_product R m k).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation TY := (inner_metric_space hY).
Local Notation TH := (inner_metric_space hH).
Local Notation e := (@coordinate_basis R m).
Local Notation v := (@coordinate_basis R k).
Local Notation I := [the finType of ('I_m * 'I_k)%type].
Local Notation B ij := (@euclidean_rank_one_hom R m k (e ij.1) (v ij.2)).
Variable mu : set E -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation M f := (is_measure_measurable_function mu (partial_function_total f)).
Local Notation SC := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Local Notation MS f := (@is_measure_measurable_function R E [the topologicalType of SC]
  mu (total_scalar_function f)).

Theorem giusti_10_61_euclidean_value_measurable (u : E -> TY) :
  (forall j : 'I_k, MS (fun x => u x j)) -> M u.
Proof.
move=> hu.
have hSep := @finite_norm_metric_separable R Y (inner_norm hY) (inner_norm_real_norm hY)
  k v (@coordinate_basisP R k).
have h := @giusti_10_61_finite_coordinate_field_measurable R E Y [the finType of 'I_k]
  dotY hY mu hm hSep (fun j x => u x j) v hu.
have eU : (fun x => (\sum_(j < k) u x j *: v j : TY)) = u.
  apply: funext=> x; exact: (@field_coordinate_expansion R k (u x)).
by rewrite eU in h.
Qed.

Theorem giusti_10_61_euclidean_gradient_measurable (F : E -> TH) :
  (forall ij : I, MS (fun x => F x (e ij.1) ij.2)) -> M F.
Proof.
move=> hF.
have hBasis := @hom_rank_one_baseP R X Y m k e (@coordinate_basisP R m) v (@coordinate_basisP R k).
have hSep := @finite_norm_metric_separable R H (inner_norm hH) (inner_norm_real_norm hH) _ _ hBasis.
have h := @giusti_10_61_finite_coordinate_field_measurable R E H I
  dotH hH mu hm hSep (fun ij x => F x (e ij.1) ij.2) (fun ij => B ij) hF.
have eF : (fun x => (\sum_(ij : I) F x (e ij.1) ij.2 *: B ij : TH)) = F.
  apply: funext=> x; exact: esym (@elliptic_coordinate_hom_expansion R m k (F x)).
by rewrite eF in h.
Qed.
End DirichletEuclideanMeasurability.
