(** Menne (2010), proof of 3.1, p. 379.
    The actual tangential derivative of a compact
    smooth scalar test is continuous and vanishes
    outside the same compact set. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm HilbertFormCompactness RealNormUP NormMetric
  Hom NormRegularity NormDifferentialUP NormClassOneUP NormClassOneDirectionalField
  NormClassZeroTopology SmoothCompactSet CompactSupportFunctionUP
  EllipticScalarGradient RealMetricBackground ScalarNormExtendedEmbedding.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FlatLayerTangentialDerivative.
Variables (R : realType) (k : nat).
Local Notation E := (R_n R k).
Local Notation N := (inner_norm (@euclidean_inner_productP R k)).
Local Notation hN := (inner_norm_real_norm (@euclidean_inner_productP R k)).
Local Notation X := (real_norm_metric_space hN).
Local Notation hS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun t : R^o => `|t|).
Variables (K : set X) (phi : E -> R^o).
Local Notation D := (elliptic_scalar_gradient setT phi).

Theorem menne_flat_layer_tangential_derivative (v : E) :
  compact K -> norm_class_all_orders hN hS setT phi ->
  (forall x, ~ K x -> phi x = 0) ->
  [ /\ (forall x, has_norm_differential N NS setT phi x (D x)),
    compactly_supported_continuous_functions (fun x : X => D x v) &
    forall x, ~ K x -> D x v = 0 ].
Proof.
move=> compact_K smooth_phi zero_phi.
have [D0 class_one] := (@norm_class_firstP R E R^o N NS hN hS setT phi).1 (smooth_phi 1%N).
have differential x := @norm_class_one_differential R E R^o N NS setT phi D0 class_one x Logic.I.
have gradient_eq x : D x = D0 x := elliptic_scalar_gradient_correct (differential x).
have differential_actual x : has_norm_differential N NS setT phi x (D x) by rewrite gradient_eq.
pose C := @Build_smooth_compact_set R E N hN setT K (fun _ _ => Logic.I) compact_K.
have zero_d x : ~ K x -> D x v = 0.
  move=> hx; rewrite (@norm_differential_zero_off_compact R E R^o N NS hN hS C phi D zero_phi differential_actual x hx).
  exact: hom_zeroE.
have continuous_d : continuous (fun x : X => (D x v : real_line_metric R)).
  move=> x.
  have yc := @norm_class_one_directional_continuous R E R^o N NS hN hS setT phi D0 v class_one.
  have c := @norm_class_zero_continuous_at R E R^o N NS hN hS setT (fun z => D0 z v) x yc Logic.I.
  have scalar_continuous := continuous_comp c (@scalar_norm_real_identity_continuous R (D0 x v)).
  have equal : (fun z : X => (D z v : real_line_metric R)) = (fun z : X => (D0 z v : real_line_metric R)).
    by apply: funext=> z; rewrite gradient_eq.
  by rewrite equal.
split; [exact differential_actual | | exact zero_d].
split; first exact continuous_d.
exact: (@real_function_compact_support_in_closed_set R X (fun x => D x v) K compact_K
  (compact_closed (@metric_hausdorff R X) compact_K) zero_d).
Qed.

End FlatLayerTangentialDerivative.
