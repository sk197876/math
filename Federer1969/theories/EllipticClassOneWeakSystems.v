(** Federer (1969), 5.2.3, p. 536: the weak identity and
    shifted coercivity on compactly supported class-one tests,
    obtained via regularization in the original open domain. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets
  reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts InnerProductUP InnerNorm InnerMetric
  HilbertFormCompactness NormMetric NormRegularity CurrentMapDifferential
  EuclideanLebesgueDimensions SymmetricForms MeasureRestriction
  PartialFunctionUP PartialFunctionBasic SmoothCompactSet EllipticL2 EllipticSystemForms.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ClassOneWeakSystems.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation J := (@euclidean_inner_product R k).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation T := (inner_metric_space hX).
Variable U : set X.
Local Notation mu :=
  (measure_restrict (@euclidean_lebesgue_measure R m) [set x : T | U x]).
Local Notation D := (@current_map_differential R m k U).
Variable A : X -> S_m H R^o 2.

(** Source for [is_elliptic_class_one_weak_equation]: the
    first identity extended to class-one compact tests in
    Federer 5.2.3, p. 536. *)
Definition is_elliptic_class_one_weak_equation (lambda : R)
    (Omega : partial_function T H) (chi : partial_function T Y) (f : X -> Y) :=
  forall (theta : X -> Y) (K : smooth_compact_set GX U),
  norm_class GX GY U theta 1%N ->
  (forall x, ~ smooth_compact_carrier K x -> theta x=0) ->
  exists (b a p q : R),
    is_elliptic_energy U A (D f) (D theta) b /\
    elliptic_l2_pairing mu J (partial_function_total f) (partial_function_total theta) a%:E /\
    elliptic_l2_pairing mu Q Omega (partial_function_total (D theta)) p%:E /\
    elliptic_l2_pairing mu J chi (partial_function_total theta) q%:E /\
    b+lambda*a=p+q.

(** Source for [is_elliptic_class_one_shifted_coercivity]:
    the second identity extended to class-one compact tests
    in Federer 5.2.3, p. 536. *)
Definition is_elliptic_class_one_shifted_coercivity (lambda c : R) :=
  forall (theta : X -> Y) (K : smooth_compact_set GX U),
  norm_class GX GY U theta 1%N ->
  (forall x, ~ smooth_compact_carrier K x -> theta x=0) ->
  exists (b a s : R),
    is_elliptic_energy U A (D theta) (D theta) b /\
    elliptic_l2_pairing mu J (partial_function_total theta) (partial_function_total theta) a%:E /\
    is_elliptic_gradient_square U (D theta) s /\
    c*s<=b+lambda*a.
End ClassOneWeakSystems.
