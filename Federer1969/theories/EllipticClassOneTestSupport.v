(** Federer (1969), 5.2.3, p. 536: a compactly supported
    class-one test vanishes with its actual gradient off the
    compact set. The original domain is kept in the weak equation. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom GrassmannAbbreviations RealNormUP NormMetric
  NormRegularity NormRegularityOperations NormRegularityLocal
  NormClassOneUP NormClassOneDirectionalField NormDifferentialUP NormDifferentialLocal
  NormDifferentialLocalAgreement CurrentMapDifferential CurrentClassOneCompactPlateau
  EuclideanInnerProduct InnerNorm InnerMetric HilbertFormCompactness
  SmoothCompactSet NormBoundedLinearTopology.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ClassOneTestSupport.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation T := (real_norm_metric_space GX).
Variable U : set X.
Variable K : smooth_compact_set GX U.
Variable f : X -> Y.
Hypothesis hF : norm_class GX GY U f 1%N.
Hypothesis hOff : forall x, ~ smooth_compact_carrier K x -> f x=0.
Local Notation D := (@current_map_differential R m k U f).
Local Notation D0 := (@current_map_differential R m k setT f).

(** Source for [elliptic_class_one_test_whole_extension]:
    the ambient representatives supported in U in the
    regularization of Federer 5.2.3, p. 536. *)
Lemma elliptic_class_one_test_whole_extension : norm_class GX GY setT f 1%N.
Proof.
have hClosed : @closed T (smooth_compact_carrier K) :=
  compact_closed (@metric_hausdorff R T) (smooth_compact_is_compact K).
apply: norm_class_local_representatives=> x _.
case: (pselect (U x))=> hx.
- exists U,f; split; first exact: hx.
  split; first by [].
  split; first exact: hF.
  by [].
pose W := (~` smooth_compact_carrier K)%classic.
have hOpen : @open T W := closed_openC hClosed.
have hInterior y (hy : W y) : norm_domain_interior NX W y :=
  (norm_domain_interior_neighbourhood GX W y).2 (open_nbhs_nbhs (conj hOpen hy)).
exists W,(fun _ : X => (0:Y)); split.
- move=> hxK; exact: hx (smooth_compact_in_domain K x hxK).
split; first by [].
split; first exact: norm_class_constant hInterior.
by move=> y hy; rewrite hOff.
Qed.

(** Source for [elliptic_class_one_test_gradient_zero]:
    the actual gradient has the same compact support bound
    in the regularization of Federer 5.2.3, p. 536. *)
Lemma elliptic_class_one_test_gradient_zero :
  forall x, U x -> ~ smooth_compact_carrier K x -> D x=0.
Proof.
move=> x hx hOffx.
have hClass := (@norm_class_firstP R X Y NX NY GX GY setT f).1
  elliptic_class_one_test_whole_extension.
have hD0 := @current_class_one_map_differential_actual R m k setT f hClass.
pose C := @Build_smooth_compact_set R X NX GX setT (smooth_compact_carrier K)
  (fun _ _=>Logic.I) (smooth_compact_is_compact K).
have hZ := @norm_differential_zero_off_compact R X Y NX NY GX GY C f D0 hOff
  (fun y => hD0 y Logic.I) x hOffx.
have hDiff : D x = D0 x.
  apply: current_map_differential_unique.
  have hInterior := (@norm_class_continuous R X Y NX NY GX GY U f 1%N hF x hx).1.
  exact (@norm_differential_restrict R X Y NX NY setT U f x (D0 x)
    (fun _ _=>Logic.I) hInterior (hD0 x Logic.I)).
by rewrite hDiff hZ.
Qed.
End ClassOneTestSupport.
