(** Kolasiński, Lemma 10.13(1). Translate the Hausdorff cuts to the
    centre of comparison and retain both their measure and integrals. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric CoveringFamilyUP MetricClosedBalls
  HausdorffMeasure HausdorffClosedCoverAgreement HausdorffIsometryMeasurability
  MeasureUP MeasureBasic MeasurePushforward MeasureSubsetIntegral InjectiveSubsetIntegralTransport
  PartialFunctionUP PartialFunctionBasic PartialFunctionPrecomposition ExtendedRealOrderTopology.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonDyadicTranslation.
Variables (R : realType) (n m : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation H := (@hausdorff_measure R X m).
Variables (A : set X) (a : X).
Local Notation centre := (fun z : X => (z-a : X)).
Local Notation translate := (fun z : X => (z+a : X)).
Local Notation A0 := (centre @` A).
Local Notation cut0 r := (A0 `&` @metric_closed_ball R X (0:X) r).
Local Notation cut r := (A `&` @metric_closed_ball R X a r).

Theorem mk2_10_13_comparison_cut_translation :
  (measure_measurable H A -> measure_measurable H A0) /\
  (forall r, H (cut0 r) = H (cut r)) /\
  forall r (g : partial_function X (extended_real_line R)) w,
    is_measure_subset_integral H (cut0 r) g w <->
    is_measure_subset_integral H (cut r) (partial_function_precompose centre g) w.
Proof.
have cancel_c : cancel centre translate by move=> z; exact: subrK.
have cancel_t : cancel translate centre by move=> z; exact: addrK.
have isometry x y : mdist (centre x) (centre y) = mdist x y.
  by rewrite !inner_metric_distanceE opprB addrA subrK.
have centred_distance z : mdist (0:X) (centre z) = mdist a z.
  by rewrite -{1}(subrr a) isometry.
have pullback r : centre @^-1` cut0 r = cut r.
  apply/seteqP; split=> z.
  - move=> [[y Ay yz] Bz]; split.
    + have same := can_inj cancel_c yz; by rewrite -same.
    by move: Bz; rewrite /metric_closed_ball /mkset centred_distance.
  move=> [Az Bz]; split; first by exists z.
  by rewrite /metric_closed_ball /mkset centred_distance.
have push := @hausdorff_bijective_isometry_pushforward R X X centre translate cancel_c cancel_t isometry m.
split.
- exact: (@hausdorff_bijective_isometry_measurable R X X centre translate cancel_c cancel_t isometry m A).
split.
- move=> r; have h := congr1 (fun mu => mu (cut0 r)) push.
  by rewrite /measure_pushforward pullback in h; exact: esym h.
move=> r g w.
have h := @injective_image_subset_integral_iff R X X H H (@hausdorff_measure_is_measure R X m)
  centre (cut0 r) g w (can_inj cancel_c) push.
by rewrite pullback in h.
Qed.

End ComparisonDyadicTranslation.
