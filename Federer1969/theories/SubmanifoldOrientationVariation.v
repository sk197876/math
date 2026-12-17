(** Federer (1969), 4.1.31(1), p. 389. The variation of
    the current of a unit oriented submanifold is its Hausdorff
    measure on the original domain, by 4.1.7, p. 358.
    In 4.3.18, p. 459, this variation is carried by positive time. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  CurrentSpaces CurrentDomain CurrentCoefficientNorms CurrentIntegrationCriterion
  NormalisedCurrentSealed CurrentAlmostUnitRepresentationVariation
  CurrentMeasurableRestriction CurrentMeasurableRestrictionVariation CurrentMeasurableRestrictionWhole
  CurrentSlicesUP SmoothCompactSet
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP SubmanifoldOrientationCurrentRepresentation
  SubmanifoldOrientationExtension EuclideanSubmanifoldUP
  HausdorffMeasure MeasureUP MeasureBasic MeasureRestriction OpenSubspaceMeasure
  MeasureAlmostUP MeasureAlmostBasic.
From Federer Require Import CurrentRestrictionAlmostSets MeasureSplit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubmanifoldOrientationVariation.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation VT := (real_norm_metric_space (@current_vector_mass_real_norm R h2 n m)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior N U x.
Local Notation UT := (current_domain R n U).
Local Notation C := (@current_space R h2 n U hU m).
Local Notation H := (@hausdorff_measure R XT m).
Local Notation Rep := (@is_integration_representable_current R h2 n m U hU).
Local Notation Mu S hS := (@NormalisedCurrent.measure R h2 n m U hU S hS).
Local Notation Cut S hS A hA := (@current_measurable_restriction R h2 n m U hU S hS A hA).
Variable B : set XT.
Variable eta : set_type B -> VT.
Hypotheses (hBU : B `<=` U)
  (hB : @is_euclidean_submanifold R n m 1%N B)
  (hF : forall K : set XT, compact K -> K `<=` U -> (H (B `&` K) < +oo)%E)
  (hEta : @is_submanifold_orienting_field R h2 n m B eta).
Variable T : C.
Hypothesis hT : @is_submanifold_orientation_current R h2 n m U hU B eta T.
Variable hP : Rep T.
Local Notation tau := (@open_subspace_measure R XT U (measure_restrict H B)).

(** Source for [submanifold_unit_orientation_variation]: the
    variation of the unit oriented current of Federer 4.1.31(1),
    p. 389, calculated with the original normalized representation. *)
Theorem submanifold_unit_orientation_variation : Mu T hP=tau.
Proof.
have [g [hOn [hOff [_ [_ hRep]]]]] :=
  @submanifold_orientation_current_representation R h2 n m U hU B eta hBU hB hF hEta T hT.
have hOnly : measure_almost_everywhere tau [set x : UT | B (set_val x)].
  rewrite /measure_almost_everywhere /open_subspace_measure /measure_restrict.
  have e : B `&` (@set_val X U @` (~` [set x : UT | B (set_val x)])) = set0.
    apply/seteqP; split=> x; last by move=> [].
    by move=> [hx [y hy he]]; apply: hy; rewrite /= he.
  by rewrite e (measure_empty (@hausdorff_measure_is_measure R XT m)).
have [g0 [h0On [_ [_ h0Unit]]]] := @submanifold_orientation_measurable_extension R h2 n m B eta hB hEta.
have hUnit : measure_almost_everywhere tau [set x : UT | @current_vector_mass R h2 n m (g (set_val x)) = 1].
  apply: (measure_almost_everywhere_mono (distribution_representation_measure hRep) _ hOnly)=> x hx.
  pose b : set_type B := exist _ (set_val x) (mem_set hx).
  change (@current_vector_mass R h2 n m (g (set_val b))= 1).
  by rewrite (hOn b) -(h0On b); exact: h0Unit b.
exact: (@current_almost_unit_representation_variation R h2 n m U hU T tau
  (fun x => g (set_val x)) hRep hUnit hP).
Qed.

(** Source for [submanifold_orientation_cut_carried]: the
    compact cut of the positive-time current in Federer
    4.3.18, p. 459, is unchanged by restriction to positive time. *)
Theorem submanifold_orientation_cut_carried (A Z : set UT)
    (hA : measure_measurable (Mu T hP) A)
    (hS : Rep (Cut T hP A hA))
    (hZ : measure_measurable (Mu (Cut T hP A hA) hS) Z) :
  (forall x : UT, B (set_val x) -> Z x) ->
  Cut (Cut T hP A hA) hS Z hZ = Cut T hP A hA.
Proof.
move=> hZB.
pose S := Cut T hP A hA.
have hm := distribution_representation_measure (normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n m U hU S hS)).
have hN : measure_almost_everywhere (Mu S hS) [set x | Z x <-> setT x].
  rewrite /measure_almost_everywhere /S (@current_measurable_restriction_variation R h2 n m U hU T hP A hA hS).
  rewrite submanifold_unit_orientation_variation /measure_restrict /open_subspace_measure /measure_restrict.
  suff e : B `&` (@set_val X U @` (A `&` (~` [set x : UT | Z x <-> setT x]))) = set0.
    by rewrite e (measure_empty (@hausdorff_measure_is_measure R XT m)).
  apply/seteqP; split=> x; last by move=> [].
  move=> [hx [y [hy hNot] he]]; apply: hNot; split; first by [].
  by move=> _; apply: hZB; rewrite he.
have eS := @current_measurable_restriction_almost_sets R h2 n m U hU S hS
  Z setT hZ (measure_measurable_whole hm) hN.
by rewrite eS current_measurable_restriction_whole.
Qed.
End SubmanifoldOrientationVariation.
