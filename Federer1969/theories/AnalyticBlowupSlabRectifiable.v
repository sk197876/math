(** Federer (1969), 4.3.18, p. 459. At a null upper level the
    open-closed slab cut is the open cut of the same rectifiable
    current. Both retain the exact mass in the slab. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  RealMetricBackground CovariantMeasureOpenMeasurability
  CurrentSpaces CurrentDomain CurrentIntegrationCriterion CurrentMeasurableRestriction
  CurrentSlicesUP CurrentSliceRelations CurrentRestrictionAlmostSets NormalisedCurrentSealed NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic MeasureFiniteClosure
  IntegralCurrentClassesUP AdmissibleDeformationRectifiableIndex.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticBlowupSlabRectifiable.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n))).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior N U x.
Local Notation UT := (current_domain R n U).
Local Notation C := (@current_space R h2 n U hU m).
Local Notation Rect := (@is_rectifiable_current R h2 n U hU m).
Variable u : X -> R.
Hypothesis hu : continuous (u : XT -> real_line_metric R).
Variable S : C.
Hypothesis hS : @is_integration_representable_current R h2 n m U hU S.
Local Notation μ := (@NormalisedCurrent.measure R h2 n m U hU S hS).
Local Notation Band e := (@current_slice_open_closed_band R n U u 0 e).
Local Notation Cut A hA := (@current_measurable_restriction R h2 n m U hU S hS A hA).

(** Source for [analytic_blowup_slab_rectifiable]: the cut
    of the current in Federer 4.3.18, p. 459, by the
    null-level property of 4.2.1, p. 395, and the rectifiable
    open restriction in 4.2.2, p. 398. *)
Lemma analytic_blowup_slab_rectifiable e :
  Rect S -> μ (@current_slice_level R n U u e) = 0%E ->
  Rect (Cut (Band e) (@current_slice_open_closed_band_measurable R h2 n U hU u hu m S hS 0 e)).
Proof.
move=> hR hZero.
pose O : set XT := [set x | 0<u x /\ u x<e].
pose A : set UT := [set x | O (set_val x)].
have hO : @open XT O := openI (@real_strict_upper_level_open R XT u 0 hu)
  (@real_strict_lower_level_open R XT u e hu).
have hm := distribution_representation_measure (normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n m U hU S hS)).
have hA : measure_measurable μ A := measure_measurable_intersection hm
  (@current_slice_strict_superlevel_measurable R h2 n U hU u hu m S hS 0)
  (@current_slice_strict_sublevel_measurable R h2 n U hU u hu m S hS e).
have hAe : measure_almost_everywhere μ [set x : UT | Band e x <-> A x].
  rewrite /measure_almost_everywhere.
  apply: (@measure_null_subset R UT μ hm _ _ _ hZero)=> x hx.
  change (u (set_val x) = e).
  case: (pselect (u (set_val x) = e))=> // hNe.
  exfalso; apply: hx; change (Band e x <-> A x); split.
  - move=> [hPos hLe]; split; first exact hPos.
    have hn : u (set_val x) != e by apply/eqP.
    by rewrite lt_neqAle hn hLe.
  - by move=> [hPos hLt]; split; [exact hPos|exact: ltW hLt].
have eCut := @current_measurable_restriction_almost_sets R h2 n m U hU S hS (Band e) A
  (@current_slice_open_closed_band_measurable R h2 n U hU u hu m S hS 0 e) hA hAe.
rewrite eCut.
exact: (@rectifiable_current_open_restriction R h2 n U hU m S hS O hO hA hR).
Qed.
End AnalyticBlowupSlabRectifiable.
