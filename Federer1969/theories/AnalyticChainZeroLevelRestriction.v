(** Federer (1969), 4.3.18, p. 459. The trace on the
    time-zero section is the actual measurable restriction
    of the boundary. The support on the nonnegative side
    identifies the closed sublevel with the zero level. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct RealMetricBackground
  CurrentDomain CurrentSpaces CurrentSupportGeometry CurrentIntegrationCriterion
  CurrentRadonSupport CurrentMeasurableRestriction CurrentRestrictionAlmostSets
  CurrentSlicesUP NormalisedCurrentSealed NormalisedDistributionRepresentationUP
  DistributionIntegrationRepresentationUP MeasureAlmostUP MeasureAlmostBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AnalyticChainZeroLevelRestriction.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n))).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior N U x.
Local Notation C := (@current_space R h2 n U hU m).
Local Notation UT := (current_domain R n U).
Local Notation spt := (@current_support R h2 n U hU m).
Variable u : X -> R.
Hypothesis hu : continuous (u : XT -> real_line_metric R).
Variable P : C.
Hypothesis hP : @is_integration_representable_current R h2 n m U hU P.
Local Notation mu := (@NormalisedCurrent.measure R h2 n m U hU P hP).
Local Notation A := (@current_slice_closed_sublevel R n U u 0).
Local Notation B := (@current_slice_strict_superlevel R n U u 0).
Local Notation Z := (@current_slice_level R n U u 0).
Local Notation hA := (@current_slice_closed_sublevel_measurable R h2 n U hU u hu m P hP 0).
Local Notation hB := (@current_slice_strict_superlevel_measurable R h2 n U hU u hu m P hP 0).
Local Notation hZ := (@current_slice_level_measurable R h2 n U hU u hu m P hP 0).
Local Notation cut S hS := (@current_measurable_restriction R h2 n m U hU P hP S hS).

(** Source for [analytic_chain_zero_level_restriction]: the
    displayed equality (∂S)⌞ker p = ∂S - (∂S)⌞Z in Federer
    4.3.18, p. 459, by the complementary cut of 4.2.1, p. 395. *)
Lemma analytic_chain_zero_level_restriction :
  (forall x, spt P x -> 0 <= u x) -> P - cut B hB = cut Z hZ.
Proof.
move=> hSupp.
have hCompl (x : UT) : A x <-> ~B x.
  change ((u (set_val x)<=0) <-> ~(0<u (set_val x))).
  by rewrite leNgt; split=> /negP.
have h := @current_measurable_restriction_complement_pair R h2 n m U hU P hP A B hA hB hCompl.
have eA := congr1 (fun D : C => D-cut B hB) h.
rewrite addrK in eA; rewrite eA.
apply: (@current_measurable_restriction_almost_sets R h2 n m U hU P hP A Z hA hZ).
have hm := distribution_representation_measure (normalised_distribution_representation_laws
  (@NormalisedCurrent.laws R h2 n m U hU P hP)).
have hAE : measure_almost_everywhere mu [set x : UT | spt P (set_val x)] :=
  @current_radon_outside_support_null R h2 n m U hU P hP.
apply: (@measure_almost_everywhere_mono R UT mu hm _ _ _ hAE)=> x hx.
change ((u (set_val x)<=0) <-> u (set_val x)=0).
split; last by move=> ->.
move=> hl; apply/eqP.
by rewrite eq_le hl (hSupp _ hx).
Qed.
End AnalyticChainZeroLevelRestriction.
