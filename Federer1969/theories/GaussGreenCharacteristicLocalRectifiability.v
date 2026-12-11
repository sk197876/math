(** Federer (1969), 4.5.6, p. 478. The boundary of a measurable
    characteristic current is locally rectifiable if it is
    representable by integration, by 4.2.27. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  NormBoundedLinearTopology InnerNorm
  HilbertFormCompactness MetricClosedBalls EuclideanNormClosedBalls
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  CurrentOpenRestrictionIdentity CurrentSpaces CurrentBoundary
  CurrentBoundarySupport CurrentSupportGeometry CurrentSupportLinearUnion
  CurrentGermLocalGroup
  CurrentSupportAgreement CurrentIntegrationCriterion CurrentOpenRestriction
  SmoothCompactSet
  EuclideanCharacteristicCurrent OpenEuclideanCharacteristicCurrent
  EuclideanCharacteristicLocalNullAgreement
  IntegralCurrentClassesUP RectifiableCurrentWitnesses RectifiableCurrentBasic
  BoundaryRectifiabilityLocalReplacement BoundedCharacteristicRectifiable
  FlatChainLocalisationOpen MeasureUP MeasureBasic MeasureFiniteClosure
  TopologicalBorel.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section GaussGreenCharacteristicLocalRectifiability.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable j : nat.
Local Notation n := j.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation F := (@setT X).
Local Notation hF := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C k := (@current_space R h2 n F hF k).
Local Notation Spt k := (@current_support R h2 n F hF k).
Local Notation Bd := (@current_boundary R h2 n j F hF).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (euclidean_lebesgue_is_measure R n).
Local Notation char A hA := (@euclidean_characteristic_current R h2 n A hA).
Variable A : set X.
Hypothesis hA : measure_measurable Leb A.
Local Notation T := (Bd (char A hA)).

(** Source for [gauss_green_characteristic_boundary_flat_germ]:
    the measurable characteristic current agrees near a with a
    compact rectifiable characteristic current. Its boundary is
    an actual integral-flat germ, as used in Federer 4.5.6, p. 478. *)
Lemma gauss_green_characteristic_boundary_flat_germ (a : X) :
  exists Q : C j, @is_integral_flat_current R h2 n F hF j Q /\
    ~ Spt j (T - Q) a.
Proof.
pose K := @closed_ball_index R n a 1.
pose L := @closed_ball_index R n a 2.
pose B := A `&` smooth_compact_carrier K.
have hB : measure_measurable Leb B.
  apply: (measure_measurable_intersection hm hA).
  apply: (@euclidean_distribution_measure_borel R n).
  change (@borel_set XT [set x : XT | NX (x-a) <= 1]).
  rewrite -(@euclidean_norm_closed_ballE R n a 1).
  exact: (@closed_borel_set XT _ (@metric_closed_ball_closed R XT a 1)).
have hKL x : smooth_compact_carrier K x ->
    norm_domain_interior NX (smooth_compact_carrier L) x.
  move=> hx.
  have hx' : NX (x-a) < 2 by have : NX (x-a) <= 1 := hx; lra.
  have [r [hr hR]] := @norm_open_ball_domain_interior R X NX hNX a 2 x hx'.
  exists r; split=> // y hy; exact: ltW (hR y hy).
have hRect := @bounded_characteristic_rectifiable_neighbourhood R h2 n F hF
  K L hKL B hB (fun x hx=> hx.2).
rewrite /open_euclidean_characteristic_current current_open_restriction_identity
  in hRect.
exists (Bd (char B hB)); split.
- exists L, 0, (char B hB); split; first exact: rectifiable_current_zero.
  by split; [exact hRect|rewrite add0r].
pose W := [set x : XT | NX (x-a) < 1].
have hW : open W.
  rewrite openE=> x hx.
  apply: (@norm_domain_interior_neighbourhood R X NX hNX W x).1.
  exact: (@norm_open_ball_domain_interior R X NX hNX a 1 x hx).
have hWa : W a by rewrite /W /= subrr (real_seminorm_zero hNX.1) ltr01.
have hSupp : Spt n (char A hA - char B hB) `<=` F `&` ~` W.
  apply: (@current_support_difference_agreement R h2 n n F hF
    (char A hA) (char B hB) W hW).
  move=> phi hPhi.
  apply: (@euclidean_characteristic_current_local_null_agreement
    R h2 n A B W set0 hA hB (measure_empty hm) _ phi hPhi).
  by move=> x hx _; split; [move=> hxA; split=> //; exact: ltW hx|move=>
    [hxA _]].
rewrite -linearB=> hx.
have hx' := @current_boundary_support_subset R h2 n j F hF _ a hx.
exact: (hSupp a hx').2 hWa.
Qed.

(** Source for [gauss_green_characteristic_boundary_locally_rectifiable]:
    the first sentence of the proof of 4.5.6, p. 478. Apply the actual
    open-domain 4.2.27 with the local integral-flat boundary and the
    original integration-representable boundary. *)
Theorem gauss_green_characteristic_boundary_locally_rectifiable :
  @is_integration_representable_current R h2 n j F hF T ->
  @is_locally_rectifiable_current R h2 n F hF j T.
Proof.
move=> hT a ha.
have [Q [hQ hGerm]] := gauss_green_characteristic_boundary_flat_germ a.
have hRev : ~ Spt j (Q-T) a.
  rewrite -opprB => hS.
  have h := @current_support_linear_union R h2 n j F hF (-1) (T-Q) 0.
  rewrite scaleN1r addr0 in h.
  case: (h a hS) => hx; first exact: hGerm hx.
  exact: (@current_zero_has_empty_support R h2 n j F hF a hx).
have [r [hr [Z [hZ hBall]]]] := @flat_chain_localisation_open R h2 n F hF
  j Q T a hQ hT ha hRev.
exists Z; split; first exact hZ.
have hQZ : ~ Spt j (Q-Z) a.
  move=> hx; have h := hBall a hx.
  by rewrite subrr (real_seminorm_zero hNX.1) in h; lra.
have e : T-Z = (1:R)*:(T-Q) + (Q-Z) by rewrite scale1r addrA subrK.
rewrite e=> hS.
case: (@current_support_linear_union R h2 n j F hF 1 (T-Q) (Q-Z) a hS) => hx.
- exact: hGerm hx.
exact: hQZ hx.
Qed.
End GaussGreenCharacteristicLocalRectifiability.
