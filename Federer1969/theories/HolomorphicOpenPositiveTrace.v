(** Federer (1969), 4.2.29, pp. 434–435. Positivity on an
    open patch is the exact almost-everywhere positivity of
    the normalized current on that patch. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom ScalarRestriction ComplexScalarSealed
  FiniteCoordinates GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm HilbertFormCompactness NormDifferentialUP
  ComplexEuclideanCoordinates GradedComponents ExteriorGrading ExteriorSealed
  ExteriorMaps ComplexOrientation
  ComplexPairedVectors
  CurrentDomain CurrentSpaces CurrentIntegrationCriterion CurrentOpenRestriction
  CurrentOpenRestrictionVariation CurrentLocalOpenTraceRepresentation
  CurrentLocalOpenTraceDensity OpenSubtypeTraceMeasure NormalisedCurrentSealed
  NormalisedDistributionRepresentationUP DistributionIntegrationRepresentationUP
  MeasureUP MeasureAlmostUP MeasureAlmostBasic HolomorphicChainUP.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [positive_complex_vector_opposite_impossible]:
    the positive sign of an original paired representation
    in Federer 1.6.6, p. 27 excludes the opposite orientation
    in the coefficient assertion of 4.2.29, p. 435. *)
Lemma positive_complex_vector_opposite_impossible (R : realType)
    (V : lmodType (ComplexScalars.C R)) p
    (x : exterior_power (restricted_space (ComplexScalars.embed R) V) p) :
  @positive_complex_vector R V p x -> ~ @positive_complex_vector R V p (-x).
Proof.
move=> [_ [m [v [c [hm [hc e]]]]]] hNeg.
have en : component_val (-x) = (-c) *: component_val (paired_complex_vector v).
  change (-component_val x = (-c) *: component_val (paired_complex_vector v)).
  by rewrite e scaleNr.
have hn := (@positive_complex_vector_iff R V p (-x) m v (-c) hNeg.1 hm en).1
  hNeg.
by rewrite oppr_gt0 ltNge (ltW hc) in hn.
Qed.

Section HolomorphicOpenPositiveTrace.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation CX := (coordinate_space (ComplexScalars.C R) n).
Local Notation XR := (restricted_space (ComplexScalars.embed R) CX).
Local Notation X := (R_n R (n+n)).
Local Notation hB := (@euclidean_inner_productP R (n+n)).
Local Notation NX := (inner_norm hB).
Local Notation XT := (real_norm_metric_space (inner_norm_real_norm hB)).
Local Notation unpair := (@complex_from_real_coordinate_hom R n).
Local Notation p := (m+m)%N.
Local Notation Positive x := (@positive_complex_vector R CX p
  (@exterior_power_map R X XR (hom_as_linear unpair) p x)).
Variable W : set CX.
Local Notation WR := (unpair @^-1` W).
Hypothesis hW : forall x, WR x -> norm_domain_interior NX WR x.
Local Notation WT := (current_domain R (n+n) WR).
Local Notation C := (@current_space R h2 (n+n) WR hW p).
Variable T : C.
Variable hT : @is_integration_representable_current R h2 (n+n) p WR hW T.
Local Notation mu := (@NormalisedCurrent.measure R h2 (n+n) p WR hW T hT).
Local Notation eta := (@NormalisedCurrent.auxiliary_density R h2 (n+n) p WR
  hW T hT).

(** Source for [holomorphic_chain_positive_representative]:
    positivity in Federer 4.2.29, p. 434 uses the original
    normalized orientation for any representability proof. *)
Lemma holomorphic_chain_positive_representative (U : set CX) :
  @is_holomorphic_chain_positive R n h2 W hW U m T <->
  measure_almost_everywhere_on mu [set x : WT | U (unpair (set_val x))]
    [set x : WT | Positive (eta x)].
Proof.
rewrite measure_almost_everywhere_on_implication.
split.
- move=> [hT' hPos].
  have e : hT'=hT := Prop_irrelevance _ _.
  by rewrite e in hPos.
by move=> hPos; exists hT.
Qed.

Variable V : set X.
Hypothesis hV : forall x, V x -> norm_domain_interior NX V x.
Hypothesis hVW : V `<=` WR.
Local Notation VT := (current_domain R (n+n) V).
Local Notation inc := (@current_open_domain_inclusion R (n+n) V WR hVW).
Local Notation Q := (@current_open_restriction R h2 (n+n) p V WR hV hW hVW T).
Variable hQ : @is_integration_representable_current R h2 (n+n) p V hV Q.
Local Notation nu := (@NormalisedCurrent.measure R h2 (n+n) p V hV Q hQ).
Local Notation xi := (@NormalisedCurrent.auxiliary_density R h2 (n+n) p V hV
  Q hQ).

(** Source for [holomorphic_open_normalized_positive]: the
    positivity comparison on an exact open patch of an
    original current as used in Federer 4.2.29, pp. 434–435. *)
Theorem holomorphic_open_normalized_positive :
  measure_almost_everywhere_on mu [set x : WT | V (set_val x)]
    [set x | Positive (eta x)] <->
  measure_almost_everywhere nu [set x | Positive (xi x)].
Proof.
have hMeas := distribution_representation_measure
  (normalised_distribution_representation_laws
    (@NormalisedCurrent.laws R h2 (n+n) p V hV Q hQ)).
have hTrace := @current_local_open_restriction_variation R h2 (n+n) p
  V WR hV hW hVW T hT hQ.
have hEq := @current_local_open_density_almost_equal R h2 (n+n) p
  V WR hV hW hVW T hT hQ.
have hAE : measure_almost_everywhere_on mu [set x : WT | V (set_val x)]
    [set x | Positive (eta x)] <->
    measure_almost_everywhere nu [set x | Positive (eta (inc x))].
  rewrite hTrace /measure_almost_everywhere_on /measure_almost_everywhere
    /open_subtype_trace_measure.
  have e : inc @` (~` [set x : VT | Positive (eta (inc x))]) =
      [set x : WT | V (set_val x)] `\` [set x : WT | Positive (eta x)].
    apply/seteqP; split.
    - move=> y [x hX <-]; split; last exact hX.
      change (V (set_val (inc x))).
      by rewrite (@current_open_domain_inclusion_value R (n+n) V WR hVW x);
        exact (set_valP x).
    move=> y [hyV hyP].
    pose x : VT := exist _ (set_val y) (mem_set hyV).
    have eX : inc x = y.
      apply: val_inj.
      exact: (@current_open_domain_inclusion_value R (n+n) V WR hVW x).
    exists x; last exact eX.
    by change (~ Positive (eta (inc x))); rewrite eX.
  change (mu ([set x : WT | V (set_val x)] `\` [set x : WT | Positive (eta
  x)]) = 0%E
    <-> mu (inc @` (~` [set x : VT | Positive (eta (inc x))])) = 0%E).
  by rewrite e.
split; first move/hAE=> hPos.
- apply: (@measure_almost_everywhere_mono R VT nu hMeas _ _ _
    (measure_almost_everywhere_and hMeas hPos hEq)).
  by move=> x [hP hX]; change (Positive (xi x)); rewrite -hX.
move=> hPos; apply/hAE.
apply: (@measure_almost_everywhere_mono R VT nu hMeas _ _ _
  (measure_almost_everywhere_and hMeas hPos hEq)).
by move=> x [hP hX]; change (Positive (eta (inc x))); rewrite hX.
Qed.
End HolomorphicOpenPositiveTrace.
