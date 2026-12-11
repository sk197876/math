(** Federer (1969), 4.5.9, p. 487. A scalar graph action with a
    continuous weight is represented by the graph image of Lebesgue
    measure and the corresponding scalar multivector density. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormMetricScaleContinuity
  InnerNorm RealMetricBackground GrassmannAbbreviations EuclideanInnerProduct
  HilbertFormCompactness
  CurrentDomain CurrentSpaces CurrentCoefficientNorms CurrentDiracDensity
  CurrentIntegrationCriterion CurrentContinuousOpenDensity
  CurrentRepresentedDensityVariation CurrentZeroDegreeExteriorLaws
  CurrentMultivectorDual MultivectorDualSealed NormalisedCurrentSealed
  DistributionIntegrationRepresentationUP OpenCurrentDensityUP
  ExteriorGrading FiniteExteriorPowers AlternatingZero AlternatingPairing
  Bilinear LipschitzUP
  EuclideanLebesgueDimensions EuclideanLebesgueCompactInner
  EuclideanRadonNormPresentation EuclideanFullDomainMeasure
  MeasureUP MeasureDensity MeasurePushforward MeasureIntegralUP
  RadonProperPushforward RadonWeightedPushforwardIntegral
  SummableRealFunctionUP NormalTopSlabForm SubgraphGraphMap SubgraphGraphRadon.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphScalarGraphRepresentation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation X := (R_n R (n + 1)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation EZ := (real_norm_metric_space hNZ).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation D := (@current_test_space R h2 (n + 1) setT hU 0).
Local Notation C := (@current_space R h2 (n + 1) setT hU 0).
Local Notation tv := (@current_test_value R h2 (n + 1) setT hU 0).
Local Notation cv := (@current_value R h2 (n + 1) setT hU 0).
Local Notation hVN := (@current_vector_mass_real_norm R h2 (n + 1) 0).
Local Notation VN := (@current_vector_mass R h2 (n + 1) 0).
Local Notation one := (@current_scalar_multivector_unit R (n + 1)).

Variable f : Z -> R.
Hypothesis hLip : @is_locally_metric_lipschitz R EZ
  (real_norm_metric_space hNA) setT f.
Local Notation lift := (fun x : EZ => @euclidean_full_domain_point R (n + 1)
  (subgraph_graph_map f x)).
Local Notation gamma := (measure_pushforward lift Leb).
Local Notation rep :=
  (@is_integration_representable_current R h2 (n + 1) 0 setT hU).
Local Notation var Q hQ :=
  (@NormalisedCurrent.measure R h2 (n + 1) 0 setT hU Q hQ).
Local Notation coef psi y := (zero_form_value (tv psi (set_val y))).

(** Source for [subgraph_scalar_graph_action_representation]: the two
    scalar graph contractions in Federer 4.5.9, p. 487, are represented
    by the graph image of Lebesgue measure and a scalar density in the
    sense of 4.1.7, pp. 355–358 (supplied proof detail). *)
Lemma subgraph_scalar_graph_action_representation (Q : C) (s : UT -> R^o) :
  continuous (s : UT -> real_line_metric R) ->
  (forall psi : D, is_measure_integral Leb
    (real_total_integrand (fun x => s (lift x) * coef psi (lift x)))
    (cv Q psi)%:E) ->
  @is_current_integration_representation R h2 (n + 1) 0 setT hU Q gamma
    (fun y : UT => s y *: one).
Proof.
move=> hs hEval.
have hm := euclidean_lebesgue_is_measure R n.
have hR := euclidean_radon_norm_presentation hm
  (@euclidean_lebesgue_radon R n).
have hGamma := measure_pushforward_is_measure lift hm.
have hRadon := subgraph_graph_lift_radon hLip hm hR.
pose xi := fun y : UT => s y *: one.
have hc : continuous (fun y : UT => (xi y : real_norm_metric_space hVN)).
  move=> y; exact: (continuous_comp (hs y)
    (@real_norm_metric_scalar_orbit_continuous R (exterior_power X 0)
      VN hVN one (s y))).
have hField := current_continuous_open_density_integrable hGamma hRadon hc.
constructor; [exact: hGamma | exact: hRadon | exact: hField.1 |
  exact: hField.2 | move=> psi].
have hI := hEval psi.
have hPush := (@real_total_pushforward_integral_iff R EZ UT Leb hm lift
  (fun y => s y * coef psi y) hI.1 _).1 hI.
have e : (fun y : UT => @MultivectorDual.evaluation R X 0 (xi y)
    (tv psi (set_val y))) = fun y => s y * coef psi y.
  apply: funext => y; rewrite MultivectorDual.laws /xi.
  by rewrite (linZ ((@pairing_bilinear R X R^o 0).1 _))
    current_scalar_multivector_unit_pairing.
by rewrite e.
Qed.

(** Source for [subgraph_scalar_graph_representation]: the scalar
    contractions on p. 487 of Federer 4.5.9 have variation with the
    absolute value of their scalar density, by 4.1.7, p. 358. *)
Lemma subgraph_scalar_graph_representation (Q : C) (s : UT -> R^o) :
  continuous (s : UT -> real_line_metric R) ->
  (forall psi : D, is_measure_integral Leb
    (real_total_integrand (fun x => s (lift x) * coef psi (lift x)))
    (cv Q psi)%:E) ->
  exists hQ : rep Q,
    var Q hQ = measure_with_density gamma (real_total_integrand
      (fun y => `|s y|)).
Proof.
move=> hs hEval.
pose xi := fun y : UT => s y *: one.
have hRep := subgraph_scalar_graph_action_representation hs hEval.
have hGamma := distribution_representation_measure hRep.
have hRadon := distribution_representation_radon hRep.
have hField : @is_locally_integrable_open_current_density R h2 (n + 1) 0
    setT gamma xi.
  exact: (conj (distribution_representation_weak_measurable hRep)
    (distribution_representation_compact_norm hRep)).
have hQ : rep Q by exists gamma, xi.
exists hQ.
rewrite (@current_represented_original_variation R h2 (n + 1) 0 setT hU
  gamma hGamma hRadon xi hField Q hRep hQ).
have -> : (fun y => VN (xi y)) = (fun y => `|s y|).
  by apply: funext => y; rewrite /xi (real_seminorm_scale hVN.1)
    /current_scalar_multivector_unit current_vector_mass_zeroth_scalar
    normr1 mulr1.
by [].
Qed.

End SubgraphScalarGraphRepresentation.
