(** Federer (1969), 4.5.9, p. 487. A continuous scalar function of
    the height, applied to the graph current and then projected,
    gives the base top current of the scalar composed with f. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric
  NormMetricScaleContinuity NormDifferentialUP NormOpenDomainLaws
  NormClassZeroWhole RealMetricBackground ScalarSignBorel InnerNorm
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  ExteriorGrading FiniteExteriorPowers AlternatingPairing AlternatingZero
  CurrentSpaces CurrentCoefficientNorms CurrentConstantFields
  CurrentIntegrationCriterion
  CurrentContraction CurrentDegreeTransport CurrentDomain
  CurrentDiracDensity CurrentLebesgueDensity CurrentOpenDensityActionUP
  CurrentDomainTransport CurrentDomainTransportDensityAction
  DistributionIntegrationRepresentationUP CurrentDensityAction
  EuclideanLebesgueDimensions EuclideanFullDomainMeasure
  MeasurePushforward MeasureIntegralUP RadonWeightedPushforwardIntegral
  SummableRealFunctionUP LipschitzUP MetricLocalLipschitzContinuity
  NormalTopSlab NormalTopSlabForm NormalTopForms NormalTopCoefficient
  SubgraphCurrentStatement SubgraphCurrentBoundary SubgraphCurrentDetermined
  SubgraphGraphMap SubgraphLowerContraction SubgraphScalarGraphRepresentation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphHeightMultiplier.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation EZ := (real_norm_metric_space hNZ).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation hFull := (fun (x : Z) (_ : True) =>
  @norm_full_domain_interior R Z NZ x).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation B := (@current_space R h2 n setT hV n).
Local Notation DB := (@current_test_space R h2 n setT hV n).
Local Notation dv := (@current_test_value R h2 n setT hV n).
Local Notation cv := (@current_value R h2 n setT hV n).
Local Notation D0 := (@current_test_space R h2 (n + 1) setT hU 0).
Local Notation tv0 := (@current_test_value R h2 (n + 1) setT hU 0).
Local Notation cv0 := (@current_value R h2 (n + 1) setT hU 0).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation p := (@normal_top_projection R n).
Local Notation Y := (@normal_top_height R n).
Local Notation coef := (@normal_top_coefficient R h2 n).
Local Notation top := (@normal_top_unit_vector R n).
Local Notation one := (@current_scalar_multivector_unit R (n + 1)).
Local Notation massBase := (@current_vector_mass R h2 n n).
Local Notation hMass := (@current_vector_mass_real_norm R h2 n n).

Variable f : Z -> R.
Hypothesis hLip : @is_locally_metric_lipschitz R EZ
  (real_norm_metric_space hNA) setT f.
Local Notation g := (subgraph_graph_map f).
Local Notation lift := (fun x : EZ => @euclidean_full_domain_point R (n + 1)
  (g x)).
Local Notation gamma := (measure_pushforward lift Leb).
Local Notation base_form := (@current_constant_form R h2 (n + 1) setT hU n
  (@normal_top_lower_covector R h2 n)).
Local Notation wide_S := (@current_degree_transport R h2 (n + 1) setT hU
  n (n + 0) (esym (addn0 n)) (@subgraph_current_boundary R h2 n f)).
Local Notation Q := (@current_contraction R h2 (n + 1) n 0 setT hU
  base_form wide_S).

(** Source for [subgraph_graph_base_contraction_representation]: in the
    projection identity on p. 487 of Federer 4.5.9, the contraction with
    the lower coordinate covector has density one along the graph. *)
Lemma subgraph_graph_base_contraction_representation :
  @is_current_integration_representation R h2 (n + 1) 0 setT hU Q gamma
    (fun _ : UT => one).
Proof.
pose a := fun _ : UT => (1 : R^o).
have ha := @cst_continuous UT (real_line_metric R) 1.
have hAct (psi : D0) : is_measure_integral Leb
    (real_total_integrand (fun x => a (lift x) * zero_form_value (tv0 psi (g
  x))))
    (cv0 Q psi)%:E.
  rewrite (funext (fun x => mul1r (zero_form_value (tv0 psi (g x))))).
  exact: subgraph_graph_base_contraction_action hLip psi.
have h := @subgraph_scalar_graph_action_representation R h2 n f hLip Q a
  ha hAct.
by rewrite (funext (fun _ : UT => scale1r one)) in h.
Qed.

(** Source for [subgraph_projected_height_multiplier_action]: the last
    identity of Federer 4.5.9 on p. 487, for arbitrary continuous k.
    The weighted projected current acts through the actual lower
    coordinate contraction, represented by gamma with density one.
    Thus its compact base tests integrate (k o Y) times the projected
    top coefficient against gamma. The resulting current is E^n
    restricted by k o f. *)
Lemma subgraph_projected_height_multiplier_action (k : R -> R) :
  continuous (k : real_line_metric R -> real_line_metric R) ->
  exists T : B, @subgraph_current_restriction R h2 n T (fun x => k (f x)) /\
    forall phi : DB, is_measure_integral gamma (real_total_integrand
      (fun y : UT => coef phi (p (set_val y)) * k (Y (set_val y))))
      (cv T phi)%:E.
Proof.
move=> hk.
pose a := fun x : Z => k (f x).
pose xi := fun x : Z => a x *: top.
have hf := metric_local_lipschitz_continuous_whole hLip.
have hA : continuous (a : EZ -> real_line_metric R).
  move=> x.
  have hx := continuous_comp (hf x)
    (@scalar_norm_real_identity_continuous R (f x)).
  exact: (continuous_comp hx (hk (f x))).
have hC : continuous (fun x : EZ => (xi x : real_norm_metric_space hMass)).
  move=> x; exact: (continuous_comp (hA x)
    (@real_norm_metric_scalar_orbit_continuous R (exterior_power Z n)
      massBase hMass top (a x))).
have hF := @continuous_current_density_integrable R h2 n n xi
  (@norm_continuous_whole_class_zero R Z (exterior_power Z n) NZ massBase
    hNZ hMass xi hC).
pose T0 := @current_lebesgue_density R h2 n n xi hF.
pose T := @current_domain_transport R h2 n setT hFull setT (erefl setT) hV n T0.
have hD := @current_domain_transport_density_action R h2 n n
  setT setT hFull hV (erefl setT) Leb xi T0
  (@current_lebesgue_density_action R h2 n n xi hF).
have hRes : @subgraph_current_restriction R h2 n T a.
  move=> phi; have hI := hD phi.
  have e : (fun x : Z => pairing (xi x) (dv phi x)) =
      (fun x => coef phi x * a x).
    apply: funext => x.
    by rewrite /xi (linZ ((@pairing_bilinear R Z R^o n).1 _))
      subgraph_current_coefficient_pairing mulrC.
  by rewrite e in hI.
exists T; split=> // phi.
pose F := fun y : UT => coef phi (p (set_val y)) * k (Y (set_val y)).
have e : (fun x : EZ => F (lift x)) = (fun x => coef phi x * a x).
  apply: funext => x.
  change (coef phi (p (g x)) * k (Y (g x)) = coef phi x * a x).
  by rewrite subgraph_graph_projection subgraph_graph_height.
have hI := hRes phi.
rewrite -e in hI.
exact: (@real_total_pushforward_integral_iff R EZ UT Leb
  (euclidean_lebesgue_is_measure R n) lift F hI.1 _).1 hI.
Qed.

End SubgraphHeightMultiplier.
