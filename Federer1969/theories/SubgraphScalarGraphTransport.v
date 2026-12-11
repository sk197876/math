(** Federer (1969), 4.5.9, p. 487. A continuous weight on the graph
    gives the same measure whether it is applied before or after the
    graph pushforward, by 2.4.10 and 2.4.18. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric InnerNorm
  RealMetricBackground
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness
  CurrentDomain LipschitzUP EuclideanFullDomainMeasure
  EuclideanLebesgueDimensions EuclideanLebesgueCompactInner
  EuclideanRadonNormPresentation EuclideanNormClosedBalls MetricClosedBalls
  RadonMeasureUP RadonBorelRegularity BorelRegularMeasureUP
  BorelMeasureAgreement TopologicalBorel ContinuousBorelPreimages
  MeasureUP MeasureDensity MeasurePushforward MeasureIntegralUniqueness
  MeasureSubsetIntegral ContinuousRadonDensity DensityCharacteristicIntegral
  ContinuousRealIntegrandMeasurable MapSliceMassBound
  InjectiveSubsetIntegralTransport CovariantMeasureImage
  PartialFunctionPrecomposition PartialFunctionExtensionality
  SummableRealFunctionUP NormalTopSlab SubgraphGraphMap SubgraphGraphRadon.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphScalarGraphTransport.
Variable R : realType.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation EZ := (real_norm_metric_space hNZ).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation p := (@normal_top_projection R n).

Variable f : Z -> R.
Hypothesis hLip : @is_locally_metric_lipschitz R EZ
  (real_norm_metric_space hNA) setT f.
Local Notation g := (subgraph_graph_map f).
Local Notation lift := (fun x : EZ => @euclidean_full_domain_point R (n + 1)
  (g x)).
Local Notation gamma := (measure_pushforward lift Leb).
Variable w : UT -> R^o.
Hypothesis hw : continuous (w : UT -> real_line_metric R).
Hypothesis hp : forall y, 0 <= w y.
Local Notation score := (fun x : EZ => w (lift x)).
Local Notation Jf := (real_total_integrand score).
Local Notation Jg := (real_total_integrand w).
Local Notation mu := (measure_with_density gamma Jg).
Local Notation lambda := (measure_with_density Leb Jf).

(** Source for [subgraph_graph_weighted_pushforward]: the two scalar
    variation measures on p. 487 of Federer 4.5.9 are weighted graph
    pushforwards. Compare the subset integrals on Borel sets by
    2.4.18, then use regularity for all sets (supplied proof detail). *)
Lemma subgraph_graph_weighted_pushforward :
  @is_radon_measure R UT mu -> mu = measure_pushforward lift lambda.
Proof.
move=> hMuR.
have hm := euclidean_lebesgue_is_measure R n.
have hr := euclidean_radon_norm_presentation hm
  (@euclidean_lebesgue_radon R n).
have [hLift _] := @subgraph_graph_lift_proper R n f hLip.
have hScore : continuous (score : EZ -> real_line_metric R).
  move=> x; exact (@continuous_comp EZ UT (real_line_metric R) lift w x
    (hLift x) (@hw (lift x))).
have hPos x : 0 <= score x := hp (lift x).
have hF := @continuous_radon_density_nonnegative R EZ Leb hm score hPos.
have hFmeas := @continuous_radon_density_measurable R EZ Leb hm hr score hScore.
have hLambda := measure_with_density_is_measure hm hF.
have hLambdaR : @is_radon_measure R EZ lambda.
  pose C k := metric_closed_ball (0 : EZ) k.+1%:R.
  pose W k := [set x : EZ | mdist (0 : EZ) x < k.+1%:R].
  have hC k : compact (C k) := @euclidean_norm_closed_ball_compact R n _ _.
  have hW k : open (W k) := @metric_open_ball_open R EZ _ _.
  have hWC k : W k `<=` C k by move=> x hx; exact: ltW hx.
  have hCover : setT `<=` \bigcup_k W k.
    move=> x _; have h0 := mdist_ge0 (0 : EZ) x.
    exists (Num.bound (mdist (0 : EZ) x)) => //.
    by apply: lt_le_trans (archi_boundP h0) _; rewrite ler_nat.
  have hCoverC : setT `<=` \bigcup_k C k.
    move=> x hx; have [k _ hk] := hCover x hx.
    by exists k => //; exact: hWC k x hk.
  exact: (@continuous_radon_density_radon R EZ Leb hm hr score
    hScore hPos C W hC hW hWC hCoverC hCover).
have hImage := measure_pushforward_is_measure lift hLambda.
have hImageR := subgraph_graph_lift_radon hLip hLambda hLambdaR.
have hGamma := measure_pushforward_is_measure lift hm.
have hGammaR := subgraph_graph_lift_radon hLip hm hr.
have hBR := @radon_borel_regular R UT gamma hGamma hGammaR.
have hGmeas := @continuous_real_integrand_measurable R UT gamma w
  hGamma hBR hw.
have hG := map_slice_real_nonnegative_locus hGamma hp.
have hMu := measure_with_density_is_measure hGamma hG.
apply: (borel_regular_measures_agree hMu hImage
  (radon_borel_regular hMu hMuR) (radon_borel_regular hImage hImageR)) => B hB.
have hBpre := continuous_borel_preimage hLift hB.
have hL := @borel_regular_borel_measurable R EZ Leb hm
  (@radon_borel_regular R EZ Leb hm hr) _ hBpre.
have hG' := @borel_regular_borel_measurable R UT gamma hGamma hBR B hB.
have hInt := measurable_density_subset_integral hGamma
  (measure_with_density_laws gamma Jg) hG hGmeas hG'.
have hSource := measurable_density_subset_integral hm
  (measure_with_density_laws Leb Jf) hF hFmeas hL.
have hInj : injective lift.
  move=> x y e.
  have h := congr1 (fun z : UT => p (set_val z)) e.
  change (p (g x) = p (g y)) in h.
  by rewrite !subgraph_graph_projection in h.
have hMap := @injective_image_subset_integral_iff R EZ UT Leb gamma hm
  lift B Jg (lambda (lift @^-1` B)) hInj erefl.
have e : partial_function_precompose lift Jg = Jf.
  apply: partial_function_graph_extensionality => x a.
  exact: precompose_total_integrand_graph.
rewrite e in hMap.
exact: (measure_integral_unique hInt (hMap.2 hSource)).
Qed.

End SubgraphScalarGraphTransport.
