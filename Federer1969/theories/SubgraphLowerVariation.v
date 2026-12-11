(** Federer (1969), 4.5.9, p. 487. The two lower-coordinate scalar
    contractions have the graph pushforward variation. Their source
    densities relative to Lebesgue measure are |f| and 1. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormMetricContinuity
  InnerNorm InnerMetric GrassmannAbbreviations EuclideanInnerProduct
  HilbertFormCompactness
  ScalarApproximateTargetTopology RealMetricBackground LipschitzUP
  CurrentDomain CurrentSpaces CurrentConstantFields CurrentDegreeTransport
  CurrentContraction CurrentIntegrationCriterion
  CurrentOpenAmbientVariationSealed
  CurrentOpenAmbientVariationLaws NormalisedCurrentSealed
  DistributionIntegrationRepresentationUP NormalisedDistributionRepresentationUP
  AlternatingZero EuclideanLebesgueDimensions EuclideanFullDomainMeasure
  MeasureDensity MeasurePushforward MeasureIntegralUP MeasureRestriction
  MeasureBijectionCoordinateTransport
  BorelRegularMeasureUP CharacteristicFunctionUP RegularCharacteristicDensity
  RadonMeasureUP SummableRealFunctionUP NormalTopSlab NormalTopSlabForm
  NormalTopForms NormalTopStatement NormalTopHeightIntegral
  SubgraphCurrentBoundary SubgraphGraphMap SubgraphLowerContraction
  SubgraphScalarGraphRepresentation SubgraphScalarGraphTransport
  SubgraphCurrentStatement SubgraphBaseTopVariation NormalTopCoefficient.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphLowerVariation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNA := (@scalar_absolute_value_norm R).
Local Notation EZ := (real_norm_metric_space hNZ).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation C := (@current_space R h2 (n + 1) setT hU 0).
Local Notation D := (@current_test_space R h2 (n + 1) setT hU 0).
Local Notation tv := (@current_test_value R h2 (n + 1) setT hU 0).
Local Notation cv := (@current_value R h2 (n + 1) setT hU 0).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation Y := (@normal_top_height R n).
Local Notation p := (@normal_top_projection R n).
Local Notation rep :=
  (@is_integration_representable_current R h2 (n + 1) 0 setT hU).
Local Notation amb Q hQ :=
  (@CurrentOpenAmbientVariation.value R h2 (n + 1) 0 setT hU Q hQ).
Local Notation var Q hQ :=
  (@NormalisedCurrent.measure R h2 (n + 1) 0 setT hU Q hQ).

Variable f : Z -> R.
Hypothesis hLip : @is_locally_metric_lipschitz R EZ
  (real_norm_metric_space hNA) setT f.
Local Notation S := (@subgraph_current_boundary R h2 n f).
Local Notation g := (subgraph_graph_map f).
Local Notation lift := (fun x : EZ => @euclidean_full_domain_point R (n + 1)
  (g x)).
Local Notation gamma := (measure_pushforward lift Leb).
Local Notation coef psi y := (zero_form_value (tv psi (set_val y))).

(** Source for [subgraph_graph_scalar_variation]: a common form of the
    first two variation inequalities of Federer 4.5.9, p. 487.
    The action identities give the variation by 4.1.7, p. 358, and its
    graph pushforward form by 2.4.18, p. 90. *)
Lemma subgraph_graph_scalar_variation (Q : C) (k : UT -> R^o) :
  continuous (k : UT -> real_line_metric R) ->
  (forall psi : D, is_measure_integral Leb
    (real_total_integrand (fun x => k (lift x) * coef psi (lift x)))
    (cv Q psi)%:E) ->
  exists hQ : rep Q,
    amb Q hQ = measure_pushforward g (measure_with_density Leb
      (real_total_integrand (fun x => `|k (lift x)|))).
Proof.
move=> hk hAction.
have [hQ eQ] := subgraph_scalar_graph_representation hLip hk hAction.
exists hQ.
pose a := fun y : UT => (`|k y| : R^o).
have ha : continuous (a : UT -> real_line_metric R).
  move=> y; apply: continuous_comp (hk y) _.
  apply: continuous_comp (@real_scalar_norm_identity_continuous R _) _.
  exact: real_norm_metric_norm_continuous.
have hR : is_radon_measure
    (measure_with_density gamma (real_total_integrand a)).
  rewrite -eQ.
  exact: (distribution_representation_radon
    (normalised_distribution_representation_laws (@NormalisedCurrent.laws
      R h2 (n + 1) 0 setT hU Q hQ))).
have hPos y : 0 <= a y := normr_ge0 _.
rewrite current_open_ambient_variation_actual eQ.
rewrite (@subgraph_graph_weighted_pushforward R n f hLip a ha hPos hR).
by [].
Qed.

Local Notation Q := (@normal_top_lower_current R h2 n S).

(** Source for [subgraph_graph_height_contraction_variation]: the
    first variation comparison in Federer 4.5.9, p. 487, in the
    locally Lipschitz case. It gives the pushforward of the absolute
    density |f| on the base. *)
Lemma subgraph_graph_height_contraction_variation :
  exists hQ : rep Q,
    amb Q hQ = measure_pushforward g
      (measure_with_density Leb (real_total_integrand (fun x => `|f x|))).
Proof.
pose k := fun y : UT => Y (set_val y).
have ek x : k (lift x) = f x := subgraph_graph_height f x.
have hAct psi : is_measure_integral Leb
    (real_total_integrand (fun x => k (lift x) * coef psi (lift x)))
    (cv Q psi)%:E.
  have e : (fun x : Z => k (lift x) * coef psi (lift x)) =
      (fun x => f x * coef psi (lift x)).
    by apply: funext => x; rewrite ek.
  rewrite e.
  exact: subgraph_graph_height_contraction_action hLip psi.
have [hQ eQ] := subgraph_graph_scalar_variation
  (@normal_top_height_line_continuous R n) hAct.
exists hQ; rewrite eQ.
by have -> : (fun x => `|k (lift x)|) = (fun x => `|f x|)
  by apply: funext => x; rewrite ek.
Qed.

Local Notation base_form := (@current_constant_form R h2 (n + 1) setT hU n
  (@normal_top_lower_covector R h2 n)).
Local Notation wide_S := (@current_degree_transport R h2 (n + 1) setT hU
  n (n + 0) (esym (addn0 n)) S).
Local Notation Q0 := (@current_contraction R h2 (n + 1) n 0 setT hU
  base_form wide_S).

(** Source for [subgraph_graph_base_contraction_variation]: the second
    variation comparison of Federer 4.5.9, p. 487. In the locally
    Lipschitz case it is exactly the graph image of Lebesgue measure. *)
Lemma subgraph_graph_base_contraction_variation :
  exists hQ : rep Q0, amb Q0 hQ = measure_pushforward g Leb.
Proof.
pose one := fun _ : UT => (1 : R^o).
have hOne : continuous (one : UT -> real_line_metric R).
  exact: (@cst_continuous UT (real_line_metric R) 1).
have hAct psi : is_measure_integral Leb
    (real_total_integrand (fun x => one (lift x) * coef psi (lift x)))
    (cv Q0 psi)%:E.
  rewrite (funext (fun x => mul1r (coef psi (lift x)))).
  exact: subgraph_graph_base_contraction_action hLip psi.
have [hQ eQ] := subgraph_graph_scalar_variation hOne hAct.
exists hQ; rewrite eQ.
have eOne : (fun x : Z => `|one (lift x)|) = (fun _ => 1).
  by apply: funext => x; rewrite /one normr1.
rewrite eOne.
have hm := euclidean_lebesgue_is_measure R n.
have hReg := @borel_regular_is_regular R
  (inner_metric_space (@euclidean_inner_productP R n)) Leb hm
  (euclidean_lebesgue_borel_regular R n).
have hChar : @is_characteristic_function R Z setT (fun _ => 1).
  split; first by [].
  by move=> x hx; case: hx.
rewrite (regular_characteristic_measure_with_density hm hReg hChar).
congr (measure_pushforward g _).
by apply: funext => B; rewrite /measure_restrict setTI.
Qed.

(** Source for [subgraph_graph_projection_pushforward]: applying p_#
    to the graph variants on p. 487 of Federer 4.5.9 recovers the
    original measure by p o g = 1 (2.4.18, p. 90). *)
Local Lemma subgraph_graph_projection_pushforward (mu : set EZ -> \bar R) :
  measure_pushforward p (measure_pushforward g mu) = mu.
Proof.
rewrite measure_pushforward_composition.
have -> : (fun x : EZ => p (g x)) = id.
  apply: funext => x; exact: subgraph_graph_projection.
by apply: funext => B.
Qed.

(** Source for [subgraph_graph_projected_height_contraction_variation]:
    the first projected comparison on p. 487 of Federer 4.5.9 is an
    equality for locally Lipschitz f. Pair its graph representation
    with the exact variation of T = E^n restricted to f. *)
Lemma subgraph_graph_projected_height_contraction_variation
    (T : @current_space R h2 n setT (@normal_top_base_interior R n) n) :
  @subgraph_current_restriction R h2 n T f ->
  exists (hQ : rep Q) (hT : @is_integration_representable_current
    R h2 n n setT (@normal_top_base_interior R n) T),
    measure_pushforward p (amb Q hQ) = @CurrentOpenAmbientVariation.value
      R h2 n n setT (@normal_top_base_interior R n) T hT.
Proof.
move=> hRes.
have [hT eT] := subgraph_lipschitz_top_ambient_variation hLip hRes.
have [hQ eQ] := subgraph_graph_height_contraction_variation.
exists hQ, hT.
by rewrite eQ eT subgraph_graph_projection_pushforward.
Qed.

(** Source for [subgraph_graph_projected_base_contraction_variation]:
    the second projected comparison on p. 487 of Federer 4.5.9 is an
    equality for locally Lipschitz f, by p o g = 1. *)
Lemma subgraph_graph_projected_base_contraction_variation :
  exists hQ : rep Q0, measure_pushforward p (amb Q0 hQ) = Leb.
Proof.
have [hQ eQ] := subgraph_graph_base_contraction_variation.
exists hQ; by rewrite eQ subgraph_graph_projection_pushforward.
Qed.

End SubgraphLowerVariation.
