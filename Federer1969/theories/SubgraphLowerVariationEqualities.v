(** Federer (1969), 4.5.9 (8) and (9), pp. 483 and 489. The two
    projected lower-coordinate variations are the variation of T and
    Lebesgue measure, respectively. The signed actions give the reverse
    bounds to the smoothing estimates. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric NormMetric HilbertFormCompactness RealMetricBackground
  CurrentDomain CurrentSpaces CurrentConstantFields CurrentDegreeTransport
  CurrentContraction CurrentIntegrationCriterion
  CurrentOpenAmbientVariationSealed
  MeasureUP MeasurePushforward MeasureRestriction MeasureDensity
  EuclideanLebesgueDimensions MeasureIntegralUP SummableRealFunctionUP
  ContinuousRealIntegrandMeasurable BorelRegularMeasureUP
  CharacteristicFunctionUP RegularCharacteristicDensity
  NormalTopSlab NormalTopSlabForm NormalTopForms NormalTopCoefficient
  NormalTopStatement NormalTopFunctional NormalCurrentsUP
  SubgraphCurrentStatement SubgraphCurrentBoundary
  SubgraphMeasurableTopVariation
  SubgraphSmoothingLowerVariation SubgraphNormalTopInputs
  SubgraphProjectedActionVariation SubgraphBetaBaseLimit
  SubgraphTopProjectedAction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SubgraphLowerVariationEqualities.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation Z := (R_n R n).
Local Notation IZ := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation Tbase := (@current_space R h2 n setT hV n).
Local Notation cv := (@current_value R h2 n setT hV n).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation p := (@normal_top_projection R n).
Local Notation coef := (@normal_top_coefficient R h2 n).
Local Notation S := (@subgraph_current_boundary R h2 n).
Local Notation Qh f := (@normal_top_lower_current R h2 n (S f)).
Local Notation const := (@current_constant_form R h2 (n + 1) setT hU n
  (@normal_top_lower_covector R h2 n)).
Local Notation Q0 f := (@current_contraction R h2 (n + 1) n 0 setT hU const
  (@current_degree_transport R h2 (n + 1) setT hU n (n + 0)
    (esym (addn0 n)) (S f))).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (euclidean_lebesgue_is_measure R n).
Local Notation E := (@subgraph_base_euclidean_current R h2 n).
Local Notation repT := (@is_integration_representable_current R h2 n n setT hV).
Local Notation repQ := (@is_integration_representable_current R h2
  (n + 1) 0 setT hU).
Local Notation varT T hT :=
  (@CurrentOpenAmbientVariation.value R h2 n n setT hV T hT).
Local Notation varQ Q hQ :=
  (@CurrentOpenAmbientVariation.value R h2 (n + 1) 0 setT hU Q hQ).
Local Notation ext Q phi := (@normal_top_extension R h2 n Q
  (fun x : UT => coef phi (p (set_val x)))).

(** Source for [subgraph_base_euclidean_variation]: the ambient
    variation of E^n is Lebesgue measure, as used in Federer
    4.5.9(9), p. 489, by the density formula of 4.1.7, p. 358. *)
Local Lemma subgraph_base_euclidean_variation :
  exists hE : repT E, varT E hE = Leb.
Proof.
have hB := euclidean_lebesgue_borel_regular R n.
have hOne := @continuous_real_integrand_measurable R IZ Leb
  (fun _ => 1) hLeb hB (@cst_continuous IZ (real_line_metric R) 1).
have hRes : @subgraph_current_restriction R h2 n E (fun _ => 1).
  move=> phi.
  rewrite (funext (fun x => mulr1 (coef phi x))).
  exact: subgraph_base_euclidean_action.
have [hE eE] := @subgraph_measurable_top_variation R h2 n
  (fun _ => 1) E hOne hRes.
exists hE; rewrite eE.
have eOne : (fun _ : Z => `|1| : R) = (fun _ => 1).
  by apply: funext => x; rewrite normr1.
have hReg := @borel_regular_is_regular R IZ Leb hLeb hB.
have hChar : @is_characteristic_function R Z setT (fun _ => 1).
  split; first by [].
  by move=> x hx; case: hx.
rewrite eOne (regular_characteristic_measure_with_density hLeb hReg hChar).
by apply: funext => B; rewrite /measure_restrict setTI.
Qed.

(** Source for [federer_4_5_9_8]: the image under p of the variation
    of the height-weighted lower contraction of S equals the original
    variation of T in Federer 4.5.9(8), p. 483. The two inequalities
    are combined on p. 489. *)
Theorem federer_4_5_9_8 (f : Z -> R) (T : Tbase) :
  @subgraph_current_hypotheses R h2 n T f ->
  exists (hT : repT T) (hH : repQ (Qh f)),
    measure_pushforward p (varQ (Qh f) hH) = varT T hT.
Proof.
move=> hHyp; have [_ _ hN] := hHyp.
pose hT : repT T := hN.1.
have [h0 [hH hUpper]] := @subgraph_smoothing_lower_projected_bounds
  R h2 n f T hT hHyp.
have [_ hRH] := @subgraph_lower_projected_radon R h2 n f T hHyp.
have hAct phi : `|cv T phi| <= `|ext (Qh f) phi|.
  have hI := (@federer_4_5_9_6 R h2 n f T hHyp phi).1.
  have eH : ext (Qh f) phi = cv T phi := normal_top_extension_value hI.
  by rewrite eH.
have hLower := @subgraph_projected_top_action_variation
  R h2 n (Qh f) hH T hT hRH hAct.
exists hT, hH; apply: funext => B.
apply/le_anti/andP; split; first exact: (hUpper B).2.
exact: hLower.
Qed.

(** Source for [federer_4_5_9_9]: the image under p of the variation
    of the plain lower contraction of S is Lebesgue measure in
    Federer 4.5.9(9), p. 483. The opposite inequalities from
    regularisation and the signed action are combined on p. 489. *)
Theorem federer_4_5_9_9 (f : Z -> R) (T : Tbase) :
  @subgraph_current_hypotheses R h2 n T f ->
  exists h0 : repQ (Q0 f), measure_pushforward p (varQ (Q0 f) h0) = Leb.
Proof.
move=> hHyp; have [_ _ hN] := hHyp.
have [h0 [hH hUpper]] := @subgraph_smoothing_lower_projected_bounds
  R h2 n f T hN.1 hHyp.
have [hR0 _] := @subgraph_lower_projected_radon R h2 n f T hHyp.
have [hE eE] := subgraph_base_euclidean_variation.
have hAct phi : `|cv E phi| <= `|ext (Q0 f) phi|.
  have hI := (@federer_4_5_9_6 R h2 n f T hHyp phi).2.
  have e0 : ext (Q0 f) phi = cv E phi := normal_top_extension_value hI.
  by rewrite e0.
have hLower := @subgraph_projected_top_action_variation
  R h2 n (Q0 f) h0 E hE hR0 hAct.
rewrite eE in hLower.
exists h0; apply: funext => B.
apply/le_anti/andP; split; first exact: (hUpper B).1.
exact: hLower.
Qed.

End SubgraphLowerVariationEqualities.
