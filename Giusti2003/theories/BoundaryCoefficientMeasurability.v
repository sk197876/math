(** Giusti (2003), section 8.5, p. 284, and Proposition 10.1,
    pp. 350–351. The flattened coefficient can be extended by a
    fixed form outside the chart. Its evaluations, tangential
    translates, and difference quotients are Borel. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology
  num_normedtype pseudometric_normed_Zmodule normed_module.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormMetric Hom
  RealMetricBackground EuclideanDistributionMeasureContext EuclideanAdditiveGroup
  EuclideanLebesgueDimensions BorelFunctionUP BorelFunctionBasic BorelProductMaps
  BorelFiniteRealProduct SeparableMetricBaseSealed RealLineSeparability
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms EllipticEnergyComparison EllipticSymbolOperator Bilinear
  EllipticCoefficientContinuity EllipticGardingCoefficientExtension
  NormHigherCurveDerivativeUP DifferenceQuotientBasics EllipticPartialEnergy
  EllipticPartialEnergyMeasurable MeasureUP MeasureRestriction MeasureIntegralUP
  PartialFunctionBasic ExtendedRealOrderTopology MeasurableFunctionUP MeasurableGraphEquivalence
  MeasurableIdentityCriterion SummableRealFunctionUP TopologicalBorel BorelRegularMeasureUP.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryCoefficientMeasurability.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation H := (Hom X (R_n R k)).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation HT := (inner_metric_space hH).
Local Notation XT := (real_norm_metric_space GX).
Local Notation F := (S_m H R^o 2).
Local Notation RT := (real_line_metric R).
Local Notation op := (symmetric_operator_norm GH.1 (fun z : R^o => (`|z|)%R)).
Local Notation Coeff A p q := (fun x : E => (elliptic_form_value (A x) p q : RT)).

Theorem giusti_10_3_chart_coefficient_extension (U : set X) (A : X -> F) (A0 : F) (M : R) :
  @open XT U -> 0 <= M -> (forall x, U x -> (op (A x) <= M%:E)%E) ->
  is_elliptic_coefficient_continuous NX GH U A ->
  exists B : X -> F, (forall x, U x -> B x = A x) /\
    (forall x, ~ U x -> B x = A0) /\ (forall p q, is_borel_function (Coeff B p q)).
Proof.
move=> hU hM hBound hA.
pose B := @elliptic_coefficient_extension R X H U A A0.
exists B; split.
- exact: (@elliptic_coefficient_extension_on R X H U A A0).
split.
- exact: (@elliptic_coefficient_extension_off R X H U A A0).
move=> p q.
have h := @elliptic_coefficient_extension_evaluation_borel R X H NX GX NH GH U A A0 M hU hM hBound hA p q.
exact: (borel_function_composition
  (continuous_borel_function (@euclidean_distribution_inner_to_norm R m)) h).
Qed.

Variable A : X -> F.
Hypothesis hBorel : forall p q, is_borel_function (Coeff A p q).
Variables (e : X) (t : R).
Local Notation shift := (@euclidean_translation R m (t*:e)).
Local Notation Af := (fun x => A (shift x)).

Lemma giusti_10_3_chart_shifted_coefficient_borel p q :
  is_borel_function (Coeff Af p q).
Proof.
exact: (borel_function_composition (continuous_borel_function
  (@euclidean_translation_continuous R m (t*:e))) (hBorel p q)).
Qed.

Theorem giusti_10_3_chart_difference_coefficient_borel p q :
  is_borel_function (Coeff (difference_quotient_dir A e t) p q).
Proof.
have [D [hCount hDense]] := @real_line_countable_dense R.
pose C := @SeparableMetricBase.value R [the metricType R of RT] D hCount hDense.
have hC := @SeparableMetricBase.laws R [the metricType R of RT] D hCount hDense.
have hPair := @borel_pair_function E RT RT (Coeff Af p q) (Coeff A p q) C C hC hC
  (giusti_10_3_chart_shifted_coefficient_borel p q) (hBorel p q).
have hSub : continuous (fun p0 : RT * RT => (t^-1*(p0.1-p0.2) : RT)).
  change (continuous (fun p0 : R^o * R^o => t^-1*(p0.1-p0.2))).
  move=> y; apply: cvgM; first exact: cvg_cst.
  apply: cvgB; [exact: cvg_fst | exact: cvg_snd].
have h := borel_function_composition hPair (continuous_borel_function hSub).
have eA : Coeff (difference_quotient_dir A e t) p q =
    fun x => (t^-1*(elliptic_form_value (Af x) p q-elliptic_form_value (A x) p q) : RT).
  apply: funext=> x.
  have eScale (S : F) : elliptic_form_value (t^-1*:S) p q = t^-1*elliptic_form_value S p q.
    by rewrite /elliptic_form_value sform_scaleE scalar_scaleE.
  by rewrite /difference_quotient_dir eScale elliptic_form_value_sub /euclidean_translation [t*:e+x]addrC.
by rewrite eA.
Qed.

Theorem giusti_10_3_chart_total_pairing_measurable (U : set E) (P Q : E -> HT) :
  let mu := measure_restrict (@euclidean_lebesgue_measure R m) U in
  is_measure_measurable_function mu (partial_function_total P) ->
  is_measure_measurable_function mu (partial_function_total Q) ->
  is_measure_measurable_function mu (real_total_integrand (fun x => elliptic_form_value (A x) (P x) (Q x))).
Proof.
move=> mu hP hQ.
have hm := measure_restrict_is_measure (@euclidean_lebesgue_is_measure R m) U.
have hId := (@measurable_identity_iff_open_sets R E mu hm).2
  (fun W hW => measure_restrict_measurable U (@borel_regular_open_measurable R E _ (@euclidean_lebesgue_borel_regular R m) W hW)).
have h := @elliptic_partial_energy_measurable R m k A hBorel mu hm
  (partial_function_total P) (partial_function_total Q) hId hP hQ.
apply: (@measurable_function_graph_equivalent R E (extended_real_line R) mu _ _ _ h)=> x z.
rewrite elliptic_partial_energy_integrand_graph real_total_integrand_graph.
split; first by move=> [p [q [<- [<- ->]]]].
by move=> hz; exists (P x), (Q x).
Qed.
End BoundaryCoefficientMeasurability.
