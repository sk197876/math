(** Federer (1969), 5.2.3, p. 534: the finite mixed
    energy bound on U for the given measurable fields.
    Values of the coefficient outside U do not enter the integral. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric GrassmannAbbreviations
  EuclideanInnerProduct EuclideanHomInnerCharts EuclideanLebesgueDimensions
  EuclideanDistributionMeasureContext InnerProductUP InnerNorm InnerMetric
  HilbertFormCompactness SymmetricForms SymmetricOperatorNorm
  BorelFunctionUP BorelFunctionBasic BorelRegularMeasureUP RealMetricBackground
  MeasureUP MeasureRestriction MeasureRestrictionSupport MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralAlmostEquality MeasurableFunctionUP MeasurableAlmostModification PartialFunctionUP
  PartialFunctionBasic PartialFunctionPreimages PartialNormProduct
  EllipticSystemForms EllipticL2 EllipticPartialEnergy EllipticPartialEnergyMeasurable
  EllipticCoefficientContinuity EllipticGardingCoefficientExtension.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section PartialEnergyDomain.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation H := (Hom X (R_n R k)).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation N := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation W := (inner_metric_space hH).
Local Notation Q := (@euclidean_hom_inner_product R m k).
Local Notation NR := (fun z : R^o => (`|z|)%R).
Local Notation E := (S_m H R^o 2).
Variable U : set X.
Variable A : X -> E.
Variables f g : partial_function T W.
Local Notation mu := (@euclidean_lebesgue_measure R m).
Local Notation S := [set x : T | U x].
Local Notation nu := (measure_restrict mu S).
Variable M : R.
Hypothesis hU : @open NT U.
Hypothesis hM : 0<M.
Hypothesis hBound : forall x, U x -> (symmetric_operator_norm GH.1 NR (A x)<=M%:E)%E.
Hypothesis hCont : is_elliptic_coefficient_continuous NX GH U A.
Hypotheses (hF : is_measure_measurable_function nu f) (hG : is_measure_measurable_function nu g).

Local Notation C0 := (@elliptic_coefficient_extension R X H U A 0).

(** Source for [elliptic_partial_energy_domain_extension]: the
    recoverable extension of the integrand for B on p. 534 of
    Federer 5.2.3. All original values on U are retained. *)
Local Lemma elliptic_partial_energy_domain_extension :
  (forall x, (symmetric_operator_norm GH.1 NR (C0 x)<=M%:E)%E) /\
  is_measure_measurable_function nu (elliptic_partial_energy_integrand C0 f g) /\
  measure_almost_equal nu (elliptic_partial_energy_integrand C0 f g)
    (elliptic_partial_energy_integrand A f g).
Proof.
pose hm := euclidean_lebesgue_is_measure R m.
pose hn := measure_restrict_is_measure hm S.
pose C := @elliptic_coefficient_extension R X H U A 0.
have hCN x : (symmetric_operator_norm GH.1 NR (C x)<=M%:E)%E.
  case: (pselect (U x))=> hx.
  - rewrite /C (@elliptic_coefficient_extension_on R X H U A 0 x hx); exact: hBound.
  rewrite /C (@elliptic_coefficient_extension_off R X H U A 0 x hx).
  apply/(symmetric_operator_norm_bound _ _ _)=> t _.
  rewrite sform_zeroE normr0; exact: ltW hM.
have hCb0 := @elliptic_coefficient_extension_evaluation_borel R X H NX GX N GH U A 0 M
  hU (ltW hM) hBound hCont.
have hCb u v : is_borel_function (fun x : T=>
    (elliptic_form_value (C x) u v : real_line_metric R)).
  exact: borel_function_composition
    (continuous_borel_function (@euclidean_distribution_inner_to_norm R m)) (hCb0 u v).
have hId : is_measure_measurable_function nu (partial_function_total (fun x : T=>x)).
  constructor.
  - rewrite partial_function_total_domain; exact: measure_almost_everywhere_true hn.
  - move=> V hV; rewrite partial_function_total_preimage.
    apply: measure_restrict_measurable.
    exact: (borel_regular_open_measurable (euclidean_lebesgue_borel_regular R m) hV).
have hCM := @elliptic_partial_energy_measurable R m k C hCb nu hn f g hId hF hG.
have hEq : measure_almost_equal nu
    (elliptic_partial_energy_integrand C f g) (elliptic_partial_energy_integrand A f g).
  have hAE : measure_almost_everywhere nu S :=
    @measure_restrict_outside_null R T mu hm S (~` S) (fun x hx=>hx).
  have hDom := measure_almost_everywhere_and hn
    (measurable_function_domain hF) (measurable_function_domain hG).
  apply: (measure_almost_everywhere_mono hn _ (measure_almost_everywhere_and hn hAE hDom)).
  move=> x [hx [[u hu] [v hv]]].
  exists (elliptic_form_value (A x) u v)%:E; split.
  - apply/elliptic_partial_energy_integrand_graph; exists u,v; split=> //; split=> //.
    by rewrite /C (@elliptic_coefficient_extension_on R X H U A 0 x hx).
  apply/elliptic_partial_energy_integrand_graph; by exists u,v.
exact: (conj hCN (conj hCM hEq)).
Qed.

(** Source for [elliptic_partial_energy_on_domain_measurable]:
    the measurable integrand for B on p. 534 of Federer 5.2.3,
    with the actual measure restricted to U. *)
Theorem elliptic_partial_energy_on_domain_measurable :
  is_measure_measurable_function nu (elliptic_partial_energy_integrand A f g).
Proof.
have [_ [hCM hEq]] := elliptic_partial_energy_domain_extension.
pose hn := measure_restrict_is_measure (euclidean_lebesgue_is_measure R m) S.
exact: (@measurable_function_almost_equal R T _ nu hn _ _ hCM hEq).
Qed.

(** Source for [elliptic_partial_energy_on_domain]: the two
    displayed bounds for B on p. 534 of Federer 5.2.3,
    with the actual measure restricted to U. *)
Theorem elliptic_partial_energy_on_domain :
  (forall p : R, is_measure_integral nu (partial_norm_product N N f g) p%:E ->
    exists b : R, is_measure_integral nu (elliptic_partial_energy_integrand A f g) b%:E /\
      `|b|<=M * p) /\
  (forall a b : R, elliptic_l2_norm nu f = a%:E -> elliptic_l2_norm nu g = b%:E ->
    exists v : R, is_measure_integral nu (elliptic_partial_energy_integrand A f g) v%:E /\
      `|v|<=M * a * b).
Proof.
have [hCN [hCM hEq]] := elliptic_partial_energy_domain_extension.
pose hn := measure_restrict_is_measure (euclidean_lebesgue_is_measure R m) S.
have hFM := elliptic_inner_norm_measurable hn hF.
have hGM := elliptic_inner_norm_measurable hn hG.
split.
- move=> p hp.
  have [b [hb hLe]] := @elliptic_partial_energy_summable R T H N GH nu hn C0 f g M hM
    hCN hFM hGM hCM p hp.
  exists b; split=> //.
  exact: (@measure_integral_almost_equal R T nu hn _ _ b%:E hb hEq).
move=> a b ha hb.
have [v [hv hLe]] := @elliptic_partial_energy_l2_bound R T H N GH nu hn C0 f g M hM
  hCN hFM hGM hCM a b ha hb.
exists v; split=> //.
exact: (@measure_integral_almost_equal R T nu hn _ _ v%:E hv hEq).
Qed.
End PartialEnergyDomain.
