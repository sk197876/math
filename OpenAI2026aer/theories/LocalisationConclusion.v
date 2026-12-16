(** OpenAI (2026), Lemma 4.2. Localised
    inequalities on the support of one contact probability. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology
  set_interval finmap cardinality normedtype ring lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground CompactMetricSubset TopologicalProductMaps
  CompactMaximum InnerNorm InnerMetric GrassmannAbbreviations EuclideanInnerProduct
  EuclideanCoordinateMetric FiniteCoordinates RealCurveDerivativeUP
  EuclideanCoordinateLineTopology InnerNormedTopology
  RealCurveDerivativeLaws RealCurveDerivativeAlgebra
  RealCurvePolynomialDerivatives ScalarAbsoluteValueCurve.
From Federer Require Import MeasureUP RadonMeasureUP MeasureSupport
  RealSegmentIntegralDifference SummableRealFunctionUP
  MeasureSubsetIntegral LebesgueScalarMeasure.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From OpenAI2026aer Require Import ContactAction ContactActionAlgebra
  ContactInterval ContactPrimitive ContactDerivative ContactPotential
  ContactHeat ContactConvolution ContactMaximum ContactDomain ContactCarrier
  ContactPenalty ContactSigns ContactProbability ContactSource.
From Federer Require Import MeasureIntegralUP MeasurePushforward
  MeasureScaleIntegral PartialFunctionUP PartialZeroExtension
  MeasureIntegralGraphEquivalence TopologicalBorel BorelFunctionUP.
From OpenAI2026aer Require Import ContactCell ContactBorel ContactComparison
  ContactBorelSource ContactProjection.
From Federer Require Import AffineGroupTopology EuclideanAdditiveGroup.
From OpenAI2026aer Require Import ContactTransfer ContactAmbient ContactSolution ContactGaussian
  ContactHeatKernel ContactRadon ContactNormalisation.
From Federer Require Import MeasureBasic BorelFunctionBasic RadonBorelRegularity
  BorelRegularMeasureUP MeasureBinaryAddition PushforwardMeasurableSets
  MeasureRestriction RadonWeightedPushforwardIntegral VariationMeasureIntegral
  EuclideanLebesgueDimensions StieltjesDistributionFunction
  DaniellIntegralUP CompactSupportFunctionUP RealExponentialUP RealExponentialSealed.
From OpenAI2026aer Require Import Localisation LocalisationSigned TotalVariation
  LocalisationBackground ContactMeasure LocalisationAmbient LocalisationSource.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section LocalisationConclusion.
Variables (R : realType) (n : nat).
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Local Notation Y := (metric_product V [the metricType R of line]).
Local Notation Y0 := [the metricType R of Y].
Local Notation G := (@aer_contact_gaussian R n).
Local Notation F l := (@aer_contact_average R n (G l)).
Local Notation Exp := (@RealExponential.exponential R).
Local Notation v := (@aer_contact_lattice_vector R n).
Local Notation int a b f v0 := (is_measure_subset_integral (@lebesgue_scalar_measure R) `[a,b]
  (real_total_integrand f) v0%:E).
Variables C D k : R.
Local Notation Z E0 := [the metricType R of (@metric_subset R V E0)].
Local Notation j E0 := (fun z : Z E0 => (val z : X)).
Local Notation prob := (@aer_contact_probability R Y0).
Local Notation mu := (set X -> \bar R).

(** Source for [aer_localisation_result]: blueprint ct:contact,
    eq:ct:localized-cumulative. The support includes points on
    vertical sides of the stopping boundary. *)
Definition aer_localisation_result (O : set Y) (E : set X) (m l R0 e : R)
    (w : X -> line) (L : X -> R -> R) (nu : mu) :=
  exists sigma, prob sigma /\
    measure_support sigma `<=` @aer_contact_entrance R V O E /\
    let h := measure_scale m (measure_pushforward (@fst X line) sigma) in
    is_measure h /\ is_radon_measure h /\ h setT = m%:E /\
    measure_support h `<=` E /\
    forall x s, measure_support sigma (x,s) -> s <= R0 ->
      [ /\ 0 < w x, F l h (x,s) + (e/2)*F l nu (x,s) <= L x s &
        forall u, s <= u <= R0 -> exists z, 0 <= z /\
          int s u (fun a => a * (L x a - (e/2)*F l nu (x,a))) z ].

(** Source for [aer_localisation_conclusion]: blueprint ct:contact,
    ct:localization and eq:ct:stopping-q. Choose the constant
    before the continuation set and its two extreme scales. *)
Theorem aer_localisation_conclusion :
  0 <= C -> 0 < k ->
  exists c : R, 0 < c /\ forall (E : set X) (A : (Z E -> R) -> R)
    (tau rho : set (Z E) -> \bar R), compact E ->
    is_daniell_integral (@compactly_supported_continuous_functions R (Z E)) A ->
    is_measure tau -> is_radon_measure tau -> aer_total_variation A rho ->
    (forall B, (rho B <= C%:E * tau B)%E) ->
    forall r l t e d : R, 0 < r -> k*r <= l -> 1 <= t ->
    0 < e -> e <= 1 -> 0 < d -> (tau setT <= (d*r^+n * Exp (D*t))%:E)%E ->
    forall w : X -> line, continuous w -> (forall x, 0 <= w x <= 1) ->
    (forall x z, w (x+v l z) = w x) ->
    (forall x y, `|w y-w x| <= mdist x y / r) ->
    @aer_contact_cover R n l E ->
    let nu := @aer_localisation_background R n l d (Z E) (j E) tau in
    let m := A (fun z => w (j E z)) - e * fine (nu setT) in
    let L := fun x s => A (fun z => G l (x-j E z,s)) in
    0 < m -> forall (a b : R) (O : set Y),
      @aer_contact_domain R V a b O -> @aer_contact_periodic_domain R n l O ->
      aer_localisation_result O E m l (c*e^+2*r/t^+2) e w L nu.
Proof.
move=> cp kp.
have [c [cp' job]] := @aer_lemma_4_2_measures R n C D k cp kp.
exists c; split=> // E A tau rho ce da mt rt tv dom r l t e d rp kl t1 ep e1 dp
  budget w cw range per lip cover nu m L mp a b O region periodic.
have lp := lt_le_trans (mulr_gt0 kp rp) kl.
have cz := @compact_metric_subset_whole R V E ce.
have cj := @metric_subset_inclusion_continuous R V E.
have [act _] := @aer_localisation_signed R (Z E) cz A tau C mt rt rho cp da tv dom.
have fin := @aer_background_finite R n l d (Z E) (j E) tau lp dp cz cj mt rt.
have [sigma [ps [support [mh [rh [total [sh signs]]]]]]] :=
  @aer_localisation_positive R n O E l a b lp region periodic ce cover
    A _ e w nu act cw range fin (ltW ep) mp.
exists sigma; split=> //; split=> //; split=> //; split=> //; split=> //; split=> //.
move=> x s sy sr.
have os : O (x,s) := (support _ sy).1.1.
have sp := lt_le_trans (aer_contact_bottom_pos region)
  (@aer_contact_bottom_le R V a b O region x s os).
have [_ test] := job (Z E) (j E) A tau rho cz cj da mt rt tv dom r l t e d
  rp kl t1 ep e1 dp budget w cw range per lip x.
have [first rest] := signs x s sy.
pose h := measure_scale m (measure_pushforward (@fst X line) sigma).
have hm : h setT = m%:E := total.
have fh : (h setT < +oo)%E by rewrite hm ltry.
apply: (test s h sp sr mh rh fh first)=> u /andP[su _].
exact (rest u su).
Qed.
End LocalisationConclusion.
