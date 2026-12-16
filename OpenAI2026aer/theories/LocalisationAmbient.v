(** OpenAI (2026), Lemma 4.2. The estimates
    with the actual background and projected measures. *)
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
  LocalisationBackground ContactMeasure.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section LocalisationAmbient.
Variables (R : realType) (n : nat).
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Local Notation G := (@aer_contact_gaussian R n).
Local Notation F l := (@aer_contact_average R n (G l)).
Local Notation Exp := (@RealExponential.exponential R).
Local Notation v := (@aer_contact_lattice_vector R n).
Local Notation int a b f v0 := (is_measure_subset_integral (@lebesgue_scalar_measure R) `[a,b]
  (real_total_integrand f) v0%:E).
Variables C D k : R.

(** Source for [aer_lemma_4_2_measures]: blueprint ct:localization,
    eq:ct:localized-source and eq:ct:localized-cumulative. The
    hypotheses on both the mass and the variation concern sets.
    The measure h may be any finite positive Radon measure for
    which the contact inequalities hold at the given point. *)
Theorem aer_lemma_4_2_measures :
  0 <= C -> 0 < k ->
  exists c : R, 0 < c /\ forall (Y : metricType R) (j : Y -> X) (A : (Y -> R) -> R)
    (tau rho : set Y -> \bar R),
    compact (@setT Y) -> continuous j ->
    is_daniell_integral (@compactly_supported_continuous_functions R Y) A ->
    is_measure tau -> is_radon_measure tau -> aer_total_variation A rho ->
    (forall B, (rho B <= C%:E * tau B)%E) ->
    forall r l t e d : R, 0 < r -> k*r <= l -> 1 <= t ->
    0 < e -> e <= 1 -> 0 < d -> (tau setT <= (d*r^+n * Exp (D*t))%:E)%E ->
    forall w : X -> line, continuous w -> (forall x, 0 <= w x <= 1) ->
    (forall x z, w (x+v l z) = w x) ->
    (forall x y, `|w y-w x| <= mdist x y / r) ->
    forall x, let R0 := c*e^+2*r/t^+2 in
      let g := fun s y => G l (x-j y,s) in
      let L := fun s => A (g s) in
      let nu := @aer_localisation_background R n l d Y j tau in
      let B := fun s => F l nu (x,s) in
      let f := fun s => A (fun y => w (j y)*g s y) - e*B s in
      (forall s, 0 < s -> s <= R0 -> f s <= w x*L s - (e/2)*B s) /\
      forall s h, 0 < s -> s <= R0 -> is_measure h -> is_radon_measure h ->
        (h setT < +oo)%E -> 0 <= f s - F l h (x,s) ->
        (forall u, s <= u <= R0 -> exists z, 0 <= z /\
          int s u (fun a => a * (f a - F l h (x,a))) z) ->
        [ /\ 0 < w x, F l h (x,s) + (e/2)*B s <= L s &
          forall u, s <= u <= R0 -> exists z, 0 <= z /\
            int s u (fun a => a * (L a - (e/2)*B a)) z ].
Proof.
move=> cp kp.
have [c [cp' job]] := @aer_lemma_4_2 R n (1+C) D k (ltac:(by lra)) kp.
exists c; split=> // Y j A tau rho cy cj da mt rt tv dom r l t e d rp kl t1 ep e1 dp
  budget w cw range per lip x R0 g L nu B f.
have lp := lt_le_trans (mulr_gt0 kp rp) kl.
have [act tests] := @aer_localisation_signed R Y cy A tau C mt rt rho cp da tv dom.
have bf := @constant_integral R Y tau mt (radon_compact_finite rt cy) 1.
rewrite mul1r in bf.
have mass : radon_value tau (fun _ => 1) <= d*r^+n * Exp (D*t).
  rewrite (radon_valueP bf) -lee_fin fineK //.
  by rewrite (ge0_fin_numE (measure_nonnegative mt setT)) (radon_compact_finite rt cy).
have [src point] := job Y j A tau _ cy cj act mt rt tests r l t e d rp kl t1 ep e1 dp
  mass w cw range per lip x.
have same a : 0 < a -> B a = radon_value tau (g a) + d :=
  @aer_background_average R n l d Y j tau lp dp cy cj mt rt x a.
split.
- move=> s sp sr; rewrite /f (same s sp); exact (src s sp sr).
move=> s h sp sr mh rh finite sign integral.
have nonneg a (ha : s <= a <= R0) : 0 <= F l h (x,a) :=
  @aer_contact_average_nonnegative R n l lp h x a mh rh finite
    (lt_le_trans sp (andP ha).1).
rewrite /f (same s sp) in sign.
have input := point s (fun a => F l h (x,a)) sp sr nonneg sign.
have [positive [cost total]] : 0 < w x /\ F l h (x,s)+(e/2)*(radon_value tau (g s)+d) <= L s /\
    forall u, s <= u <= R0 -> exists z, 0 <= z /\
      int s u (fun a => a * (L a - (e/2)*(radon_value tau (g a)+d))) z.
  suff area : forall u, s <= u <= R0 -> exists z, 0 <= z /\
      int s u (fun a => a * (A (fun y => w (j y) * g a y) -
        e * (radon_value tau (g a)+d) - F l h (x,a))) z.
    have [p q h0] := input area; exact (conj p (conj q h0)).
  move=> u su; have [z [zp iz]] := integral u su.
  exists z; split=> //.
  apply: (@aer_contact_interval_congr R _ _ s u z _ iz)=> a /andP[sa _].
  by rewrite /f (same a (lt_le_trans sp sa)).
split=> //; first by rewrite (same s sp).
move=> u su; have [z [zp iz]] := total u su.
exists z; split=> //.
apply: (@aer_contact_interval_congr R _ _ s u z _ iz)=> a /andP[sa _].
by rewrite (same a (lt_le_trans sp sa)).
Qed.
End LocalisationAmbient.
