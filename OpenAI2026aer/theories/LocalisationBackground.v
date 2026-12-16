(** OpenAI (2026), Lemma 4.2. The background
    measure in the covering space. *)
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
  EuclideanLebesgueDimensions StieltjesDistributionFunction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section LocalisationBackground.
Variables (R : realType) (n : nat).
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Variables l d : R.
Local Notation G := (@aer_contact_gaussian R n l).
Local Notation F := (@aer_contact_average R n G).
Local Notation C := (@aer_contact_cell R n l).
Local Notation cube := (@aer_contact_cube R n l).
Local Notation M := (@euclidean_lebesgue_measure R n).
Local Notation L := (measure_restrict M C).
Variable Y : metricType R.
Variable j : Y -> X.
Variable tau : set Y -> \bar R.
Local Notation B := (@radon_value R Y tau).
Local Notation image := (measure_pushforward j tau).
Local Notation uniform := (measure_scale d L).
Hypotheses (lp : 0 < l) (dp : 0 < d) (cy : compact (@setT Y))
  (cj : continuous j) (mt : is_measure tau) (rt : is_radon_measure tau).

(** Source for [aer_localisation_background]: blueprint ct:localization.
    The second term uses the half-open fundamental cell. *)
Definition aer_localisation_background (A : set X) :=
  (image A + uniform A)%E.
Local Notation nu := aer_localisation_background.

Let mi := @measure_pushforward_is_measure R Y X j tau mt.
Let fl := @aer_contact_cell_finite R n l lp.
Let ml := aer_contact_is_measure fl.
Let mu := @measure_scale_is_measure R X L d ml dp.

(** Source for [aer_background_mass]: blueprint ct:localization,
    before eq:ct:localized-source. The mass of tau may be zero. *)
Lemma aer_background_mass :
  nu setT = (B (fun _ => 1) + d* l^+n)%:E.
Proof.
have small := radon_compact_finite rt cy.
have h := @constant_integral R Y tau mt small 1.
rewrite mul1r in h.
rewrite /nu /image /measure_pushforward preimage_setT /uniform /measure_scale
  (@aer_contact_cell_volume R n l lp) -EFinM EFinD (radon_valueP h).
by rewrite fineK // (ge0_fin_numE (measure_nonnegative mt setT)).
Qed.

(** Source for [aer_background_finite]: blueprint ct:localization.
    Both summands are finite measures on the Borel sets. *)
Lemma aer_background_finite : @aer_contact_finite_measure R V nu.
Proof.
constructor; first exact (measure_binary_addition_is_measure mi mu).
- move=> A ba; apply: measure_binary_addition_measurable.
  + apply: pushforward_measurable_from_preimage.
    exact (@borel_regular_borel_measurable R Y tau mt (radon_borel_regular mt rt)
      _ (@borel_function_preimage Y X j (@continuous_borel_function Y X j cj) A ba)).
  exact (@measure_scale_measurable R X L ml d A (@aer_contact_borel_sets R V _ fl A ba)).
by rewrite aer_background_mass ltry.
Qed.

(** Source for [aer_background_carried]: blueprint ct:new-conventions.
    The image measure may charge the faces of the closed cube. *)
Lemma aer_background_carried :
  (forall z, cube (j z)) -> nu (~` cube) = 0%E.
Proof.
move=> inside.
have first : j @^-1` (~` cube) = set0.
  apply/seteqP; split; last exact: sub0set.
  by move=> z out; exfalso; exact (out (inside z)).
have second : C `&` ~` cube = set0.
  apply/seteqP; split; last exact: sub0set.
  by move=> z [cz out]; exfalso; exact (out (@aer_contact_cell_sub R n l z cz)).
by rewrite /nu /image /measure_pushforward /uniform /measure_scale
  /L /measure_restrict first second (measure_empty mt)
  (measure_empty (@euclidean_lebesgue_is_measure R n)) mule0 adde0.
Qed.

(** Source for [aer_background_average]: blueprint eq:ct:localized-source.
    The kernel integrates to one on the half-open cell. *)
Theorem aer_background_average (x : X) (s : R) :
  0 < s -> F nu (x,s) = B (fun y => G (x-j y,s)) + d.
Proof.
move=> sp.
pose f (z : X) := G (x-z,s).
have cf : continuous f.
  have cv := @aer_contact_gaussian_continuous R n l s lp sp.
  move=> z; exact (@continuous_comp X X line (fun y => x-y) (fun y => G (y,s)) z
    (@continuousB R X X (fun _ => x) id z (@cst_continuous X X x z)
      (@cvg_id X (nbhs z))) (cv _)).
have ft : continuous (fun y => f (j y)).
  move=> y; exact (@continuous_comp Y X line j f y (@cj y) (cf _)).
have val := radon_value_integral mt rt (aer_contact_test cy ft).
have im := (@real_total_pushforward_integral_iff R Y X tau mt j f val.1 _).1 val.
have uni := @measure_scale_integral R X L ml d dp _ _
  (@aer_contact_normalisation_integral R n l lp x s sp).
rewrite mule1 in uni.
have pos z : 0 <= f z :=
  ltW (@aer_contact_gaussian_positive R n l (x-z) s lp sp).
exact (radon_valueP (@variation_measure_real_integral R X image uniform mi mu f _ _
  pos im uni)).
Qed.
End LocalisationBackground.
