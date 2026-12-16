(** OpenAI (2026), Section 5. The signed test after dilation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets cardinality reals constructive_ereal ereal
  topology set_interval normedtype ring lra.
From Federer Require Import RealMetricBackground MetricProductBackground
  MetricSubsetBackground InnerNorm InnerMetric InnerNormedTopology
  GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateTopology
  EuclideanLebesgueHaar FiniteCoordinates RealExponentialUP RealExponentialSealed
  RealExponentialLaws FlatExponentialPowerBound RealPower CircularTrigonometryUP
  CircularTrigonometrySealed RealTrigonometryUP MetricClosedBalls.
From Federer Require Import NonnegativeSum NonnegativeSumScale NonnegativeSumAdd
  NonnegativeSumSupport.
From OpenAI2026aer Require Import GaussianKernel ContactCell ContactGaussian
  ContactHeatKernel ContactScalar.
From Federer Require Import MeasureUP MeasureBasic MeasureIntegralUP
  MeasureSubsetIntegral MeasureAlmostUP MeasureAlmostBasic
  SummableRealFunctionUP SummableRealArithmetic StieltjesDistributionFunction
  MeasureRestriction TopologicalBorel RealTotalCharacteristicBounds.
From Allard Require Import AllardRadonMeasures AllardWeakTopology.
From OpenAI2026aer Require Import ContactTransfer ContactBorelSource ContactMeasure
  LocalisationBackground LocalisationConclusion ContactVisits ContactRoom
  ContactWeight ContactNodeRoom ContactParameters ContactDomain ContactBorel
  TotalVariation.
From Federer Require Import CompactMetricSubset TopologicalProductMaps
  MeasurePushforward RadonMeasureUP MeasureSupport DaniellIntegralUP
  CompactSupportFunctionUP RadonBorelRegularity BorelRegularMeasureUP
  CompactFiniteMeasurePushforward StructureEuclideanFiniteRadon.
From OpenAI2026aer Require Import ContactNodeMass ContactUniform
  ContactThreshold MassVariation ContactChart ContactCombination
  ContactMassOrder ContactPlacement ContactPlacementTests ContactChartComponents
  GaussianProbes GaussianCutoff ContactDomination ExcessTranslation
  NearHitMeasure ContactProbability.
From Federer Require Import MonotoneDaniellIntegralUP.
From Federer Require Import RealNormUP Hom FunctionLatticeUP.
From Federer Require Import NormMetricScaleContinuity.
From Federer Require Import EuclideanLebesgueDimensions EuclideanBallVolume
  MeasureScaleIntegral.

From OpenAI2026aer Require Import InwardSignedWeight NearHitRates ExcessUnitTests.
From OpenAI2026aer Require Import SeparationCoordinateTransport
  SignedGaussian SignedGaussianTransfer BaseDilation ExcessAdjusted.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.


Section ExcessSignedTransfer.
Variable R : realType.
Variable n : nat.
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Local Notation Y := (metric_product V [the metricType R of line]).
Local Notation G := (@aer_contact_gaussian R n).
Local Notation S := (@aer_contact_cube R n).
Local Notation Z l := [the metricType R of (@metric_subset R V (S l))].
Local Notation j l := (fun z : Z l => (val z : X)).
Local Notation E := (@RealExponential.exponential R).
Local Notation pow := (@real_power R).
Local Notation centre := (@aer_contact_midpoint R n).
Local Notation background l d :=
  (@aer_localisation_background R n l d (Z l) (j l)).
Let l := (16*1 : R).
Local Notation z0 := (centre l).
Local Notation J := (j l).
Local Notation measure := (set X -> \bar R).
Local Notation d := (@aer_contact_displacement R n 0 1).
Local Notation ball := (@metric_closed_ball R V).
Local Notation patch := (ball 0 (4*1)%R).
Local Notation pos := (@positive_function_lattice R X
  (@compactly_supported_continuous_functions R X)).
Local Notation value := (@radon_value R V).
Local Notation term := (@radon_value R (Z l)).
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation act := (@aer_contact_combination R V).
Local Notation tau := (@aer_contact_total R V).
Local Notation place a := (@aer_contact_placed_measure R n 0 1 a).
Local Notation priced a rho P Q x u := (@aer_contact_average R n (G l)
  (measure_pushforward J (place a (tau rho P Q))) (x,u)).
Local Notation c := (@aer_far_coefficient R).
Local Notation deg := ((100* n.+1)%N%:R : R).


Variables (B t0 : R) (y : X) (r : R) (N H rho P Q D : measure)
  (q C Q0 : R) (x : X) (s t z : R) (u : X -> line).
Local Notation a := ((r^+n)^-1).
Local Notation back := (@aer_base_inverse R (R_n R n) y r).
Local Notation dil := (@aer_base_dilation R (R_n R n) y r).
Local Notation push M := (measure_pushforward (back : X -> X) M).
Local Notation b := (32*t*s).
Local Notation T0 := (@aer_excess_adjusted R t).
Local Notation v := (x-d).
Local Notation F := (act N H P Q D q).
Local Notation w := (aer_local_gaussian v z u).
Local Notation test M := (a*value (push M) w).
Local Notation M0 := (a*(value (push N) w-q*value (push H) w)).
Local Notation mu := (place a (tau (push rho) (push P) (push Q))).

(** Source for [aer_excess_signed_transfer]: blueprint
    eq:ct:separated-estimate and eq:ex:threshold-cells.
    The separated estimate can use a smaller coefficient
    for the reference measure. The far term is preserved. *)
Theorem aer_excess_signed_transfer :
  @aer_signed_gaussian R n B t0 ->
  0 < r -> 0 <= q -> 1 <= C -> C <= Q0 -> t0 <= t ->
  0 < s -> 0 < b -> 2*b <= 1 -> s/t^+24 <= z <= s ->
  forall (mn : is_measure N) (rn : is_radon_measure N)
    (mh : is_measure H) (rh : is_radon_measure H),
  is_measure P -> is_radon_measure P -> is_measure Q -> is_radon_measure Q ->
  is_measure D -> is_radon_measure D -> (forall Z, (D Z <= P Z)%E) ->
  aer_total_variation (aer_mass_action mn rn mh rh q) rho ->
  is_measure mu -> is_radon_measure mu ->
  continuous u -> (forall y, 0 <= u y <= 1) -> (forall y, ~ patch y -> u y = 0) ->
  (forall y, mdist v y <= 1 -> u y = 1) ->
  priced a (push rho) (push P) (push Q) x (2*z) <= B* E (-t) ->
  (forall f, @aer_inward_signed_weight R V (dil v) (r*b) f ->
    F C (c T0) f <= pow T0 (-deg)* E (-T0)*(r*b)^+n) ->
  2*M0-test P-Q0*test Q+c T0*test D <= (t^+24)^-1* E (-t).
Proof.
move=> gauss rp qn c1 order start sp bp sz rz mn rn mh rh mp pr mq rq md rd
  sub tv mt rt cu values off on avg physical.
have [mn0 [rn0 [mh0 [rh0 tv0]]]] :=
  @aer_separation_transport_variation R n y r rp N H rho q mn rn mh rh tv qn.
have [mp0 pr0] := @aer_separation_transport_radon R n y r rp P mp pr.
have [mq0 rq0] := @aer_separation_transport_radon R n y r rp Q mq rq.
have [md0 rd0] := @aer_separation_transport_radon R n y r rp D md rd.
have ap : 0 < a by rewrite invr_gt0 exprn_gt0.
have unit0 := @aer_signed_gaussian_transfer R n y r rp v b bp N H P Q D q C
  (c T0) mn rn mh rh mp pr mq rq md rd (pow T0 (-deg)* E (-T0)) physical.
apply: (le_trans _ (gauss a (push N) (push H) (push rho) (push P) (push Q) (push D)
  q C Q0 x s t z u ap qn c1 order start sp sz rz mn0 rn0 mh0 rh0 mp0 pr0 mq0 rq0
  md0 rd0 (fun Z => sub (back @^-1` Z)) tv0 mt rt cu values off on avg unit0)).
rewrite /aer_contact_combination le_eqVlt; apply/orP; left; apply/eqP; ring.
Qed.
End ExcessSignedTransfer.
