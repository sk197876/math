(** OpenAI (2026), Lemma 5.3. The Gaussian and the compact test. *)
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

From OpenAI2026aer Require Import InwardSignedWeight NearHitRates ExcessUnitTests SignedBell SignedBellTail SignedCutAction GaussianTail.
From Federer Require Import EuclideanClosedBallCompact.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.


Section SignedGaussianCut.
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

Variables (a : R) (N H rho P Q D : measure) (q C Q0 : R)
  (x : X) (s t z : R) (u : X -> line).
Local Notation b := (32* t* s).
Local Notation T0 := (t-16* L t).
Local Notation v := (x-d).
Local Notation G0 r := (aer_local_gaussian v r u).
Local Notation F := (act N H P Q D q).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation A := (pow (2* pi) (-(n%:R/2))*(z^+n)^-1).
Local Notation H0 := (4* E 1*(b/z)).
Local Notation err := (2^+n* E (-((b/z)^+2/4))).
Hypotheses (ap : 0 < a) (qn : 0 <= q)
  (mn : is_measure N) (rn : is_radon_measure N)
  (mh : is_measure H) (rh : is_radon_measure H)
  (mp : is_measure P) (pr : is_radon_measure P)
  (mq : is_measure Q) (rq : is_radon_measure Q)
  (tv : aer_total_variation (aer_mass_action mn rn mh rh q) rho)
  (mt : is_measure (place a (tau rho P Q))) (rt : is_radon_measure (place a (tau rho P Q)))
  (cu : continuous u) (values : forall y, 0 <= u y <= 1)
  (off : forall y, ~ patch y -> u y = 0).

(** Source for [aer_signed_gaussian_charge]: blueprint
    eq:ex:threshold-cells. The ordinary Gaussian test
    on the chart is dominated by the periodic one. *)
Theorem aer_signed_gaussian_charge r : 0 < r ->
    a* value (tau rho P Q) (G0 r) <= priced a rho P Q x r.
Proof.
move=> rp.
destruct (@aer_excess_unit_tests R n a N H rho P Q q
  ap mn rn mh rh mp pr mq rq x qn tv mt rt r u rp cu values off) as [_ _ _ le ge].
have high := (andP ge).2.
have mr := aer_total_measure tv.
have rr := aer_total_radon tv.
have mm := @aer_contact_total_measure R V rho P Q mr mp mq.
have rm := @aer_contact_total_radon R V rho P Q mr rr mp pr mq rq.
rewrite (@aer_excess_shifted R n a ap x (tau rho P Q) r u mm rm cu off) in le.
exact (le_trans le high).
Qed.

(** Source for [aer_signed_gaussian_cut]: blueprint
    eq:ex:threshold-cells and eq:ct:separated-estimate.
    The price of the compact test includes the
    normalisation of the Gaussian and its Lipschitz
    constant on the comparison ball. *)
Theorem aer_signed_gaussian_cut :
  0 <= C -> C <= Q0 -> c T0 <= 1 ->
  0 < z -> z <= b -> b <= 1 ->
  is_measure D -> is_radon_measure D -> (forall Z, (D Z <= P Z)%E) ->
  (forall y, mdist v y <= 1 -> u y = 1) ->
  forall G1 B : R, priced a rho P Q x (2* z) <= B ->
    (forall w, @aer_inward_signed_weight R V v b w -> a* F C (c T0) w <= G1) ->
    a* F Q0 (c T0) (G0 z) <= A* H0* G1+2* err* B.
Proof.
move=> cn cq c1 zp zb small md rd far on G1 B cost sep.
have bp := lt_le_trans zp zb.
have [w [test split0]] := @aer_signed_bell_split R V n v z b zp zb u values
  (fun y hy => on _ (le_trans hy small)).
have kw := (aer_inward_signed_compact bp test).1.
have ck := @euclidean_closed_metric_ball_compact R n 0 (4*1).
have pf r (rp : 0 < r) : pos (G0 r).
  split; first exact (aer_local_gaussian_test v r ck cu off).
  move=> y; exact (mulr_ge0 (andP (values y)).1 (ltW (aer_gaussian_positive v n rp y))).
have twice := mulr_gt0 (ltr0n R 2) zp.
have hp := (@aer_signed_bell_test R V v z b zp zb).1.
have rp := ltW (mulr_gt0 (aer_gaussian_prefactor_positive n zp) hp).
have en : 0 <= err := mulr_ge0 (exprn_ge0 _ (ler0n R 2)) (ltW (real_exponential_positive laws _)).
have le := @aer_signed_cut_action R V N H rho P Q D q C Q0 (c T0) a (A* H0) err
  mn rn mh rh mp pr mq rq md rd far qn tv ap rp en cn cq c1 _ _ _
  (pf z zp) kw (pf _ twice) split0.
apply: (le_trans le); apply: lerD; first exact (ler_wpM2l rp (sep _ test)).
exact (ler_wpM2l (mulr_ge0 (ler0n R 2) en)
  (le_trans (aer_signed_gaussian_charge twice) cost)).
Qed.
End SignedGaussianCut.
