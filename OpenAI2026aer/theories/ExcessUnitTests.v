(** OpenAI (2026), Lemma 5.2.
    Comparison of the three Gaussian components. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.


Section ExcessUnitTests.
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
Local Notation y z := (J z-d).
Local Notation ball := (@metric_closed_ball R V).
Local Notation patch := (ball 0 (4*1)%R).
Local Notation pos := (@positive_function_lattice R X
  (@compactly_supported_continuous_functions R X)).
Local Notation value := (@radon_value R V).
Local Notation term := (@radon_value R (Z l)).
Variable a : R.
Local Notation place := (@aer_contact_placed_measure R n 0 1 a).
Variables N H rho P Q : measure.
Variables q C : R.
Local Notation tau := (@aer_contact_total R V rho P Q).
Local Notation T := (place tau).
Local Notation S0 := (@aer_contact_combination R (Z l)
  (place N) (place H) (place P) (place Q) (place P) q C 0).
Hypothesis ap : 0 < a.
Hypotheses (mn : is_measure N) (rn : is_radon_measure N)
  (mh : is_measure H) (rh : is_radon_measure H)
  (mp : is_measure P) (pr : is_radon_measure P)
  (mq : is_measure Q) (rq : is_radon_measure Q).
Variable x : X.
Local Notation y0 := (x-d).
Local Notation gauss s := (@aer_gaussian R V x s n).
Local Notation f0 s f := (aer_local_gaussian y0 s f).
Local Notation g s f := (fun z : Z l => f (y z)*gauss s (J z)).

Local Notation F s := (@aer_contact_average R n (G l) (measure_pushforward J T) (x,s)).
Local Notation M s f := (a*(value N (f0 s f)-q*value H (f0 s f))).
Local Notation D s f := (a*value P (f0 s f)).
Local Notation U s f := (a*value Q (f0 s f)).
Local Notation shifted := (fun z : Z l => J z-d).
Local Notation term0 s := (fun z : Z l => gauss s (J z)).

(** Source for [aer_excess_shift_continuous]: blueprint ex:new-path. *)
Lemma aer_excess_shift_continuous : continuous shifted.
Proof.
have cj := @metric_subset_inclusion_continuous R V (S l).
move=> z; exact (@continuousB R X (Z l) J (fun _ => d) z
  (@cj z) (@cst_continuous (Z l) X d z)).
Qed.

Hypotheses (qp : 0 <= q)
  (tv : aer_total_variation (aer_mass_action mn rn mh rh q) rho)
  (mt : is_measure T) (rt : is_radon_measure T).

(** Source for [aer_excess_unit_tests]: blueprint eq:ex:bank.
    The same positive charge dominates the signed
    mass, the tilt and the reference charge. *)
Theorem aer_excess_unit_tests s (f : X -> line) :
    0 < s -> continuous f -> (forall z, 0 <= f z <= 1) ->
    (forall z, ~ patch z -> f z = 0) ->
    [ /\ 0 <= D s f, 0 <= U s f,
      `|M s f|+D s f+U s f <= term T (g s f),
      term T (g s f) <= term T (term0 s) &
      0 <= term T (term0 s) <= F s ].
Proof.
move=> sp cf values off.
have lp : 0 < l by rewrite /l mulr1 ltr0n.
have cz := @compact_metric_subset_whole R V (S l) (@aer_contact_cube_compact R n l).
have cj := @metric_subset_inclusion_continuous R V (S l).
have cp : continuous (term0 s : Z l -> line).
  move=> z; exact (@continuous_comp (Z l) X line J (gauss s) z
    (@cj z) (@aer_gaussian_kernel_continuous R n x s _)).
have cg : continuous (g s f : Z l -> line).
  move=> z; exact (@continuousM R (Z l) (fun u => f (shifted u)) (term0 s) z
    (@continuous_comp (Z l) X line shifted f z (@aer_excess_shift_continuous z)
      (cf _)) (cp z)).
have gp z : 0 <= g s f z :=
  mulr_ge0 (andP (values _)).1 (ltW (aer_gaussian_positive x n sp _)).
have [pos /andP[dn _] cost _ _] := @aer_contact_chart_components R n 0 1 a
  N H rho P Q P q ltr01 ap mn rn mh rh mp pr mq rq mp pr qp tv
  (fun _ => lexx _) _ cg gp.
have shift := @aer_excess_shifted R n a ap x.
rewrite (shift P s f mp pr cf off) in dn cost.
rewrite (shift Q s f mq rq cf off) in pos cost.
rewrite (shift N s f mn rn cf off) (shift H s f mh rh cf off)
  [q*(a*_)]mulrCA -mulrBr in cost.
split=> //.
- apply: (monotone_daniell_integral_monotone (radon_value_daniell mt rt)
    (aer_contact_test cz cg) (aer_contact_test cz cp))=> z.
  exact (ler_piMl (ltW (aer_gaussian_positive x n sp _)) (andP (values _)).2).
exact (@aer_near_hit_majorant R n (Z l) J T cz cj mt rt l x lp s sp).
Qed.
End ExcessUnitTests.
