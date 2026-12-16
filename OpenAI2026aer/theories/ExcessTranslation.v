(** OpenAI (2026), Lemma 5.2.
    Gaussian tests on representatives of the chart. *)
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
  GaussianProbes GaussianCutoff ContactDomination.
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


Section ExcessTranslation.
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
  (mr : is_measure rho) (rr : is_radon_measure rho)
  (mp : is_measure P) (pr : is_radon_measure P)
  (mq : is_measure Q) (rq : is_radon_measure Q).
Variable x : X.
Local Notation y0 := (x-d).
Local Notation gauss s := (@aer_gaussian R V x s n).
Local Notation f0 s f := (aer_local_gaussian y0 s f).
Local Notation g s f := (fun z : Z l => f (y z)*gauss s (J z)).

(** Source for [aer_excess_representatives]: blueprint
    ex:new-path and eq:ex:bank. The chart and the
    representatives have the same Gaussian distances. *)
Lemma aer_excess_representatives s (z : Z l) :
    @aer_gaussian R V y0 s n (y z) = gauss s (J z).
Proof. by rewrite /aer_gaussian aer_contact_shift_distance. Qed.

(** Source for [aer_excess_shifted]: blueprint eq:ex:bank.
    This changes the origin without rescaling the Gaussian. *)
Theorem aer_excess_shifted (mu : measure) s (f : X -> line) :
    is_measure mu -> is_radon_measure mu -> continuous f ->
    (forall z, ~ patch z -> f z = 0) ->
    term (place mu) (g s f) = a*value mu (f0 s f).
Proof.
move=> mm rm cf off.
have cg : continuous (f0 s f : X -> line).
  move=> z; exact (@continuousM R X f (@aer_gaussian R V y0 s n) z
    (cf z) (@aer_gaussian_kernel_continuous R n y0 s z)).
have zero z (out : ~ patch z) : f0 s f z = 0.
  by rewrite /aer_local_gaussian (off z out) mul0r.
rewrite -(@aer_contact_placed_weight_test R n 0 1 a ltr01 ap mu mm rm
  _ cg zero).
congr (term _ _); apply: funext=> z.
by rewrite /aer_contact_placed_weight /aer_local_gaussian aer_excess_representatives.
Qed.

(** Source for [aer_excess_signed_test]: blueprint eq:ex:bank.
    Restore the factor two in front of the signed mass. *)
Theorem aer_excess_signed_test s (f : X -> line) :
    continuous f -> (forall z, ~ patch z -> f z = 0) ->
    S0 (g s f) = 2*(a*(value N (f0 s f)-q*value H (f0 s f))) -
      a*value P (f0 s f)-C*(a*value Q (f0 s f)).
Proof.
move=> cf off.
rewrite /S0 /aer_contact_combination
  (@aer_excess_shifted N s f mn rn cf off)
  (@aer_excess_shifted H s f mh rh cf off)
  (@aer_excess_shifted P s f mp pr cf off)
  (@aer_excess_shifted Q s f mq rq cf off).
ring.
Qed.

(** Source for [aer_excess_charge_test]: blueprint eq:ex:bank.
    The estimate for the differentiated horizontal action
    uses all three positive measures with the same test. *)
Theorem aer_excess_charge_test (f : X -> line) :
    pos f -> (forall z, ~ patch z -> f z = 0) ->
    term T (fun z => f (y z)) =
      a*(value rho f+value P f+value Q f).
Proof.
move=> pf off.
have mt := @aer_contact_total_measure R V rho P Q mr mp mq.
have rt := @aer_contact_total_radon R V rho P Q mr rr mp pr mq rq.
rewrite -(@aer_contact_total_test R V rho P Q mr rr mp pr mq rq f pf).
exact (@aer_contact_placed_weight_test R n 0 1 a ltr01 ap tau mt rt f pf.1.1 off).
Qed.
End ExcessTranslation.
