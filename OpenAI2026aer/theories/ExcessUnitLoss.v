(** OpenAI (2026), Lemma 5.2.
    The horizontal price on the unit chart. *)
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
From OpenAI2026aer Require Import GaussianDivergence.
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
  NearHitMeasure ContactProbability ExcessUnitTests ExcessAbsorption.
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


Section ExcessUnitLoss.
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

Local Notation F s := (@aer_contact_average R n (G l) (measure_pushforward J T) (x,s)).
Local Notation M s f := (a*(value N (f0 s f)-q*value H (f0 s f))).
Local Notation D s f := (a*value P (f0 s f)).
Local Notation U s f := (a*value Q (f0 s f)).
Local Notation shifted := (fun z : Z l => J z-d).
Local Notation term0 s := (fun z : Z l => gauss s (J z)).

Variables (L0 s : R) (K : set X) (f eta : X -> R)
  (df : R_n R n -> Hom (R_n R n) R^o).
Local Notation W := (aer_gaussian_weight y0 s).
Local Notation U0 w := (a*(value rho w+value P w+value Q w)).
Local Notation tail := ((5*2^+n)*E (-(L0^+2/8))).
Hypotheses (mt : is_measure T) (rt : is_radon_measure T).

(** Source for [aer_excess_unit_loss]: blueprint eq:ex:bank.
    The two Gaussian weights in the horizontal identity
    can both be integrated on the representatives. *)
Theorem aer_excess_unit_loss (b J0 D0 e d0 : R) :
    0 <= L0 -> 0 < s -> L0*s <= 1 ->
    compact K -> aer_chart_cutoff y0 K 1 f eta df ->
    (forall z, ~ patch z -> f z = 0 /\ eta z = 0) ->
    (forall z, eta z <= D0) ->
    0 <= b -> 0 <= J0 -> 0 <= D0 -> b*(1+L0^+2) <= e/4 ->
    (b+J0*D0)*tail <= e/4*d0 -> F (2*s) <= 1 ->
    b*U0 (W f) + J0*U0 (W eta) <= e/4*(term T (term0 s)+d0).
Proof.
move=> tn sp room ck cut off cap bn jn dn small far high.
have lp : 0 < l by rewrite /l mulr1 ltr0n.
have cz := @compact_metric_subset_whole R V (S l) (@aer_contact_cube_compact R n l).
have cj := @metric_subset_inclusion_continuous R V (S l).
have shift := @aer_excess_shift_continuous R n.
have kernel v : (fun z : Z l => @aer_gaussian R V y0 v n (shifted z)) =
    term0 v.
  by apply: funext=> z; exact (@aer_excess_representatives R n x v z).
have large : term T (fun z => @aer_gaussian R V y0 (2*s) n (shifted z)) <= 1.
  rewrite kernel.
  have tp := mulr_gt0 (ltr0n R 2) sp.
  exact (le_trans (andP (@aer_near_hit_majorant R n (Z l) J T cz cj mt rt
    l x lp (2*s) tp)).2 high).
have pay := @aer_excess_absorption R n y0 L0 s 1 K f eta df (Z l) shifted
  T cz shift mt rt J0 b D0 e d0 tn sp room ck cut cap bn jn dn small far large.
have val0 w (cw : continuous (w : X -> line)) (wp : forall z, 0 <= w z)
    (wo : forall z, ~ patch z -> w z = 0) (ko : forall z, ~ K z -> w z = 0) :
    term T (fun z => W w (shifted z)) = U0 (W w).
  have pos0 : pos (W w) := conj (aer_gaussian_weight_test y0 ck cw ko sp)
    (fun z => aer_gaussian_weight_nonnegative y0 sp (wp z)).
  apply: (@aer_excess_charge_test R n a rho P Q ap mr rr mp pr mq rq _ pos0).
  by move=> z out; rewrite /aer_gaussian_weight /aer_local_gaussian (wo z out) !mul0r.
rewrite (val0 f (aer_chart_cutoff_continuous cut)
    (fun z => (andP (aer_cutoff_values cut z)).1)
    (fun z h => (off z h).1) (fun z h => (aer_cutoff_outside cut h).1))
  (val0 eta (aer_cutoff_envelope cut) (aer_cutoff_positive cut)
    (fun z h => (off z h).2) (fun z h => (aer_cutoff_outside cut h).2))
  kernel in pay.
exact pay.
Qed.
End ExcessUnitLoss.
