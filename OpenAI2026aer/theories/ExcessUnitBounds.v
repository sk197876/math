(** OpenAI (2026), Section 5.3. Control of the two error integrals. *)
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
  NearHitMeasure ContactProbability ExcessCompact ExcessMassOrder
  ExcessUnitMass ExcessUnitTail ExcessChartTail ExcessTailBounds.
From Federer Require Import MonotoneDaniellIntegralUP.
From Federer Require Import RealNormUP Hom FunctionLatticeUP.
From Federer Require Import NormMetricScaleContinuity.
From Federer Require Import EuclideanLebesgueDimensions EuclideanBallVolume
  MeasureScaleIntegral RadonWeightedPushforwardIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.


Section ExcessUnitBounds.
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
Variables N tau : measure.
Local Notation T := (place tau).
Local Notation image mu := (measure_pushforward J (place mu)).
Local Notation vol := (@euclidean_lebesgue_measure R n).
Local Notation mv := (@euclidean_lebesgue_is_measure R n).
Variable L : R.
Hypotheses (ap : 0 < a) (mn : is_measure N) (rn : is_radon_measure N)
  (mt : is_measure T) (rt : is_radon_measure T)
  (lp : 0 < L)
  (area : forall H, H `<=` ball z0 (4*1) ->
    (image N H <= L%:E * vol H + image tau H)%E).

Variables (mt0 : is_measure tau) (rt0 : is_radon_measure tau).
Variable x : X.
Local Notation y0 := (x-d).
Local Notation G0 s := (@aer_gaussian R V x s n).
Local Notation F s := (@aer_contact_average R n (G l) (image tau) (x,s)).
Local Notation W0 s := (fun z : Z l => G0 s (J z)).

Variables (b L0 s : R) (K : set X) (f eta : X -> R)
  (df : R_n R n -> Hom (R_n R n) R^o).
Local Notation W := (aer_gaussian_weight y0 s).
Local Notation tail := ((5*2^+n)*E (-(L0^+2/8))).
Local Notation high := (@aer_excess_outer_weight R n y0 L0 s f).
Variables (D0 e delta U D Y0 : R).
Local Notation size r := (s^+2*r).
Local Notation I := (s^+2*delta).
Local Notation A := ((D0+1)*(L+b+1)).

(** Source for [aer_excess_unit_tail_bounds]: blueprint
    eq:ex:moment-derivative and eq:ex:rough-height.
    Only the dilation estimates at s and at twice s
    enter the bound. Here U, D and Y0 already carry
    the factor a. *)
Theorem aer_excess_unit_tail_bounds :
    0 <= L0 -> 0 < s -> L0*s <= 1 ->
    compact K -> aer_chart_cutoff y0 K 1 f eta df ->
    (forall z, ~ patch z -> f z = 0 /\ eta z = 0) ->
    (forall z, eta z <= D0) -> 0 <= D0 ->
    0 <= b -> 0 <= e -> e <= 1 -> 0 <= delta -> delta <= 1 ->
    tail <= e*delta -> F s <= b*delta -> F (2*s) <= b*delta ->
    U <= a*value tau (W f) -> D <= F s -> Y0 <= a*value tau (W eta) ->
    [ /\ 1 <= A, size U <= (2+L0^+2)*(A*I), size D <= A*I,
      size (a*value N high) <= e*(A*I) &
      size Y0 <= e*(A*I) /\ size (a*value N (W eta)) <= e*(A*I) ].
Proof.
move=> tn sp room ck cut off cap dn bn en e1 pn p1 small lo hi pay tilt edge.
have lp0 : 0 < l by rewrite /l mulr1 ltr0n.
have cz := @compact_metric_subset_whole R V (S l) (@aer_contact_cube_compact R n l).
have cj := @metric_subset_inclusion_continuous R V (S l).
have tp := mulr_gt0 (ltr0n R 2) sp.
have g1 := (andP (@aer_near_hit_majorant R n (Z l) J T cz cj mt rt l x lp0 s sp)).2.
have g2 := (andP (@aer_near_hit_majorant R n (Z l) J T cz cj mt rt l x lp0 (2*s) tp)).2.
have g3 := @aer_excess_unit_mass R n a N tau L ap mn rn mt rt lp area x (2*s) tp.
destruct (@aer_excess_unit_tail R n a tau ap mt0 rt0 x L0 s
  K f eta df D0 tn sp room ck cut off cap dn) as [first second _].
destruct (@aer_excess_unit_tail R n a N ap mn rn x L0 s
  K f eta df D0 tn sp room ck cut off cap dn) as [_ fourth third].
have nn := mulr_ge0 (mulr_ge0 (ler0n R 5) (exprn_ge0 n (ler0n R 2)))
  (ltW (real_exponential_positive (@RealExponential.laws R) (-(L0^+2/8)))).
have rn0 := mulr_ge0 dn nn.
exact (@aer_excess_tail_bounds R s L0 b L D0 e delta tail (F s) (F (2*s))
  bn (ltW lp) dn e1 pn p1 nn small lo hi _ _ _ _ _
  (le_trans pay (le_trans first
    (lerD (ler_wpM2l (addr_ge0 ler01 (sqr_ge0 L0)) g1) (ler_wpM2l nn g2)))) tilt
  (le_trans third (ler_wpM2l nn g3))
  (le_trans edge (le_trans second (ler_wpM2l rn0 g2)))
  (le_trans fourth (ler_wpM2l rn0 g3))).
Qed.
End ExcessUnitBounds.
