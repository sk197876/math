(** OpenAI (2026), Section 5.3. The mass of a placed patch. *)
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
  NearHitMeasure ContactProbability ExcessCompact ExcessMassOrder.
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


Section ExcessUnitMass.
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

(** Source for [aer_excess_unit_area]: blueprint eq:ex:moment-derivative.
    The area estimate on the fourfold enlargement gives the
    same estimate on every subset of the covering space. *)
Theorem aer_excess_unit_area H :
    (image N H <= L%:E * vol H + image tau H)%E.
Proof.
pose A := ball z0 (4*1)%R `&` H.
have sub : A `<=` H by move=> y [_ h].
have eq : image N H = image N A.
  rewrite (@aer_contact_placed_image R n 0 1 a ltr01 N).
  rewrite /measure_scale /measure_pushforward /measure_restrict.
  congr (_ * N _)%E; apply/seteqP; split.
  - move=> y [hy uy]; split=> //; split; last exact uy.
    change (mdist z0 (y+d) <= 4*1).
    by rewrite -(@aer_contact_displacement_centre R n 0 1)
      aer_contact_shift_distance.
  by move=> y [hy [uy ly]]; split.
rewrite eq.
have in0 : A `<=` ball z0 (4*1)%R by move=> z [h0 _].
have step := @area A in0.
apply: (le_trans step).
apply: leeD.
- apply: lee_wpmul2l; first by rewrite lee_fin (ltW lp).
  exact (measure_mono mv sub).
exact (measure_mono (measure_pushforward_is_measure J mt) sub).
Qed.

Variable x : X.
Local Notation G0 s := (@aer_gaussian R V x s n).
Local Notation F s := (@aer_contact_average R n (G l) (image tau) (x,s)).
Local Notation W s := (fun z : Z l => G0 s (J z)).

(** Source for [aer_excess_unit_mass]: blueprint eq:ex:moment-derivative.
    The periodised charge and the uncut Gaussian on the
    representatives control the same tail. *)
Theorem aer_excess_unit_mass s : 0 < s ->
    term (place N) (W s) <= L + F s.
Proof.
move=> sp.
have lp0 : 0 < l by rewrite /l mulr1 ltr0n.
have cz := @compact_metric_subset_whole R V (S l) (@aer_contact_cube_compact R n l).
have cj := @metric_subset_inclusion_continuous R V (S l).
have cg : continuous (W s : Z l -> line).
  move=> z; exact (@continuous_comp (Z l) X line J (G0 s) z
    (@cj z) (@aer_gaussian_kernel_continuous R n x s _)).
have [mp [rp _]] := @aer_contact_placed_laws R n 0 1 a ltr01 ap N mn rn.
have iv mu (mm : is_measure (place mu)) (rm : is_radon_measure (place mu)) :
    is_measure_integral (image mu) (real_total_integrand (G0 s))
      (term (place mu) (W s))%:E.
  have it := radon_value_integral mm rm (aer_contact_test cz cg).
  exact ((@real_total_pushforward_integral_iff R (Z l) X (place mu) mm J
    (G0 s) it.1 _).1 it).
have est := @aer_excess_mass_order R n (image N) (image tau)
  (measure_pushforward_is_measure J mp) (@aer_excess_compact R n l _ mp rp).1
  (measure_pushforward_is_measure J mt) (@aer_excess_compact R n l _ mt rt).1
  L lp aer_excess_unit_area x s _ _ sp (iv N mp rp) (iv tau mt rt).
apply: (le_trans est); rewrite lerD2l.
exact (andP (@aer_near_hit_majorant R n (Z l) J T cz cj mt rt l x lp0 s sp)).2.
Qed.
End ExcessUnitMass.
