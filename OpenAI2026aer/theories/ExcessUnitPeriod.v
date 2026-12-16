(** OpenAI (2026), Lemma 5.2.
    Error from the other representatives. *)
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
  ContactAction LocalisationSigned NearHitCutoff NearHitSource NearHitRetention
  NearHitMeasure ContactRadon.
From Federer Require Import RealCurveDerivativeUP LebesgueScalarMeasure.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.


Section ExcessUnitPeriod.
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
Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation D := (@has_real_curve_derivative R).
Local Notation avg l0 := (@aer_contact_average R n (G l0)).
Local Notation int a b f v := (is_measure_subset_integral (@lebesgue_scalar_measure R) `[a,b]
  (real_total_integrand f) v%:E).

(** Source for [aer_excess_unit_period]: blueprint ex:new-path and
    eq:ex:maximiser-bounds. Apply the local comparison
    to the positive charge, with the full unit margin. *)
Theorem aer_excess_unit_period :
    exists c : R, 0 < c /\
    forall (l T d s : R) (x : X) (Y0 : metricType R)
      (j0 : Y0 -> X) (tau : set Y0 -> \bar R) (w : Y0 -> line),
    let B := radon_value tau in
    let mu := measure_pushforward j0 tau in
    let K := fun y => @aer_gaussian R V x s n (j0 y) in
    16 <= l -> 1 <= T -> 0 < d -> 0 < s -> s <= c/T^+2 ->
    compact (@setT Y0) -> continuous j0 -> (forall y, S l (j0 y)) ->
    is_measure tau -> is_radon_measure tau -> (tau setT <= d%:E)%E ->
    @aer_contact_room R n l x 1 -> continuous w ->
    (forall y, 0 <= w y <= 1) -> (forall y, mdist x (j0 y) < 1 -> w y = 1) ->
    avg l mu (x,s) <= B (fun y => w y * K y)+d/4.
Proof.
have kp : (0:R) < 16 by rewrite ltr0n.
have [c [cp cut]] := @aer_near_hit_cutoff R n 1 0 16 ler01 kp.
exists c; split=> // l T d s x Y0 j0 tau w B mu K width t1 dp sp small cy cj
  inside mt rt budget room cw wr full.
have lp := lt_le_trans kp width.
pose m := B (fun _ => 1).
have fin := radon_compact_finite rt cy.
have action : @aer_contact_action R Y0 setT B (1* m).
  by rewrite mul1r; exact (@aer_contact_radon_action R Y0 cy tau mt rt).
have mass : m <= d.
  have one := @constant_integral R Y0 tau mt fin 1.
  rewrite mul1r in one.
  rewrite /m /B (radon_valueP one) -lee_fin.
  have ff : (fine (tau setT))%:E = tau setT.
    by apply: fineK; rewrite (ge0_fin_numE (measure_nonnegative mt setT)).
  by rewrite ff.
have bd : m <= d*1^+n * E (0*T).
  by rewrite expr1n mul0r (real_exponential_zero laws) !mulr1.
have wl : 16*1 <= l by rewrite mulr1.
have near : s <= c*1^+2*1/T^+2 by rewrite expr1n !mulr1.
have le := cut l 1 s T 1 d m ltr01 wl t1 ltr01 (lexx _) sp near dp bd
  x Y0 j0 w B room cj inside cw wr full action.
rewrite (@aer_contact_node_average R n Y0 j0 tau cy cj mt rt l lp x s sp).
have hi := le_trans (ler_norm _) le.
rewrite mulrAC mul1r in hi.
by rewrite -lerBlDl.
Qed.
End ExcessUnitPeriod.
