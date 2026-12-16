(** OpenAI (2026), Lemma 5.2.
    The retained source in logarithmic time. *)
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
  NearHitMeasure ExcessLogIntegral.
From Federer Require Import RealCurveDerivativeUP LebesgueScalarMeasure.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.


Section ExcessRetain.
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

(** Source for [aer_excess_retain]: blueprint ex:new-path and
    eq:ex:bank. At the first scale the signed source with
    cut-off is nonnegative. At every later scale the
    integral of its retained part is nonnegative. *)
Theorem aer_excess_retain (C : R) : 0 <= C ->
    exists c : R, 0 < c /\
    forall (l T eta d s rho : R) (x : X) (Y0 : metricType R)
      (j0 : Y0 -> X) (tau : set Y0 -> \bar R)
      (A : (Y0 -> R) -> R) (w : Y0 -> line),
    let B := radon_value tau in
    let m := B (fun _ => 1) in
    let nu := @aer_localisation_background R n l d Y0 j0 tau in
    let V0 := fun t => avg l nu (x,t) in
    let P := fun t => A (fun y => G l (x-j0 y,t)) in
    let K := fun t y => @aer_gaussian R V x t n (j0 y) in
    let S0 := fun t => A (fun y => w y * K t y) in
    let H := fun t => eta/4*(B (K t)+d) in
    let f := fun t => E t^+2*(S0 (E t)-H (E t)) in
    16 <= l -> 1 <= T -> 0 < eta <= 1 -> 0 < d -> 0 < s ->
    s <= rho -> rho <= c*eta^+2/T^+2 ->
    compact (@setT Y0) -> continuous j0 -> (forall y, S l (j0 y)) ->
    is_measure tau -> is_radon_measure tau ->
    @aer_contact_action R Y0 setT A (C* m) -> m <= d ->
    (forall p : Y0 -> line, continuous p ->
      `|A p| <= C * B (fun y => `|p y|)) ->
    @aer_contact_room R n l x 1 -> continuous w ->
    (forall y, 0 <= w y <= 1) -> (forall y, mdist x (j0 y) < 1 -> w y = 1) ->
    eta/2*V0 s <= P s ->
    (forall t, s <= t <= rho -> exists z, 0 <= z /\
      int s t (fun r => r*(P r-eta/2*V0 r)) z) ->
    exists Z0 : R -> R, 0 <= S0 s /\ 0 <= f (L s) /\ Z0 (L s) = 0 /\
      forall t, L s <= t <= L rho ->
        [ /\ D Z0 t (f t), 0 <= Z0 t &
          int s (E t) (fun u => u*(S0 u-H u)) (Z0 t) ].
Proof.
move=> cn.
have kp : (0:R) < 16 by rewrite ltr0n.
have [c [cp cut]] := @aer_near_hit_cutoff R n C 0 16 cn kp.
exists c; split=> // l T eta d s rho x Y0 j0 tau A w B m nu V0 P K S0 H f
  width t1 /andP[ep e1] dp sp sr small cy cj inside mt rt action mass dom
  room cw wr full point low.
have lp := lt_le_trans kp width.
have bd : m <= d*1^+n * E (0*T).
  by rewrite expr1n mul0r (real_exponential_zero laws) !mulr1.
apply: (@aer_excess_log_integral R P S0 V0 H s rho eta d sp sr (ltW ep) point);
  last exact low.
- move=> t /andP[st tr].
  have tp := lt_le_trans sp st.
  have hi := @aer_near_hit_majorant R n Y0 j0 tau cy cj mt rt l x lp t tp.
  have eqn := @aer_contact_background_identity R n Y0 j0 tau cy cj mt rt
    l d lp x t dp tp.
  have [cost keep] := @aer_near_hit_retention R eta d _ _ _ (ltW ep) (ltW dp) hi eqn.
  split=> //.
  have wl : 16*1 <= l by rewrite mulr1.
  have near : t <= c*eta^+2*1/T^+2 by rewrite mulr1; exact (le_trans tr small).
  exact (cut l 1 t T eta d m ltr01 wl t1 ep e1 tp near dp bd
    x Y0 j0 w A room cj inside cw wr full action).
- move=> t tp.
  have [p [der _]] := @aer_near_hit_source R n V Y0 x j0 tau cy cj mt rt A
    (C* m) C action cn dom w cw wr (fun v => B (K v)) t tp (lexx _).
  by exists p.
move=> t tp; exact (@aer_near_hit_background R n V Y0 x j0 tau cy cj mt rt
  eta d t tp).
Qed.
End ExcessRetain.
