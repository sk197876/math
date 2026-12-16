(** OpenAI (2026), Proposition 4.3. Simultaneous localisation
    of the signed source and its positive control. *)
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
  LocalisationBackground ContactProbability.
From Federer Require Import MeasurePushforward PushforwardMeasurableSets
  BorelRegularMeasureUP RadonBorelRegularity RadonMeasureUP
  BorelFunctionUP BorelFunctionBasic RadonWeightedPushforwardIntegral.

From Federer Require Import MonotoneDaniellIntegralUP.
From OpenAI2026aer Require Import ContactNodeMass ContactRoom NearHitKernel
  ContactAction ContactRadon LocalisationSigned NearHitCutoff GaussianProbes GaussianCutoff NearHitMeasure ContactNodeRoom.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section NearHitLocalisation.
Variable R : realType.
Variable n : nat.
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].

Local Notation G := (@aer_contact_gaussian R n).
Local Notation F l := (@aer_contact_average R n (G l)).
Local Notation E := (@RealExponential.exponential R).
Local Notation pow := (@real_power R).

(** Source for [aer_near_hit_localisation]: blueprint
    eq:ct:nearhit-scalar and eq:ct:nearhit-bank. Both bounds
    hold on the whole vertical interval. The constants are
    chosen before the period and the two measures. *)
Theorem aer_near_hit_localisation (C D : R) :
  1 <= C -> exists H : R, 0 < H /\
  forall (N T r d : R) (x : X) (Y : metricType R) (j : Y -> X)
    (tau : set Y -> \bar R) (A : (Y -> R) -> R) (w : Y -> line),
    let l := 16*r in let e := pow T (-N) in
    let B := radon_value tau in let M := B (fun _ => 1) in
    let W := F l (measure_pushforward j tau) in
    2 <= N -> 1 <= T -> H <= T -> 0 < r -> 0 < d ->
    compact (@setT Y) -> continuous j -> (forall y, @aer_contact_cube R n l (j y)) ->
    is_measure tau -> is_radon_measure tau ->
    @aer_contact_action R Y setT A (C*M) -> M <= d*r^+n*E (D*T) ->
    @aer_contact_room R n l x r -> continuous w ->
    (forall y, 0 <= w y <= 1) -> (forall y, mdist x (j y) < r -> w y = 1) ->
    forall s, 0 < s -> s <= r/pow T (4*N) ->
    let f := fun y => w y * @aer_gaussian R V x s n (j y) in
    `|A (fun y => G l (x-j y,s)) - A f| <= e/4*d /\
    `|W (x,s) - B f| <= e/4*d.
Proof.
move=> c1.
have [a [ap cost]] := @aer_near_hit_cutoff R n C D 16
  (le_trans ler01 c1) (ltr0n R 16).
exists a^-1; split; first by rewrite invr_gt0.
move=> N T r d x Y j tau A w l e B M W n2 t1 large rp dp cy cj inside mt rt
  act total room cw wr full s sp high f.
have nn : 0 <= N by lra.
have ep := (@aer_contact_margin R N T nn t1).1.
have bound := le_trans high (@aer_contact_scaled_localisation R N T r a
  n2 t1 rp ap large).
have lp := mulr_gt0 (ltr0n R 16) rp.
have base := @aer_contact_radon_action R Y cy tau mt rt.
have mn := aer_contact_action_norm base.
have wide : @aer_contact_action R Y setT B (C*M).
  have le : M <= C*M := ler_peMl mn c1.
  constructor; first exact (le_trans mn le).
  - exact (@aer_contact_action_add R Y setT _ _ base).
  - exact (@aer_contact_action_scale R Y setT _ _ base).
  move=> g h cg hn lim.
  exact (le_trans (@aer_contact_action_bound R Y setT _ _ base g h cg hn lim)
    (ler_wpM2r hn le)).
have main := cost l r s T e d M rp (lexx _) t1 (andP ep).1 (andP ep).2 sp
  bound dp total x Y j w.
split; first exact (main A room cj inside cw wr full act).
rewrite /W (@aer_contact_node_average R n Y j tau cy cj mt rt l lp x s sp).
exact (main B room cj inside cw wr full wide).
Qed.
End NearHitLocalisation.
