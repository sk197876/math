(** OpenAI (2026), Lemma 5.1 and the proof of Lemma 5.2.
    Transfer to the signed functional of the chart. *)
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
  ExcessStartMass ExcessLocal ContactBad ContactThreshold ExcessProtection ExcessPlaced
  MassVariation ContactChart ContactCombination ContactMassOrder ContactPlacement.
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


Section ExcessChartStart.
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
Local Notation vol := (@euclidean_unit_ball_volume R n).
Local Notation B := (@aer_contact_ball_constant R n).
Local Notation M := (@euclidean_lebesgue_measure R n).
Local Notation avg := (@aer_contact_average R n (G l)).
Local Notation measure := (set X -> \bar R).
Local Notation shift := (@aer_contact_placed_weight R n).
Local Notation total := (@aer_contact_total R V).
Local Notation signed := (@aer_contact_combination R V).
Local Notation ball := (@metric_closed_ball R V).

(** Source for [aer_excess_chart_start]: blueprint ex:new-path and
    eq:ex:threshold-control. Retain the variation bound for
    later differentiation of the signed source. *)
Theorem aer_excess_chart_start (C : R) : 1 <= C ->
    exists L N c : R, 0 < L /\ 0 < N /\ 0 < c /\
    forall T eta d rho a delta h : R, 1 <= T -> 0 < eta <= 1 ->
    0 < d -> 0 < rho <= 1 -> 0 < a -> 0 < delta -> 0 < h ->
    L*h <= eta -> (rho^+n)^-1*N*d < delta ->
    rho <= c*eta^+2/T^+2 ->
    forall (u q : R) (proj ref var tilt cost : measure)
      (mn : is_measure proj) (rn : is_radon_measure proj)
      (mh : is_measure ref) (rh : is_radon_measure ref) (w0 : X -> line),
    0 < u -> 0 < q -> 2*delta <= B*(u*a)*vol ->
    aer_total_variation (aer_mass_action mn rn mh rh q) var ->
    is_measure tilt -> is_radon_measure tilt ->
    is_measure cost -> is_radon_measure cost ->
    (u%:E * total var tilt cost (ball 0%R (4*1)%R) <= d%:E)%E ->
    (forall x, 0 <= w0 x <= 1) ->
    (forall x y, `|w0 y-w0 x| <= mdist x y) ->
    (forall x, 1 < mdist (0 : X) x -> w0 x = 0) ->
    @aer_excess_split R n proj ref var tilt cost q C h a ->
    (4+l^+n)*eta*d < u*signed proj ref tilt cost tilt q C 0 w0 ->
    let w := shift 0 1 w0 in
    let g := @aer_contact_placed_measure R n 0 1 u in
    let A := @aer_contact_combination R (Z l)
      (g proj) (g ref) (g tilt) (g cost) (g tilt) q C 0 in
    let tau := g (total var tilt cost) in
    let mu := measure_pushforward J tau in
    let nu := background l d tau in
    let U := fun (x : X) (s : R) => A (fun z => G l (x-J z,s)) in
    is_measure tau /\ is_radon_measure tau /\ (tau setT <= d%:E)%E /\
    is_daniell_integral (@compactly_supported_continuous_functions R (Z l)) A /\
    (exists variation, aer_total_variation A variation /\
      forall H, (variation H <= (C+3)%:E * tau H)%E) /\
    exists (h0 : measure) (E0 : set X),
      [ /\ @aer_contact_finite_measure R V h0, is_radon_measure h0,
        ((eta*d)%:E <= h0 E0)%E &
        forall x, E0 x -> exists s v,
        [ /\ @aer_excess_contact R n l mu delta rho w U eta nu x s v,
          mdist z0 x <= 1, avg h0 (x,s) <= (C+3)*delta &
          forall t, s <= t <= 2*rho -> avg mu (x,t) <= delta ] ].
Proof.
move=> cp.
have kp : 0 < C+3 by lra.
destruct (@aer_excess_start_mass R n (C+3) kp) as [L [N [c [lp [np [cp0 start]]]]]].
exists L,N,c.
split; first exact lp.
split; first exact np.
split; first exact cp0.
move=> T eta d rho a delta h t1 ep dp rp ap high hp low small bound
  u q proj ref var tilt cost mn rn mh rh w0 up qp price tv mp pr mq rq budget
  values lip off split0 big w g A tau mu nu U.
have mr := aer_total_measure tv.
have rr := aer_total_radon tv.
have order := @aer_contact_mass_variation_order R V proj ref var q mn rn mh rh
  (ltW qp) tv.
have zero : 0 <= (0:R) <= 1 by apply/andP; split; [exact (lexx _) | exact ler01].
destruct (@aer_contact_chart_source R n 0 1 u proj ref var tilt cost tilt q C 0
    ltr01 up mn rn mh rh mr rr mp pr mq rq mp pr (ltW qp) order cp zero
    (fun Y => lexx (tilt Y))) as [mt [rt [amount [da [variation [av dom]]]]]].
have hi : (tau setT <= d%:E)%E by rewrite /tau /g amount.
split; first exact mt.
split; first exact rt.
split; first exact hi.
split; first exact da.
split; first by exists variation.
have slope x y : `|w0 y-w0 x| <= mdist x y / 1 by rewrite divr1 lip.
have [val0 [le support]] :=
  @aer_contact_placed_weight_bounds R n 0 1 w0 values slope off.
have le0 x y : `|w y-w x| <= mdist x y by rewrite -[leRHS]divr1; exact (le x y).
have cw : continuous w0.
  apply: (@metric_fixed_lipschitz_continuous R V line w0 1 ler01)=> x y.
  by rewrite real_line_metric_distanceE distrC mul1r lip.
have vanish y : ~ ball 0 (4*1) y -> w0 y = 0.
  rewrite /metric_closed_ball /= => /negP; rewrite -ltNge=> far.
  apply: (off y); apply: (le_lt_trans _ far); by rewrite mulr1 ler1n.
have agree := @aer_contact_chart_weight R n 0 1 u proj ref tilt cost tilt q C 0
  ltr01 up mn rn mh rh mp pr mq rq mp pr w0 cw vanish.
have cost0 : 0 < C := lt_le_trans ltr01 cp.
have upper := @aer_excess_placed R n 0 1 u proj ref var tilt cost q
  ltr01 up mn rn mh rh mp pr mq rq qp tv C h a cost0 (ltW hp) ap split0.
apply: (start T eta d rho (u*a) delta h t1 ep dp rp (mulr_gt0 up ap) high hp
  low small bound price A tau variation w da mt rt av dom hi val0 le0 support upper).
by rewrite /A /g /w agree.
Qed.
End ExcessChartStart.
