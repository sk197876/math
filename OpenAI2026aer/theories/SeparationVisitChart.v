(** OpenAI (2026), Proposition 4.3. The estimate
    at a contact in the chart of the parent. *)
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

From Federer Require Import MonotoneDaniellIntegralUP CompactMetricSubset
  NormMetricScaleContinuity.
From OpenAI2026aer Require Import ContactNodeMass ContactRoom NearHitKernel
  ContactAction ContactRadon LocalisationSigned NearHitCutoff GaussianProbes GaussianCutoff NearHitMeasure ContactNodeRoom.

From Federer Require Import RealCurveDerivativeUP LebesgueScalarMeasure.
From OpenAI2026aer Require Import NearHitLocalisation NearHitRates NearHitGaussian
  NearHitSource NearHitRetention NearHitObstruction SeparationEnvelope.

From OpenAI2026aer Require Import NearHitCompact ContactWeight ContactVisits
  LocalisationBackground SeparationChild SeparationSignedCells SeparationTranslation
  SeparationReach InwardSignedWeight GaussianTail.

From OpenAI2026aer Require Import ContactCombination ContactChartComponents
  ContactChart ContactPlacement ContactChartBalls SeparationChartData
  SeparationChildPrice SeparationVisit SeparationVisitData TotalVariation MassVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section SeparationVisitChart.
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


Local Notation L := (@RealExponential.logarithm R).
Local Notation laws := (@RealExponential.laws R).
Local Notation D := (@has_real_curve_derivative R).
Local Notation env := (@aer_separation_envelope R).
Local Notation c := (@aer_far_coefficient R).
Local Notation int a b f v := (is_measure_subset_integral (@lebesgue_scalar_measure R) `[a,b]
  (real_total_integrand f) v%:E).

Local Notation measure := (set X -> \bar R).
Local Notation cube := (@aer_contact_cube R n).
Local Notation Z l := [the metricType R of (@metric_subset R V (cube l))].
Local Notation j l := (fun z : Z l => (val z : X)).
Local Notation centre := (@aer_contact_midpoint R n).
Local Notation act := (@aer_contact_combination R V).
Local Notation val0 := (@radon_value R V).
Local Notation shift := (@aer_contact_placed_weight R n).
Local Notation total := (@aer_contact_total R V).
Local Notation cb := (@metric_closed_ball R V).
Local Notation test := (@aer_inward_signed_weight R V).
Local Notation cc := (@aer_child_constant R n 20).

(** Source for [aer_separation_chart_rule]: blueprint
    eq:ct:child-contact-bound. The constants are fixed\n    before the node, the contact and its scale. *)
Definition aer_separation_chart_rule (C Cs B h0 : R) :=
  forall (N T J r s : R) (i : nat)
    (x0 x : X) (a q0 : R) (proj ref var tilt cost far h : measure)
    (mn : is_measure proj) (rn : is_radon_measure proj)
    (mh : is_measure ref) (rh : is_radon_measure ref)
    (w0 b0 : X -> line) (bottom p q : R),
    let l := 16*r in let d := E (-T) in
    let e := pow T (-N) in let rho := r/pow T (4*N) in
    let g := env J T i in let K := 1+(C+3) in
    let move0 := @aer_contact_displacement R n x0 r in
    let y := x-move0 in let b1 := shift x0 r b0 in
    let base := total var tilt cost in
    let place := @aer_contact_placed_measure R n x0 r a in
    let tau := place base in let I := radon_value tau in
    let mu := measure_pushforward (j l) tau in
    let nu := @aer_localisation_background R n l d (Z l) (j l) tau in
    let A := @aer_contact_combination R (Z l) (place proj) (place ref)
      (place tilt) (place cost) (place far) q0 C (c T) in
    let U := fun z t => A (fun w => G l (z-j l w,t)) in
    let W := fun t => F l mu (x,t) in
    let mesh := s/T^+2 in
    let g0 := fun t => aer_local_gaussian y t b0 in
    let M := fun t => a*aer_mass_action mn rn mh rh q0 (g0 t) in
    let P := fun t => a*val0 tilt (g0 t) in
    let Q := fun t => a*val0 cost (g0 t) in
    let k := fun t z => @aer_gaussian R V x t n (j l z) in
    let f := fun t z => b1 (j l z)*k t z in
    let H := fun t => e/4*(I (k t)+d) in
    let price := fun z => fine ((a%:E * base (cb z (4*mesh)%R))%E)+d*mesh^+n in
    let cells := fun u => forall z, mdist x z <= T*s ->
      forall w, test (z-move0) mesh w ->
        a*act proj ref tilt cost far q0 C (c T) w <= u*price (z-move0) in
    2 <= N -> 40 <= T -> h0 <= L T -> (L T)^+201 <= T -> 0 <= J ->
    0 < r -> 0 < s -> s <= rho -> rho <= 1 ->
    0 < a -> 0 <= q0 ->
    aer_total_variation (aer_mass_action mn rn mh rh q0) var ->
    is_measure tilt -> is_radon_measure tilt ->
    is_measure cost -> is_radon_measure cost ->
    is_measure far -> is_radon_measure far ->
    (forall Y, (far Y <= tilt Y)%E) ->
    fine ((a%:E * base (cb x0 (4*r)%R))%E) <= d*r^+n*E (2*T) ->
    mdist (centre l) x <= r -> continuous b0 ->
    (forall z, 0 <= b0 z <= 1) -> (forall z, mdist y z <= r -> b0 z = 1) ->
    (forall z, ~ cb x0 (4*r) z -> b0 z = 0) ->
    (forall t, 0 < t -> F l nu (x,t) = W t+d) ->
    @aer_contact_finite_measure R V h -> is_radon_measure h ->
    @aer_contact_local_signs R n l rho e (shift x0 r w0) U nu h x s ->
    (forall t, s <= t <= rho ->
      I (f t) <= Cs*(P t+Q t)+e/16*d /\
      exists v, D (fun u => u^+2*M u) t v /\ t*(2*M t-P t-H t) <= v) ->
    (forall t, s <= t <= rho -> W t <= 2^+n*(2*g t)) ->
    (forall t, rho/16 <= t <= 2*rho -> W t < g t) ->
    (forall v, 0 < v <= rho -> forall u, u <= W rho ->
      rho^+2*u <= B/T*(v^+2*g v)) ->
    bottom <= s -> 0 <= p -> 0 <= q -> cc*q <= e/16 ->
    K*I (fun _ => 1)*aer_gaussian_tail n (T*s) s <= e/16*d ->
    cells p -> (bottom = s -> cells q) ->
    [ /\ bottom < s, F l h (x,s) <= cc* p*F l nu (x,s) &
      forall v, s <= v <= rho -> v <= (L T)^+20*s -> W v < g v ].

(** Source for [aer_separation_visit_chart]: blueprint
    eq:ct:nearhit-scalar, eq:ct:nearhit-bank and
    eq:ct:child-contact-bound. Use the original coordinates
    for the signed action on a child. The first variation
    and the scalar comparison are needed on the full
    interval of scales starting at the contact. *)
Theorem aer_separation_visit_chart (C Cs B : R) :
  1 <= C -> 0 <= Cs -> 0 <= B ->
  exists h0 : R, 2 <= h0 /\
  aer_separation_chart_rule C Cs B h0.
Proof.
move=> c1 cs bn.
have k1 : 1 <= 1+(C+3) by rewrite lerDl addr_ge0 ?ler0n //; exact: le_trans ler01 c1.
have [h0 [h2 visit]] := @aer_separation_visit R n C Cs _ B c1 cs k1 bn.
exists h0; split=> //.
move=> N T J r s i x0 x a q0 proj ref var tilt cost far h mn rn mh rh w0 b0
  bottom p q l d e rho g K move0 y b1 base place tau I mu nu A U W mesh g0 M
  P Q k f H price cells n2 high big power jn rp sp sr r1 ap qp tv
  mp pr mq rq mf rf subset0 growth centre0 cb0 range on off
  background [hm _ small] hr [_ sign cumulative] data upper top energy low pn qn
  cheap tail step floor.
have t1 : 1 <= T by apply: le_trans high; rewrite ler1n.
have tp := lt_le_trans ltr01 t1.
have lp : 0 < l by rewrite /l mulr_gt0.
have x2 := le_trans h2 big.
have [_ /andP[cn ch] _] := @aer_near_hit_range_size R T x2 power.
have c0 : 0 <= c T <= 1 by rewrite cn (le_trans ch) //; rewrite ler_pdivrMr // mul1r ler1n.
have [mt rt mass bound dom] := @aer_contact_chart_action R n x0 r a proj ref var
  tilt cost far q0 rp ap mn rn mh rh mp pr mq rq mf rf qp tv subset0 C (c T) c1 c0.
have total0 : I (fun _ => 1) <= d*r^+n*E (2*T) by rewrite /I /tau /place /base mass.
have cz := @compact_metric_subset_whole R V (cube l) (@aer_contact_cube_compact R n l).
have cj := @metric_subset_inclusion_continuous R V (cube l).
have fm := @aer_contact_node_finite R n (Z l) (j l) tau cz cj mt rt.
have cube0 z : cube l (j l z) := set_valP z.
have hn := @aer_contact_average_nonnegative R n l lp h x s hm hr small sp.
have cont : continuous (b1 : X -> line).
  have cd : continuous (fun z : X => (z-move0 : X)).
    apply: (@metric_fixed_lipschitz_continuous R V V _ 1 ler01)=> u v.
    by rewrite aer_contact_shift_distance mul1r.
  move=> z; exact (@continuous_comp X X line _ _ z (@cd z) (cb0 _)).
have one z (near : mdist x z <= r) : b1 z = 1.
  by apply: on; rewrite /y aer_contact_shift_distance.
have [guard [tiny _]] := @aer_separation_interior R T s N r n2 high sp sr.
have hp : 0 < mesh := divr_gt0 sp (exprn_gt0 2 tp).
have fit : 20*mesh <= s.
  apply: le_trans tiny; apply: ler_peMr (mulr_ge0 (ler0n R 20) (ltW hp)) _.
  by rewrite lerDl (ltW tp).
have pull := @aer_contact_chart_weight R n x0 r a proj ref tilt cost far q0 C (c T)
  rp ap mn rn mh rh mp pr mq rq mf rf.
have child := @aer_separation_child_price R n x0 r a rp base A _
  fm pull x T s mesh d.
pose Z0 t := a*val0 far (g0 t).
refine (visit N T J r s i x (Z l) (j l) tau A b1 M P Q Z0 (F l h (x,s))
  bottom p q n2 high big power jn rp sp sr r1 cz cj cube0 mt rt bound dom
  total0 centre0 cont (fun z => range _) one background hn sign cumulative
  _ _ upper top energy low pn qn cheap tail _ _).
- move=> t.
  exact (@aer_separation_visit_action R n x0 r a proj ref tilt cost far q0 rp ap
    mn rn mh rh mp pr mq rq mf rf x b0 cb0 off C T t).
- move=> t st.
  have tp0 := lt_le_trans sp (andP st).1.
  have [qa fa pa ma] := @aer_separation_chart_bounds R n x0 r a proj ref var
    tilt cost far q0 rp ap mn rn mh rh mp pr mq rq mf rf qp tv subset0
    x b0 cb0 range off t tp0.
  have [scalar derivative] := data t st.
  by split=> //; split.
- exact (child p hp fit guard centre0 pn step).
by move=> eqn; exact (child q hp fit guard centre0 qn (floor eqn)).
Qed.
End SeparationVisitChart.
