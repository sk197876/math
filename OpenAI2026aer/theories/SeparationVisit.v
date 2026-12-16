(** OpenAI (2026), Proposition 4.3. The estimate and
    the exclusion of other contacts at a stopping time. *)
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

From Federer Require Import RealCurveDerivativeUP LebesgueScalarMeasure.
From OpenAI2026aer Require Import NearHitLocalisation NearHitRates NearHitGaussian
  NearHitSource NearHitRetention NearHitObstruction SeparationEnvelope.

From OpenAI2026aer Require Import NearHitCompact ContactWeight ContactVisits
  LocalisationBackground SeparationChild SeparationSignedCells
  SeparationReach InwardSignedWeight GaussianTail.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section SeparationVisit.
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

(** Source for [aer_separation_twice]: blueprint
    eq:ct:stopping-q. The contact is at most one radius
    away from the midpoint of the cube. *)
Local Lemma aer_separation_twice (r : R) : 0 < r -> r+r <= 4*r.
Proof. by move=> rp; lra. Qed.

(** Source for [aer_separation_visit]: blueprint
    eq:ct:nearhit-scalar, eq:ct:nearhit-bank and
    eq:ct:child-contact-bound. Use the same cut-off in the
    comparison with the periodic kernel and in the sum of
    the signed charges over the children. *)
Theorem aer_separation_visit (C Cs K B : R) :
  1 <= C -> 0 <= Cs -> 1 <= K -> 0 <= B ->
  exists h0 : R, 2 <= h0 /\
  forall (N T J r s : R) (i : nat)
    (x : X) (Y : metricType R) (j : Y -> X)
    (tau : set Y -> \bar R) (A : (Y -> R) -> R) (b0 : X -> line)
    (M P Q Z : R -> R) (h bottom p q : R),
    let l := 16*r in let d := E (-T) in
    let e := pow T (-N) in let rho := r/pow T (4*N) in
    let g := env J T i in let I := radon_value tau in
    let U := fun t => A (fun y => G l (x-j y,t)) in
    let W := fun t => F l (measure_pushforward j tau) (x,t) in
    let k := fun t y => @aer_gaussian R V x t n (j y) in
    let w := fun y => b0 (j y) in
    let nu := @aer_localisation_background R n l d Y j tau in
    let V0 := fun t => F l nu (x,t) in
    let mesh := s/T^+2 in
    let mass := measure_pushforward j tau in
    let price := fun y => fine (mass (metric_closed_ball y (20*mesh)))+d*mesh^+n in
    let cells := fun u => forall y, mdist x y <= T*s ->
      forall f0, @aer_inward_signed_weight R V y mesh f0 ->
        A (fun z => f0 (j z)) <= u*price y in
    let cc := @aer_child_constant R n 20 in
    let f := fun t y => w y * k t y in
    let H := fun t => e/4*(I (k t)+d) in
    let S := fun t => 2*M t-P t-C*Q t+c T*Z t in
    2 <= N -> 40 <= T -> h0 <= L T -> (L T)^+201 <= T -> 0 <= J ->
    0 < r -> 0 < s -> s <= rho -> rho <= 1 ->
    compact (@setT Y) -> continuous j -> (forall y, @aer_contact_cube R n l (j y)) ->
    is_measure tau -> is_radon_measure tau ->
    @aer_contact_action R Y setT A (K*I (fun _ => 1)) ->
    (forall p : Y -> line, continuous p -> `|A p| <= K*I (fun y => `|p y|)) ->
    I (fun _ => 1) <= d*r^+n*E (2*T) ->
    mdist (@aer_contact_midpoint R n l) x <= r -> continuous b0 ->
    (forall y, 0 <= b0 y <= 1) -> (forall y, mdist x y <= r -> b0 y = 1) ->
    (forall t, 0 < t -> V0 t = W t+d) ->
    0 <= h -> h+e/2*V0 s <= U s ->
    (forall t, s <= t <= rho -> exists z, 0 <= z /\
      int s t (fun u => u*(U u-e/2*V0 u)) z) ->
    (forall t, S t = A (f t)) ->
    (forall t, s <= t <= rho ->
      [ /\ 0 <= Q t, 0 <= Z t <= P t, P t <= I (f t) /\ M t <= I (f t),
         I (f t) <= Cs*(P t+Q t)+e/16*d &
         exists a, D (fun u => u^+2*M u) t a /\ t*(2*M t-P t-H t) <= a ]) ->
    (forall t, s <= t <= rho -> W t <= 2^+n*(2*g t)) ->
    (forall t, rho/16 <= t <= 2*rho -> W t < g t) ->
    (forall v, 0 < v <= rho -> forall u, u <= W rho ->
      rho^+2*u <= B/T*(v^+2*g v)) ->
    bottom <= s -> 0 <= p -> 0 <= q -> cc*q <= e/16 ->
    K*I (fun _ => 1)*aer_gaussian_tail n (T*s) s <= e/16*d ->
    cells p -> (bottom = s -> cells q) ->
    [ /\ bottom < s, h <= cc* p*V0 s &
       forall v, s <= v <= rho -> v <= (L T)^+20*s -> W v < g v ].
Proof.
move=> c1 cs k1 bn.
have [h0 [h2 near]] := @aer_near_hit_compact R n C Cs K B c1 cs k1 bn.
exists h0; split=> //.
move=> N T J r s i x Y j tau A b0 M P Q Z h bottom p q
  l d e rho g I U W k w nu V0 mesh mass price cells cc f H S
  n2 high big power jn rp sp sr r1 cy cj cube mt rt act dom total
  centre cb range on background hn sign cumulative source data upper top
  energy low pn qn cheap tail step floor.
have t1 : 1 <= T by apply: le_trans high; rewrite ler1n.
have tp := lt_le_trans ltr01 t1.
have lp : 0 < l by rewrite /l mulr_gt0.
have dp : 0 < d := real_exponential_positive laws _.
have ep : 0 < e := (andP (@aer_contact_margin R N T (le_trans (ler0n R 2) n2) t1).1).1.
have mp : 0 < mesh := divr_gt0 sp (exprn_gt0 2 tp).
have [guard [small _]] := @aer_separation_interior R T s N r n2 high sp sr.
have room := @aer_contact_midpoint_room R n l r (ltac:(by rewrite /l (ltr_pM2r rp) ltr_nat)).
have wide := aer_separation_twice rp.
have space := @aer_contact_room_subset R n l _ x _ r room
  (le_trans (lerD centre (lexx r)) wide).
have cw : continuous (w : Y -> line).
  move=> y; exact (@continuous_comp Y X line _ _ y (@cj y) (cb _)).
have wr y : 0 <= w y <= 1 := range (j y).
have inner y (hy : mdist x (j y) < r) : w y = 1 := on _ (ltW hy).
have tp' := lt_le_trans sp sr.
have [_ _ [_ cost] _ _] := data rho (introT andP (conj sr (lexx _))).
have cap := le_trans cost
  (@aer_near_hit_local_mass R n Y j tau cy cj mt rt l x lp w rho tp' cw wr).
have info t (st : s <= t <= rho) :
    [ /\ 0 <= Q t, 0 <= Z t <= P t, P t <= I (f t),
       I (f t) <= Cs*(P t+Q t)+e/16*d &
       exists a, D (fun u => u^+2*M u) t a /\ t*(2*M t-P t-H t) <= a ].
  have [qa za [pa _] scalar derivative] := data t st.
  by split.
have [dv gap exclude] := near N T J r s i x Y j tau A w M P Q Z V0 h n2
  t1 big power jn rp sp sr r1 cy cj cube mt rt act dom total space cw wr
  inner background hn sign cumulative source info upper top
  (fun v vr => energy v vr _ cap).
have room' z (hz : mdist x z <= T*s) : @aer_contact_room R n l z (20*mesh).
  have le : 20*mesh <= s.
    apply: le_trans small; apply: ler_peMr (mulr_ge0 (ler0n R 20) (ltW mp)) _.
    by rewrite lerDl (ltW tp).
  exact (@aer_contact_room_subset R n l x z r _ space
    (le_trans (lerD hz le) guard)).
have fn := @aer_background_finite R n l d Y j tau lp dp cy cj mt rt.
have inside y (hy : mdist x y <= T*s) : b0 y = 1 by apply: on; apply: (le_trans _ guard); apply: (le_trans hy); rewrite lerDl (ltW sp).
change (is_true (`|U s-S s| <= e/4*d)) in gap.
rewrite (source s) in gap.
have [strict pay] := @aer_separation_signed_cells R n x s T mesh 20 l Y j tau d
  A (K*I (fun _ => 1)) b0 e p q h (U s) bottom sp mp t1 (ltac:(by rewrite ler1n)) lp
  small dp cj mt (radon_compact_finite rt cy) room' fn act cb range inside
  ep hn dv sign gap low pn qn cheap tail step floor.
by split.
Qed.
End SeparationVisit.
