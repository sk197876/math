(** OpenAI (2026), Proposition 4.3. Tests of the
    compact representatives at the entrance scale. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section NearHitCompact.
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

(** Source for [aer_near_hit_compact]: blueprint
    eq:ct:nearhit-scalar through eq:ct:remote-side.
    The estimate on the signed average at the first scale
    will also enter the bound for the children. *)
Theorem aer_near_hit_compact (C Cs K B : R) :
  1 <= C -> 0 <= Cs -> 1 <= K -> 0 <= B ->
  exists h0 : R, 2 <= h0 /\
  forall (N T J r s : R) (i : nat)
    (x : X) (Y : metricType R) (j : Y -> X)
    (tau : set Y -> \bar R) (A : (Y -> R) -> R) (w : Y -> line)
    (M P Q Z V0 : R -> R) (h : R),
    let l := 16*r in let d := E (-T) in
    let e := pow T (-N) in let rho := r/pow T (4*N) in
    let g := env J T i in let I := radon_value tau in
    let U := fun t => A (fun y => G l (x-j y,t)) in
    let W := fun t => F l (measure_pushforward j tau) (x,t) in
    let k := fun t y => @aer_gaussian R V x t n (j y) in
    let f := fun t y => w y * k t y in
    let H := fun t => e/4*(I (k t)+d) in
    let S := fun t => 2*M t-P t-C*Q t+c T*Z t in
    2 <= N -> 1 <= T -> h0 <= L T -> (L T)^+201 <= T -> 0 <= J ->
    0 < r -> 0 < s -> s <= rho -> rho <= 1 ->
    compact (@setT Y) -> continuous j -> (forall y, @aer_contact_cube R n l (j y)) ->
    is_measure tau -> is_radon_measure tau ->
    @aer_contact_action R Y setT A (K*I (fun _ => 1)) ->
    (forall p : Y -> line, continuous p -> `|A p| <= K*I (fun y => `|p y|)) ->
    I (fun _ => 1) <= d*r^+n*E (2*T) ->
    @aer_contact_room R n l x r -> continuous w ->
    (forall y, 0 <= w y <= 1) -> (forall y, mdist x (j y) < r -> w y = 1) ->
    (forall t, 0 < t -> V0 t = W t+d) ->
    0 <= h -> h+e/2*V0 s <= U s ->
    (forall t, s <= t <= rho -> exists z, 0 <= z /\
      int s t (fun u => u*(U u-e/2*V0 u)) z) ->
    (forall t, S t = A (f t)) ->
    (forall t, s <= t <= rho ->
      [ /\ 0 <= Q t, 0 <= Z t <= P t, P t <= I (f t),
         I (f t) <= Cs*(P t+Q t)+e/16*d &
         exists a, D (fun u => u^+2*M u) t a /\ t*(2*M t-P t-H t) <= a ]) ->
    (forall t, s <= t <= rho -> W t <= 2^+n*(2*g t)) ->
    (forall t, rho/16 <= t <= 2*rho -> W t < g t) ->
    (forall v, 0 < v <= rho -> rho^+2*M rho <= B/T*(v^+2*g v)) ->
    [ /\ d <= V0 s, `|U s-S s| <= e/4*d &
       forall v, s <= v <= rho -> v <= (L T)^+20*s -> W v < g v ].
Proof.
move=> c1 cs k1 bn.
have kn := le_trans ler01 k1.
have kf := mulr_ge0 kn (ltW (@aer_near_hit_factor_positive R n)).
have cf : 0 <= (2:R)^+n*2 by rewrite mulr_ge0 ?exprn_ge0.
have [a [a2 node]] := @aer_near_hit_obstruction R C Cs _
  (2^+n*2) B c1 cs kf cf bn.
have [b [bp localise]] := @aer_near_hit_localisation R n K 2 k1.
exists (a+b); split; first by apply: (le_trans a2); rewrite lerDl (ltW bp).
move=> N T J r s i x Y j tau A w M P Q Z V0 h l d e rho g I U W k f H S
  n2 t1 high power jn rp sp sr r1 cy cj cube mt rt act dom total
  room cw wr inner background hn sign cumulative source data upper top energy.
have [big bt] := @aer_near_hit_threshold R T a b t1 a2 bp high.
have dp : 0 < d := real_exponential_positive laws _.
have lp : 0 < l by rewrite /l mulr_gt0.
have np := le_trans (ler0n R 2) n2.
have [/andP[ep e1] _] := @aer_contact_margin R N T np t1.
have en := ltW ep.
have gap := localise N T r d x Y j tau A w n2 t1 bt rp dp cy cj cube mt rt
  act total room cw wr inner.
have major := @aer_near_hit_majorant R n Y j tau cy cj mt rt l x lp.
pose X0 t := I (f t).
have costs t (st : s <= t <= rho) :
    [ /\ d <= V0 t, 0 <= H t <= e/4*V0 t, `|U t-S t| <= e/4*d &
       `|W t-X0 t| <= e/4*d ].
  have tp := lt_le_trans sp (andP st).1.
  have [dv hh] := aer_near_hit_retention en (ltW dp) (major t tp) (background t tp).
  have [left right] := gap t tp (andP st).2.
  by rewrite source; split.
have [dv _ tail _] := costs s (introT andP (conj (lexx _) sr)).
split=> //.
apply: (node T J i e s rho M P Q Z H W U X0 V0 h t1 big power jn
  (introT andP (conj en e1)) sp sr r1 hn sign cumulative _ _ costs _ _ top energy).
- move=> t tp.
  have eqn : S = (fun u => A (f u)) by exact/funext.
  change (exists v, D S t v /\ `|t*v| <= K * @aer_near_hit_factor R n * W (2*t)).
  rewrite eqn.
  exact (@aer_near_hit_source R n V Y x j tau cy cj mt rt A _ K act kn dom
    w cw wr W t tp (andP (major _ (mulr_gt0 (ltr0n R 2) tp))).2).
- exact (@aer_near_hit_background R n V Y x j tau cy cj mt rt e d).
- move=> t st; have [q0 z0 p0 price der] := data t st.
  have tp := lt_le_trans sp (andP st).1.
  have paid := @aer_near_hit_local_mass R n Y j tau cy cj mt rt l x lp w t tp cw wr.
  by split=> //; exact (le_trans (andP z0).2 (le_trans p0 paid)).
by move=> t st; rewrite -mulrA; exact (upper t st).
Qed.
End NearHitCompact.
