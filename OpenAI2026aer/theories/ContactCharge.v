(** OpenAI (2026), proof of Proposition 4.3.
    The charge of all centres. *)
From mathcomp Require Import finmap.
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
  ContactRoom ContactGaussianComparison ContactThreshold.
From Federer Require Import CountablyClosedFamilyUP CenteredBallCoverUP
  FiniteCoverMeasureBounds.
From OpenAI2026aer Require Import ContactCover ContactBad ContactPacking.
From Federer Require Import RadonMeasureUP MeasureSupport RadonSupport
  MeasureSplit.
From OpenAI2026aer Require Import ContactBins.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Charge.
Variable R : realType.
Variable n : nat.
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Local Notation E := (@RealExponential.exponential R).
Local Notation ball := (@metric_closed_ball R V).
Variable l : R.
Local Notation K := (@aer_contact_gaussian R n l).
Local Notation measure := (set X -> \bar R).
Local Notation F := (@aer_contact_average R n K).
Local Notation cube := (@aer_contact_cube R n l).
Local Notation room := (@aer_contact_room R n l).
Local Notation P := (@aer_contact_packing_constant R n).
Local Notation B := (@aer_contact_ball_constant R n).
Variables h nu : measure.
Variables J a rho : R.
Variable U : set X.
Variable m : nat.
Variable b : 'I_m -> R.

(** Source for [aer_contact_assignment]: blueprint eq:ct:good-ball
    to eq:ct:charged-tests. Every centre has a scale in
    the indicated range. The enlarged ball is contained
    in the same event U for all centres. *)
Definition aer_contact_assignment :=
  forall x, measure_support h x -> exists i s,
    b i <= s <= 2*b i /\ s <= rho /\ room x (J*s) /\
    F h (x,s) <= a*F nu (x,s) /\ ball x (J*s) `<=` U.

Let good := [set x | exists r, 0 < r <= J*rho /\ ball x r `<=` U /\
  (h (ball x r) <= (2*a)%:E * nu (ball x r))%E].
Let bad := measure_support h `\` good.
Hypothesis lp : 0 < l.
Hypothesis fh : @aer_contact_finite_measure R V h.
Hypothesis hr : is_radon_measure h.
Hypothesis fn : @aer_contact_finite_measure R V nu.
Hypothesis null : nu (~` cube) = 0%E.
Hypothesis jp : 1 <= J.
Hypothesis ap : 0 <= a.
Hypothesis rp : 0 < rho.
Hypothesis bp : forall i, 0 < b i.
Hypothesis assign : aer_contact_assignment.
Let mh := aer_contact_is_measure fh.
Let mn := aer_contact_is_measure fn.

Local Lemma remaining x : bad x ->
    exists i s, b i <= s <= 2*b i /\
      @aer_contact_bad R n l h nu J a x s.
Proof.
move=> [hx out].
have [i [s [size [sr [space [test event]]]]]] := @assign x hx.
exists i,s; split=> //; split=> //; split=> // r /andP[pr rs].
rewrite leNgt; apply/negP=> gt; apply: out.
exists r; split.
- rewrite pr /=; exact (le_trans rs (ler_wpM2l (le_trans ler01 jp) sr)).
split.
- move=> y hy; exact (event y (le_trans hy rs)).
- rewrite -(@aer_contact_finite_value R V h fh (ball x r))
    -(@aer_contact_finite_value R V nu fn (ball x r)) -EFinM lee_fin.
  exact (ltW gt).
Qed.

(** Source for [aer_contact_charge_split]: blueprint eq:ct:good-total
    and eq:ct:bad-total. Only the bad centres incur the
    factor equal to the number of scale intervals. *)
Theorem aer_contact_charge_split C :
    @aer_contact_colour_bound R n C ->
    fine (h setT) <= C*(2*a*fine (nu U)) +
      m%:R * (C * ((2*a*(E (-(J^+2/4))*2^+n) / B) *
        (P*fine (nu setT)))).
Proof.
move=> cover.
have jp' := lt_le_trans ltr01 jp.
have gp := @aer_contact_good_total R n C cover h nu mh fn good U
  (2*a) (J*rho) (mulr_ge0 (ler0n R 2) ap) (mulr_gt0 jp' rp) (fun _ hx => hx).
have badp := @aer_contact_bad_total R n l h nu J a lp fh fn null jp ap
  C cover m b bad bp remaining.
have sub : measure_support h `<=` good `|` bad.
  move=> x hx; case: (pselect (good x))=> yes; [by left|by right].
have rest : setT `<=` measure_support h `|` (~` measure_support h).
  by move=> x _; case: (pselect (measure_support h x))=> hx; [left|right].
have all := @measure_binary_cover R X h mh _ _ _ rest.
rewrite (radon_support_complement_null mh hr) adde0 in all.
have both := @measure_binary_cover R X h mh _ _ _ sub.
rewrite -lee_fin EFinD (@aer_contact_finite_value R V h fh setT).
exact (le_trans all (le_trans both (leeD gp badp))).
Qed.
End Charge.

Section Price.
Variable R : realType.
Variable n : nat.
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Local Notation measure := (set X -> \bar R).
Local Notation P := (@aer_contact_packing_constant R n).
Local Notation B := (@aer_contact_ball_constant R n).
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).

(** Source for [aer_contact_charge]: blueprint eq:ct:good-total
    and eq:ct:bad-total. The constant depends only on the
    dimension and precedes the choice of all node data. *)
Theorem aer_contact_charge :
    exists D : R, 0 < D /\
    forall (l : R) (h nu : measure) (J a rho : R) (U : set X)
      (m : nat) (b : 'I_m -> R) (r : R),
    0 < l -> @aer_contact_finite_measure R V h -> is_radon_measure h ->
    @aer_contact_finite_measure R V nu -> nu (~` @aer_contact_cube R n l) = 0%E ->
    1 <= J -> 0 <= a -> 0 < rho -> (forall i, 0 < b i) ->
    @aer_contact_assignment R n l h nu J a rho U m b ->
    0 <= r -> fine (nu U) <= r*fine (nu setT) ->
    fine (h setT) <= D*a*(r+m%:R*E (-(J^+2/4)))*fine (nu setT).
Proof.
have [C [cp cover]] := @aer_contact_covering R n.
pose A := C*2*2^+n*P / B.
have bp := @aer_contact_ball_constant_pos R n.
have pp := @aer_contact_packing_positive R n.
have a0 : 0 < A := divr_gt0
  (mulr_gt0 (mulr_gt0 (mulr_gt0 cp (ltr0n R 2))
    (exprn_gt0 n (ltr0n R 2))) pp) bp.
exists (2*C+A); split; first by lra.
move=> l h nu J a rho U m b r lp fh hr fn null jp ap rp pos assign r0 cost.
have bound := @aer_contact_charge_split R n l h nu J a rho U m b
  lp fh hr fn null jp ap rp pos assign C cover.
pose e := E (-(J^+2/4)).
pose v := fine (nu setT).
have vp : 0 <= v := fine_ge0 (measure_nonnegative (aer_contact_is_measure fn) _).
have up := ler_wpM2l (ltW cp) (ler_wpM2l (mulr_ge0 (ler0n R 2) ap) cost).
have ep : 0 <= m%:R*e := mulr_ge0 (ler0n R _) (ltW (real_exponential_positive laws _)).
have le : 2*C*r + A*(m%:R*e) <= (2*C+A)*(r+m%:R*e).
  rewrite mulrDr; apply: lerD.
  - exact (ler_wpM2r r0 (ltac:(by lra) : 2*C <= 2*C+A)).
  - exact (ler_wpM2r ep (ltac:(by lra) : A <= 2*C+A)).
apply: (le_trans bound); apply: (le_trans (lerD up (lexx _))).
apply: (le_trans (y := (2*C*r+A*(m%:R*e)) * (a*v))).
- rewrite le_eqVlt; apply/orP; left; apply/eqP; rewrite /A /e /v; ring.
apply: (le_trans (ler_wpM2r (mulr_ge0 ap vp) le)).
rewrite le_eqVlt; apply/orP; left; apply/eqP; rewrite /e /v; ring.
Qed.
End Price.
