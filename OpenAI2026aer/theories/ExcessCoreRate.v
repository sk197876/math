(** OpenAI (2026), Lemma 5.1. Choice of the bottom parameters. *)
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

From Federer Require Import RealSubsetIntegralGraph RestrictedIntegralIdentity
  RadonMeasureUP RadonBorelRegularity BorelRegularMeasureUP
  CharacteristicFunctionUP CharacteristicFunctionSealed.
From OpenAI2026aer Require Import ContactIntegrals ContactFarRadon.

From Federer Require Import EuclideanLebesgueDimensions EuclideanBallVolume
  EuclideanClosedBallVolume EuclideanLebesgueCompactInner RadonCompactApproximation
  RadonApproximationBounds CompactNormDomainRadius MetricOpenShrinking
  BorelFamilyBasic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section ExcessCoreRate.
Variable R : realType.
Variable n : nat.
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation ball := (@metric_closed_ball R V).
Variable l : R.
Local Notation K := (@aer_contact_gaussian R n l).
Local Notation measure := (set X -> \bar R).
Local Notation F := (@aer_contact_average R n K).
Local Notation cube := (@aer_contact_cube R n l).
Local Notation room := (@aer_contact_room R n l).
Local Notation cell := (@aer_contact_cell R n l).
Local Notation P := (@aer_contact_packing_constant R n).
Local Notation B := (@aer_contact_ball_constant R n).
Variables e d : R.
Local Notation vol := (@euclidean_unit_ball_volume R n).
Let k := 2*2^+n / B.
Let c := 2*((e+2)*d) / (B*vol).
Local Notation price J := ((e*2^+n+2*(E (-(J^+2/4))*2^+n))/B).

(** Source for [aer_excess_core_radius]: blueprint ex:bottom.
    The exponential tail can be made smaller than the good
    coefficient independently of the bottom scale. *)
Theorem aer_excess_core_radius :
    0 < e -> exists J, 1 <= J /\ price J <= k*e.
Proof.
move=> ep.
pose J := 4 + 2/e.
have div := divr_gt0 (ltr0n R 2) ep.
have tail : 2*E (-(J^+2/4)) <= e.
  rewrite real_exponential_negative_inverse ler_pdivrMr;
    last exact (real_exponential_positive laws _).
  rewrite mulrC -ler_pdivrMr //.
  apply: (le_trans _ (real_exponential_tangent laws _)).
  rewrite /J expr2; nra.
exists J; split; first by rewrite /J; lra.
rewrite /k.
have bp := @aer_contact_ball_constant_pos R n.
rewrite [2*2^+n / B * e]mulrAC.
have invn : 0 <= B^-1 by rewrite invr_ge0 (ltW bp).
apply: (ler_wpM2r invn).
have := ler_wpM2r (exprn_ge0 n (ler0n R 2)) tail; nra.
Qed.

(** Source for [aer_excess_core_width]: blueprint ex:bottom.
    The only dependence on the original measure enters
    through the radius of the neighbourhood of H. *)
Lemma aer_excess_core_width (J w : R) :
    1 <= J -> 0 < w -> exists r : R, 0 < r /\
    forall s, 0 < s <= r -> [ /\ s <= 1, J*s <= 1 & J*s+s < w ].
Proof.
move=> jp wp.
pose b := Num.min 1 (w/2).
have pos : 0 < b by rewrite lt_min ltr01 divr_gt0 ?ltr0n.
have jp' : 0 < J+1 by lra.
exists (b/(J+1)); split; first exact (divr_gt0 pos jp').
move=> s /andP[sp sr]; rewrite ler_pdivlMr // /b le_min mulrC in sr.
have [lo hi] := andP sr.
have pc := mulr_ge0 (le_trans ler01 jp) (ltW sp).
by rewrite mulrDl mul1r in lo hi; split; lra.
Qed.

Variables C u : R.

(** Source for [aer_excess_core_rate]: blueprint ex:bottom.
    The tolerances for the two approximations are chosen
    before the scale of the strip and the contact measure. *)
Lemma aer_excess_core_rate :
    0 < C -> 0 < e -> 0 < d -> 0 < u ->
    exists v : R, 0 < v /\
    forall a x y z, a <= k*e -> x < v -> y < v -> 0 <= z ->
      C*(c*x)+C*(a*(P*z)+k*(P*y)) <= C*(k*P)*e*z+u.
Proof.
move=> cp ep dp up.
have bp := @aer_contact_ball_constant_pos R n.
have pp := @aer_contact_packing_positive R n.
have vp := (@euclidean_unit_ball_volumeE R n).2.
have tp := ltr0n R 2.
have kp : 0 < k := divr_gt0 (mulr_gt0 tp (exprn_gt0 n tp)) bp.
have hp : 0 < c := divr_gt0 (mulr_gt0 tp (mulr_gt0 (addr_gt0 ep tp) dp))
  (mulr_gt0 bp vp).
pose v := u/(C*(c+k*P)).
have cost := mulr_gt0 cp (addr_gt0 hp (mulr_gt0 kp pp)).
exists v; split; first exact (divr_gt0 up cost).
move=> a x y z ak xv yv zn.
have x0 := ler_wpM2l (ltW cp) (ler_wpM2l (ltW hp) (ltW xv)).
have y0 := ler_wpM2l (ltW cp) (ler_wpM2l (ltW kp) (ler_wpM2l (ltW pp) (ltW yv))).
have z0 := ler_wpM2l (ltW cp) (ler_wpM2r (mulr_ge0 (ltW pp) zn) ak).
have bill : v*(C*(c+k*P)) = u by rewrite /v divfK ?(gt_eqF cost).
nra.
Qed.
End ExcessCoreRate.
