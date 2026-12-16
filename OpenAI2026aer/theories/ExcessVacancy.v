(** OpenAI (2026), Lemma 5.1. The volume outside the exception. *)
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

From Federer Require Import MeasureSplit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section ExcessVacancy.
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
Local Notation M := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Local Notation vol := (@euclidean_unit_ball_volume R n).
Variables mu h : measure.
Variables H U : set X.
Local Notation V0 := (measure_restrict M (U `\` H)).
Hypotheses (lp : 0 < l)
  (fm : @aer_contact_finite_measure R V mu)
  (fh : @aer_contact_finite_measure R V h)
  (fv : @aer_contact_finite_measure R V V0).
Variables a d e s : R.
Hypotheses (ap : 0 < a) (dp : 0 < d) (ep : 0 <= e) (sp : 0 < s)
  (price : 2*d <= B*a*vol)
  (pay : forall Z, Z `<=` H -> (a%:E * M Z <= mu Z)%E).

Local Lemma split_ball x :
    ball x s `<=` U ->
    ((vol*s^+n)%:E <= M (ball x s `&` H) + V0 (ball x s))%E.
Proof.
move=> bu.
rewrite -(@euclidean_closed_ball_normalized_volume R n x s (ltW sp)).
apply: (@measure_binary_cover R X M hm)=> y byx.
case: (pselect (H y))=> hy.
- by left; split.
by right; split=> //; split=> //; exact (bu y byx).
Qed.

(** Source for [aer_excess_vacancy]: blueprint ex:bottom.
    At a point satisfying the bottom test, at least half the
    volume of the ball is outside the compact part. *)
Lemma aer_excess_vacancy x :
    ball x s `<=` U -> F mu (x,s) <= d ->
    vol*s^+n <= 2*fine (V0 (ball x s)).
Proof.
move=> bu bound.
pose A := ball x s.
have bp := @aer_contact_ball_constant_pos R n.
have sn := exprn_ge0 n (ltW sp).
have total := @split_ball x bu.
have fin : M (A `&` H) \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative hm _)).
  apply: (le_lt_trans (measure_mono hm (@subIsetl X A H))).
  by rewrite /A (@euclidean_closed_ball_normalized_volume R n x s (ltW sp)) ltry.
have bill := le_trans (@pay (A `&` H) (@subIsetr X A H))
  (measure_mono (aer_contact_is_measure fm) (@subIsetl X A H)).
rewrite -(fineK fin) -(@aer_contact_finite_value R V mu fm A) -EFinM lee_fin in bill.
rewrite -(fineK fin) -(@aer_contact_finite_value R V V0 fv A) -EFinD lee_fin in total.
have ub := @aer_contact_ball_mass R n l lp x s sp mu fm.
have hi := le_trans (ler_wpM2l (ltW bp) bill) (le_trans ub (ler_wpM2l sn bound)).
have lo := ler_wpM2r sn price.
have double : 2*fine (M (A `&` H)) <= vol*s^+n.
  rewrite -(ler_pM2l (mulr_gt0 bp ap)); nra.
rewrite -/A in total; lra.
Qed.

(** Source for [aer_excess_vacancy_cost]: blueprint ex:bottom.
    A neighbourhood with small excess volume pays for all
    balls contained in it by the same coefficient. *)
Theorem aer_excess_vacancy_cost x :
    ball x s `<=` U -> F mu (x,s) <= d -> F h (x,s) <= e ->
    (h (ball x s) <= (2*e/(B*vol))%:E * V0 (ball x s))%E.
Proof.
move=> bu bd bh.
have bp := @aer_contact_ball_constant_pos R n.
have vp := (@euclidean_unit_ball_volumeE R n).2.
have bound := ler_wpM2r ep (@aer_excess_vacancy x bu bd).
have mass := @aer_contact_ball_mass R n l lp x s sp h fh.
have val := ler_wpM2l (ltW vp)
  (le_trans mass (ler_wpM2l (exprn_ge0 n (ltW sp)) bh)).
rewrite -(@aer_contact_finite_value R V h fh (ball x s))
  -(@aer_contact_finite_value R V V0 fv (ball x s))
  -EFinM lee_fin mulrAC ler_pdivlMr //; last exact (mulr_gt0 bp vp).
nra.
Qed.
End ExcessVacancy.
