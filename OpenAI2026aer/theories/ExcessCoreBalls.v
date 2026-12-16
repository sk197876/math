(** OpenAI (2026), Lemma 5.1. Two bounds for bottom contacts. *)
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

From OpenAI2026aer Require Import ExcessResidual ExcessBin ExcessCore ExcessVacancy.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section ExcessCoreBalls.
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
Local Notation vol := (@euclidean_unit_ball_volume R n).
Variables mu h : measure.
Variables D H U : set X.
Local Notation V0 := (measure_restrict M (U `\` H)).
Local Notation cut A := (measure_restrict mu A).
Local Notation rem := (cut (D `\` H)).
Hypotheses (lp : 0 < l)
  (fm : @aer_contact_finite_measure R V mu)
  (mr : is_radon_measure mu) (fh : @aer_contact_finite_measure R V h)
  (fv : @aer_contact_finite_measure R V V0).
Variables a d e s C J : R.
Hypotheses (ap : 0 < a) (dp : 0 < d) (ep : 0 <= e) (sp : 0 < s)
  (price : 2*d <= B*a*vol)
  (pay : forall Z, Z `<=` D -> (a%:E * M Z <= mu Z)%E)
  (cover : @aer_contact_colour_bound R n C)
  (bd : borel_set D).
Variable T : set X.
Hypothesis test : forall x, T x ->
  F h (x,s) <= e*F mu (x,s) + 2*F (cut D) (x,s).

(** Source for [aer_excess_near_exception]: blueprint ex:bottom.
    Charge all the balls contained in the neighbourhood of H
    to the volume of the difference set. *)
Theorem aer_excess_near_exception :
    H `<=` D -> (forall x, T x -> ball x s `<=` U /\ F mu (x,s) <= d) ->
    (h T <= (C*(2*((e+2)*d)/(B*vol)*fine (V0 setT)))%:E)%E.
Proof.
move=> hd low.
have pos := mulr_ge0 (addr_ge0 ep (ler0n R 2)) (ltW dp).
have bp := @aer_contact_ball_constant_pos R n.
have vp := (@euclidean_unit_ball_volumeE R n).2.
have cn := divr_ge0 (mulr_ge0 (ler0n R 2) pos) (ltW (mulr_gt0 bp vp)).
have small Z (zh : Z `<=` H) : (a%:E * M Z <= mu Z)%E.
  exact (@pay Z (subset_trans zh hd)).
apply: (@aer_contact_good_total R n C cover h V0 (aer_contact_is_measure fh) fv
  T setT _ s cn sp)=> x tx.
have [bu up] := low x tx.
have sub := @aer_excess_average_sub R n l mu lp fm mr x s sp D bd.
have bound := le_trans (@test x tx)
  (lerD (ler_wpM2l ep up) (ler_wpM2l (ler0n R 2) (le_trans sub up))).
rewrite -mulrDl in bound.
exists s; split; first by rewrite sp lexx.
split; first exact (subsetT _).
exact (@aer_excess_vacancy_cost R n l mu h H U lp fm fh fv a d _
  s ap pos sp price small x bu up bound).
Qed.

Let decay := E (-(J^+2/4))*2^+n.
Let price1 := (e*2^+n+2*decay)/B.
Let price2 := 2*2^+n / B.

(** Source for [aer_excess_far_exception]: blueprint ex:bottom.
    At the other centres the compact part contributes only
    through the Gaussian tail. The second term counts the
    residual measure before the packing. *)
Theorem aer_excess_far_exception :
    0 < J -> mu (~` cube) = 0%E -> borel_set (D `\` H) ->
    (forall x, T x -> room x s /\ room x (J*s) /\ ball x (J*s) `<=` ~` H) ->
    (h T <= (C*(price1*(P*fine (mu setT)) +
      price2*(P*fine (rem setT))))%:E)%E.
Proof.
move=> jp null br far.
have bp := @aer_contact_ball_constant_pos R n.
have two := ler0n R 2.
have pn := exprn_ge0 n two.
have sn := exprn_ge0 n (ltW sp).
have tn : 0 <= decay := mulr_ge0 (ltW (real_exponential_positive laws _)) pn.
have cp : 0 <= price1 := divr_ge0
  (addr_ge0 (mulr_ge0 ep pn) (mulr_ge0 two tn)) (ltW bp).
have cp' : 0 <= price2 := divr_ge0 (mulr_ge0 two pn) (ltW bp).
have fr := @aer_excess_finite_cut R n mu fm mr _ br.
apply: (@aer_excess_bin R n l h mu rem C price1 price2 s lp fh fm fr
  cover cp cp' sp T)=> x tx.
have [room1 [room2 away]] := far x tx.
have rem0 := @aer_excess_residual R n l mu lp fm mr x s sp J D H
  jp room2 null bd br away.
have mul := ler_wpM2l ep (@aer_excess_average_twice R n l mu lp fm x s sp).
have sub := @aer_excess_average_twice R n l rem lp fr x s sp.
have high := le_trans (@test x tx)
  (lerD mul (ler_wpM2l two (le_trans rem0 (lerD (lexx _) sub)))).
have cost := @aer_contact_ball_mass R n l lp x s sp h fh.
split=> //; rewrite -(ler_pM2l bp).
apply: (le_trans (le_trans cost (ler_wpM2l sn high))).
rewrite le_eqVlt; apply/orP; left; apply/eqP.
rewrite /price1 /price2 /decay; by field; rewrite (gt_eqF bp).
Qed.
End ExcessCoreBalls.
