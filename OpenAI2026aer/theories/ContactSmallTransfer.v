(** OpenAI (2026), proof of Proposition 4.3.
    Normalisation of the signed estimate at a small node. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology ring lra.
From Federer Require Import MeasureUP MeasureBasic RadonMeasureUP MeasureIntegralUP
  SummableRealFunctionUP FiniteSignedRealIntegral MeasureIntegralUniqueness
  RadonCompactScalarIntegral CompactSupportFunctionUP.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric
  InnerNorm InnerNormInequalities RealNormUP NormMetric InnerNormTopologyAdapters
  NormClassZeroTopology NormDifferentialUP NormClassOneUP NormRegularity
  HilbertFormCompactness MetricClosedBalls EuclideanClosedBallCompact CoveringFamilyUP
  MeasureScaleIntegral MeasureRestriction MeasurePushforward RestrictedIntegralIdentity
  RadonBorelRegularity BorelRegularMeasureUP TopologicalBorel
  NormCoordinateSystemUP TensorUP Hom MeasureSubsetIntegral RealMetricBackground
  RealSubsetIntegralGraph.
From OpenAI2026aer Require Import BaseDilation DilationBall CoordinateGradient MassVariation
  VariationOpen ScalarSelection ScalarScale RealIntegrals CompactCoordinates.
From OpenAI2026aer Require Import TotalVariation VariationTest.

From Federer Require Import NormMetricScaleContinuity.
From OpenAI2026aer Require Import InwardSignedWeight SeparationDilation ContactCombination.

From Allard Require Import AllardRadonMeasures AllardWeakTopology.

From OpenAI2026aer Require Import SeparationActionTransfer.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SmallTransfer.
Variables (R : realType) (n m : nat).
Local Notation hA := (@euclidean_inner_productP R m).
Local Notation Y := (inner_metric_space hA).
Local Notation T := (R_n R m).
Local Notation N := (inner_norm hA).
Local Notation GT := (inner_norm_real_norm hA).
Local Notation E := (R_n R n).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation B := (@metric_open_ball R Y).
Local Notation C := (@metric_closed_ball R Y).
Variables (a : T) (s : R).
Hypothesis sp : 0 < s.
Local Notation F := (aer_base_dilation a s).
Local Notation G := (aer_base_inverse a s).
Local Notation measure := (set Y -> \bar R).
Local Notation value := (@radon_value R Y).
Local Notation push u := (measure_pushforward (G : Y -> Y) u).
Local Notation act := (@aer_contact_combination R [the metricType R of Y]).
Local Notation vol := (s^+m).
Local Notation c0 := (vol^-1).
Local Notation total := (@aer_contact_total R Y).

(** Source for [aer_contact_small_normalise]: blueprint
    eq:ct:child-parameter. Division by the physical volume
    gives the same coefficient for both terms of the budget. *)
Lemma aer_contact_small_normalise (u : \bar R) (r D g e d I L : R) :
    0 < r -> 0 <= D -> g <= e -> (0 <= u)%E ->
    (c0%:E * u <= (D*r^+m*g)%:E)%E ->
    ((u <= (D*(s*r)^+m*e)%:E)%E -> I <= L*(fine u+d*(s*r)^+m)) ->
    c0*I <= L*(fine (c0%:E * u)%E+d*r^+m).
Proof.
move=> rp dn ge nn cap step.
have vp := exprn_gt0 m sp.
have vp0 : (0 <= vol%:E)%E by rewrite lee_fin (ltW vp).
have low := lee_wpmul2l vp0 cap.
rewrite muleA -EFinM mulfV ?gt_eqF // mul1e -EFinM in low.
have bound : (u <= (D*(s*r)^+m*e)%:E)%E.
  apply: (le_trans low); rewrite lee_fin exprMn.
  have eqn : vol*(D*r^+m*g) = D*(vol*r^+m)*g by ring.
  rewrite eqn; apply: ler_wpM2l=> //.
  exact (mulr_ge0 dn (mulr_ge0 (ltW vp) (ltW (exprn_gt0 m rp)))).
have fin : u \is a fin_num by rewrite ge0_fin_numE //; exact (le_lt_trans bound (ltry _)).
have cn : 0 <= c0 by rewrite invr_ge0 (ltW vp).
apply: (le_trans (ler_wpM2l cn (step bound))).
rewrite -(fineK fin) -EFinM /= exprMn mulrCA mulrDr.
by rewrite [c0*(d*_)]mulrCA [c0*(_*_)]mulrA mulVf ?gt_eqF // mul1r.
Qed.

Variables (rho sigma M H P Q D : measure) (q K c : R).
Hypotheses (tv : forall B0, sigma B0 = rho (F @` B0))
  (mr : is_measure rho)
  (mm : is_measure M) (rm : is_radon_measure M)
  (mh : is_measure H) (rh : is_radon_measure H)
  (mp : is_measure P) (pr : is_radon_measure P)
  (mq : is_measure Q) (rq : is_radon_measure Q)
  (md : is_measure D) (rd : is_radon_measure D).
Local Notation cur := (total rho P Q).
Local Notation norm := (total sigma (push P) (push Q)).
Local Notation test := (@aer_inward_signed_weight R Y).
Local Notation I := (act M H P Q D q K c).
Local Notation I0 := (act (push M) (push H) (push P) (push Q) (push D) q K c).

(** Source for [aer_contact_small_transfer]: blueprint
    eq:ct:node-conclusion and eq:ct:group-budget-sum. The
    prescribed list is unchanged in the height coordinates.
    Only the base measures and the test change variables. *)
Theorem aer_contact_small_transfer (x : Y) (r D0 g e d L : R) :
    0 < r -> 0 <= D0 -> g <= e ->
    (c0%:E * norm (C x (4*r)%R) <= (D0*r^+m*g)%:E)%E ->
    ((cur (C (F x) (4*(s*r))%R) <= (D0*(s*r)^+m*e)%:E)%E ->
      forall w, test (F x) (s*r) w ->
        I w <= L*(fine (cur (C (F x) (4*(s*r))))+d*(s*r)^+m)) ->
    forall w, test x r w ->
      c0*I0 w <= L*(fine (c0%:E * norm (C x (4*r)%R))%E+d*r^+m).
Proof.
move=> rp dn ge cap step w wt.
have eqn : norm (C x (4*r)) = cur (C (F x) (4*(s*r))).
  have pre (B0 : set Y) : G @^-1` B0 = F @` B0.
    apply/seteqP; split.
    - move=> y by0; exists (G y)=> //; exact (aer_base_inverseK a sp y).
    by move=> _ [y by0 <-]; rewrite /preimage /= (aer_base_dilationK a sp).
  by rewrite /aer_contact_total tv /measure_pushforward pre
    [4*(s*r)]mulrCA (@aer_separation_dilation_closed R m a s sp).
rewrite eqn in cap *.
rewrite (@aer_separation_action_transfer R m a s sp x r w rp wt
  M H P Q D q K c mm rm mh rh mp pr mq rq md rd).
apply: (aer_contact_small_normalise rp dn ge
  (measure_nonnegative (aer_contact_total_measure mr mp mq) _) cap)=> low.
exact (step low _ (@aer_separation_dilation_weight R m a s sp x r w wt)).
Qed.
End SmallTransfer.
