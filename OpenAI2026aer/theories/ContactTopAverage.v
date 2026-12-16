(** OpenAI (2026), proof of Proposition 4.3.
    Top tests and the energy error at the top scale. *)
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
  ContactUniform ContactTopDensity ContactParameters SeparationEnvelope.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section TopAverage.
Variable R : realType.
Variable n : nat.
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Local Notation F l := (@aer_contact_average R n (@aer_contact_gaussian R n l)).
Local Notation pow := (@real_power R).
Local Notation env := (@aer_separation_envelope R).

(** Source for [aer_contact_top_average]: blueprint eq:ct:contact-envelope
    and the upper bound after eq:ct:nearhit-surplus. The first
    conclusion leaves room above a test which reaches one.
    The second covers the doubled scale above the top mesh test.
    The last conclusion applies to the signed multiplicity
    error by domination by the node measure. *)
Theorem aer_contact_top_average (C : R) : 0 < C ->
    exists B : R, 0 < B /\
    forall (J N T r l : R) (i : nat) (tau : set X -> \bar R),
      let rho := r/pow T (4*N) in
      1 <= N -> 4 <= T -> 4*N*n%:R+1 <= J -> 0 < r -> 2*rho <= l ->
      B*16^+n < T -> @aer_contact_finite_measure R V tau ->
      fine (tau setT) <= C*r^+n * env J T i r ->
      (forall s, rho/16 <= s <= 2*rho -> forall x,
        F l tau (x,s) < env J T i.+1 s) /\
      (forall s, s <= rho -> rho < 2*s -> forall x,
        F l tau (x,2*s) <= 2*env J T i.+1 (2*s)) /\
      forall v, 0 < v <= rho -> forall x m, m <= F l tau (x,rho) ->
        rho^+2 * m <= B/T * (v^+2 * env J T i.+1 v).
Proof.
move=> cp.
have [M [mp bound]] := @aer_contact_uniform_average R n.
exists (M*C); split; first exact (mulr_gt0 mp cp).
move=> J N T r l i tau rho n1 t4 growth rp pl small ft mass.
have t1 : 1 <= T by lra.
have tp := lt_le_trans ltr01 t1.
have den := real_power_strictly_positive (4*N) tp.
have pos : 0 < rho := divr_gt0 rp den.
have high : 2*rho <= r.
  rewrite /rho mulrA ler_pdivrMr // [r*_]mulrC.
  apply: (ler_wpM2r (ltW rp)).
  apply: (le_trans (y := T)); first by lra.
  rewrite -[leLHS](real_power_one_exponent (ltW tp)).
  by apply: (aer_contact_power_le t1); lra.
have estimate s p (sp : 0 < s) (sr : s <= 2*rho) (ratio : rho <= p*s) x :
    F l tau (x,s) <= M*C * p^+n/T * env J T i.+1 s.
  have ip : 0 <= (s^+n)^-1 by rewrite invr_ge0 exprn_ge0 ?ltW.
  have first := bound l s tau x sp (le_trans sr pl) ft.
  apply: (le_trans first).
  apply: (le_trans (ler_wpM2l (mulr_ge0 ip (ltW mp)) mass)).
  exact (@aer_contact_top_density R J T t1 n N growth M C r s p i
    (ltW mp) (ltW cp) sp (le_trans sr high) ratio).
have top s : rho/16 <= s <= 2*rho -> forall x,
    F l tau (x,s) < env J T i.+1 s.
  move=> /andP[lo hi] x.
  have sp := lt_le_trans (divr_gt0 pos (ltr0n R 16)) lo.
  have ratio : rho <= 16*s by rewrite ler_pdivrMr ?ltr0n // mulrC in lo.
  apply: (le_lt_trans (estimate s 16 sp hi ratio x)).
  rewrite -[ltRHS]mul1r (ltr_pM2r (@aer_contact_envelope_positive R J T _ _)).
  by rewrite ltr_pdivrMr // mul1r.
split; first exact top.
split.
- move=> s low up x.
  have range : rho/16 <= 2*s <= 2*rho by apply/andP; split; lra.
  have le := top _ range x.
  by have := @aer_contact_envelope_positive R J T i.+1 (2*s); lra.
move=> v /andP[vp vr] x m le.
have ge : rho <= 2*rho by lra.
have one : rho <= 1*rho by rewrite mul1r.
have sum := estimate rho 1 pos ge one x.
rewrite expr1n mulr1 in sum.
have price := divr_ge0 (mulr_ge0 (ltW mp) (ltW cp)) (ltW tp).
have last := @aer_contact_energy_antitone R J T t1 i.+1 v rho vp vr.
apply: (le_trans (ler_wpM2l (sqr_ge0 rho) (le_trans le sum))).
by rewrite mulrCA; exact (ler_wpM2l price last).
Qed.
End TopAverage.
