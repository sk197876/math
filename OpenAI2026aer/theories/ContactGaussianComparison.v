(** OpenAI (2026), proof of Proposition 4.3.
    Gaussian comparisons at different scales and centres. *)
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
From OpenAI2026aer Require Import ContactRoom.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Comparison.
Variable R : realType.
Variable n : nat.
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Local Notation G s := (@aer_gaussian R V 0 s n).
Local Notation d u := (mdist (0 : X) u).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation Z := (@real_power R (2*pi) (-(n%:R/2))).
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).
Local Notation lattice := {ffun 'I_n -> int}.
Local Notation ball := (@metric_closed_ball R V).
Variable l : R.
Local Notation v := (@aer_contact_lattice_vector R n l).
Local Notation K := (@aer_contact_gaussian R n l).
Hypothesis lp : 0 < l.

(** Source for [aer_contact_gaussian_comparison]: blueprint
    eq:ct:contact-envelope and eq:ct:bad-tail. Scale out
    the two Gaussian normalising factors. *)
Lemma aer_contact_gaussian_comparison (u w : X) (s t e : R) :
    0 < s -> 0 < t ->
    (d w/t)^+2 <= (d u/s)^+2 + 2*e ->
    G s u <= (E e * (t/s)^+n) * G t w.
Proof.
move=> sp tp diff.
have pos : 0 <= Z * (s^+n)^-1.
  apply: mulr_ge0; first exact (real_power_nonnegative _ _).
  by rewrite invr_ge0 exprn_ge0 ?ltW.
have cmp : E (-((d u/s)^+2/2)) <= E e * E (-((d w/t)^+2/2)).
  by rewrite -(real_exponential_add laws) real_exponential_order; lra.
rewrite /aer_gaussian; apply: (le_trans (ler_wpM2l pos cmp)).
have scale (x y z p q : R) : 0 < q ->
    x * p*(y*z) = y*(q * p)*(x*q^-1*z).
  by move=> qp; field; rewrite (gt_eqF qp).
rewrite [(t/s)^+n]exprMn [(s^-1)^+n]exprVn.
rewrite le_eqVlt; apply/orP; left; apply/eqP.
exact (scale _ _ _ _ _ (exprn_gt0 n tp)).
Qed.

(** Source for [aer_contact_kernel_dilate]: blueprint
    eq:ct:contact-envelope. At a fixed centre the price
    of increasing the scale is the volume ratio. *)
Theorem aer_contact_kernel_dilate (u : X) (s t : R) :
    0 < s -> s <= t -> K (u,s) <= (t/s)^+n * K (u,t).
Proof.
move=> sp st; have tp := lt_le_trans sp st.
have pos := exprn_ge0 n (divr_ge0 (ltW tp) (ltW sp)).
rewrite -[leRHS]add0r.
apply: (@aer_contact_kernel_comparison R n l lp u u s t 0 _ sp tp (lexx _) pos).
move=> z; rewrite if_same add0r.
have up := mdist_ge0 (0 : X) (u+v z).
have le : d (u+v z)/t <= d (u+v z)/s.
  by rewrite ler_pdivrMr // mulrAC ler_pdivlMr //; exact (ler_wpM2l up st).
have diff := lerXn2r 2 (divr_ge0 up (ltW tp)) (divr_ge0 up (ltW sp)) le.
have h := @aer_contact_gaussian_comparison (u+v z) (u+v z) s t 0 sp tp
  (ltac:(by rewrite mulr0 addr0)).
by rewrite (real_exponential_zero laws) mul1r in h.
Qed.

(** Source for [aer_contact_kernel_move]: blueprint eq:ct:bad-total.
    Compare with a broader Gaussian after moving the
    centre by at most one scale. *)
Theorem aer_contact_kernel_move (u w : X) (s t : R) :
    0 < s -> 2*s <= t -> mdist u w <= s ->
    K (u,s) <= (E 1 * (t/s)^+n)*K (w,t).
Proof.
move=> sp st near.
have tp : 0 < t by lra.
have pos := mulr_ge0 (ltW (real_exponential_positive laws 1))
  (exprn_ge0 n (divr_ge0 (ltW tp) (ltW sp))).
rewrite -[leRHS]add0r.
apply: (@aer_contact_kernel_comparison R n l lp u w s t 0 _ sp tp (lexx _) pos).
move=> z; rewrite if_same add0r.
apply: (@aer_contact_gaussian_comparison _ _ _ _ _ sp tp).
have dist : mdist (u+v z) (w+v z) <= s.
  by rewrite inner_metric_distanceE opprD addrACA subrr addr0
    -inner_metric_distanceE.
have le := le_trans (metric_triangle (0 : X) (u+v z) (w+v z))
  (lerD (lexx _) dist).
have wp := mdist_ge0 (0 : X) (w+v z).
have up := mdist_ge0 (0 : X) (u+v z).
have we := divr_ge0 wp (ltW tp).
have ue := divr_ge0 up (ltW sp).
have slope : 2*(d (w+v z)/t) <= d (u+v z)/s + 1.
  rewrite mulrA ler_pdivrMr //.
  have pos' : 0 <= d (u+v z)/s+1 by lra.
  apply: (le_trans _ (ler_wpM2l pos' st)).
  have eq : (d (u+v z)/s+1)*(2*s) = 2*(d (u+v z)+s).
    by field; rewrite gt_eqF.
  rewrite eq; exact (ler_wpM2l (ler0n R 2) le).
have sq := lerXn2r 2 (ltac:(by lra) : 0 <= 2*(d (w+v z)/t))
  (ltac:(by lra) : 0 <= d (u+v z)/s+1) slope.
by have := sqr_ge0 (d (u+v z)/s-1); nra.
Qed.

(** Source for [aer_contact_kernel_far]: blueprint eq:ct:bad-tail.
    The exponential decay remains after replacing the
    Gaussian by the one at twice the scale. *)
Theorem aer_contact_kernel_far (u : X) (s J b : R) :
    0 < s -> 0 <= J -> 0 <= b ->
    (forall z, d (u+v z) < J*s -> z = 0 /\ G s (u+v z) <= b) ->
    K (u,s) <= b + (E (-(J^+2/4))*2^+n)*K (u,2*s).
Proof.
move=> sp jp bp small.
have tp : 0 < 2*s by lra.
have cp := mulr_ge0 (ltW (real_exponential_positive laws (-(J^+2/4))))
  (exprn_ge0 n (ler0n R 2)).
apply: (@aer_contact_kernel_comparison R n l lp u u s (2*s) b _ sp tp bp cp).
move=> z; case: (ltP (d (u+v z)) (J*s))=> dist.
- have [eq le] := small z dist.
  rewrite eq eqxx; rewrite eq in le.
  apply: (le_trans le); rewrite lerDl.
  exact (mulr_ge0 cp (ltW (@aer_gaussian_positive R V 0 _ n tp _))).
have le : J <= d (u+v z)/s by rewrite ler_pdivlMr.
have sq := lerXn2r 2 jp (le_trans jp le) le.
have diff : (d (u+v z)/(2*s))^+2 <=
    (d (u+v z)/s)^+2+2*(-(J^+2/4)).
  rewrite invfM mulrAC; by nra.
have bound := @aer_contact_gaussian_comparison _ _ _ _ _ sp tp diff.
have eq : 2*s/s = 2 by rewrite -mulrA mulfV ?gt_eqF // mulr1.
rewrite eq in bound.
apply: (le_trans bound); rewrite lerDr; by case: ifP=> //; exact: lexx.
Qed.
End Comparison.
