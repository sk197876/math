(** OpenAI (2026), proof of Proposition 4.3.
    Oscillation of the Gaussian on a ball. *)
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
From OpenAI2026aer Require Import GaussianRadius.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Scalar.
Variable R : realType.
Local Notation E := (@RealExponential.exponential R).
Local Notation laws := (@RealExponential.laws R).

Local Lemma difference (x y p u : R) :
    0 <= p -> x-y <= p -> x <= u -> E x-E y <= p*E u.
Proof.
move=> pp diff xu.
have pos := ltW (real_exponential_positive laws x).
have tangent := ler_wpM2r pos (real_exponential_tangent laws (y-x)).
rewrite -(real_exponential_add laws) subrK in tangent.
have price := ler_wpM2r pos diff.
have upper := ler_wpM2l pp (ltac:(by rewrite real_exponential_order) : E x <= E u).
apply: (le_trans _ upper); by nra.
Qed.

(** Source for [aer_contact_bell_oscillation]: blueprint eq:ct:q-gradient.
    The exponential tangent inequality controls both signs
    of the difference by a multiple of the bell at twice
    the scale. *)
Theorem aer_contact_bell_oscillation (u w r : R) :
    0 <= u -> 0 <= w -> 0 <= r -> r <= 1 -> `|u-w| <= r ->
    `|E (-(u^+2/2))-E (-(w^+2/2))| <=
      4*E 1*r * E (-((u/2)^+2/2)).
Proof.
move=> up wp rp r1; rewrite ler_norml=> /andP[lo hi].
have dist1 : -(u^+2/2)- -(w^+2/2) <= r*(1+u).
  have le : w <= u+r by lra.
  have cmp := lerXn2r 2 wp (le_trans wp le) le.
  by have := ler_wpM2l rp r1; nra.
have dist2 : -(w^+2/2)- -(u^+2/2) <= r*(1+u).
  by have := sqr_ge0 (u-w); have := ler_wpM2l up hi; nra.
have first : -(u^+2/2) <= 1-u^+2/4 by have := sqr_ge0 u; lra.
have second : -(w^+2/2) <= 1-u^+2/4.
  have le : u <= w+1 by lra.
  have cmp := lerXn2r 2 up (le_trans up le) le.
  by have := sqr_ge0 (w-1); nra.
have price := mulr_ge0 rp (ltac:(by lra) : 0 <= 1+u).
have shape : 1+u <= 4*E (u^+2/8).
  by have := real_exponential_tangent laws (u^+2/8);
    have := sqr_ge0 (u-1); nra.
have e := ltW (real_exponential_positive laws (1-u^+2/4)).
have step := ler_wpM2r e (ler_wpM2l rp shape).
have eq : r*(4*E (u^+2/8))*E (1-u^+2/4) =
    4*E 1*r * E (-((u/2)^+2/2)).
  rewrite [r*(4*_)]mulrA -[r*4*_*_]mulrA -(real_exponential_add laws).
  have same : u^+2/8+(1-u^+2/4) = 1+ -((u/2)^+2/2) by field.
  rewrite same (real_exponential_add laws); ring.
rewrite eq in step.
apply: (le_trans _ step); rewrite ler_norml; apply/andP; split.
- rewrite lerNl opprB; exact (difference price dist2 second).
- exact (difference price dist1 first).
Qed.
End Scalar.

Section Kernel.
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

(** Source for [aer_contact_oscillation_constant]: blueprint eq:ct:q-gradient. *)
Definition aer_contact_oscillation_constant := 4 * E 1 * 2^+n.
Local Notation C := aer_contact_oscillation_constant.

(** Source for [aer_contact_oscillation_positive]: blueprint eq:ct:q-gradient. *)
Lemma aer_contact_oscillation_positive : 0 < C.
Proof.
exact (mulr_gt0 (mulr_gt0 (ltr0n R 4) (real_exponential_positive laws 1))
  (exprn_gt0 n (ltr0n R 2))).
Qed.

(** Source for [aer_contact_gaussian_oscillation]: blueprint eq:ct:q-gradient.
    The estimate holds for displacements up to the scale. *)
Lemma aer_contact_gaussian_oscillation (u w : X) (s : R) :
    0 < s -> mdist u w <= s ->
    `|G s u - G s w| <= (C * mdist u w / s) * G (2*s) u.
Proof.
move=> sp near.
have pos : 0 <= Z * (s^+n)^-1.
  apply: mulr_ge0; first exact (real_power_nonnegative _ _).
  by rewrite invr_ge0 exprn_ge0 ?ltW.
have rp := divr_ge0 (mdist_ge0 u w) (ltW sp).
have le : mdist u w/s <= 1 by rewrite ler_pdivrMr // mul1r.
have diff := @aer_gaussian_distance_change R V 0 s sp u w.
have b := @aer_contact_bell_oscillation R (d u/s) (d w/s) (mdist u w/s)
  (divr_ge0 (mdist_ge0 (0 : X) u) (ltW sp)) (divr_ge0 (mdist_ge0 (0 : X) w) (ltW sp))
  rp le diff.
rewrite /aer_gaussian -mulrBr normrM (ger0_norm pos).
apply: (le_trans (ler_wpM2l pos b)).
have eq : d u/(2*s) = d u/s/2 by field; rewrite gt_eqF.
have scale (A B p q v z d : R) : 0 < q ->
    A * p * (B*(v*d)*z) = B*q*v*d * (A*(q^-1 * p)*z).
  by move=> qp; field; rewrite (gt_eqF qp).
rewrite eq /C [(2*s)^+n]exprMn invfM.
rewrite le_eqVlt; apply/orP; left; apply/eqP.
exact (scale _ _ _ _ _ _ _ (exprn_gt0 n (ltr0n R 2))).
Qed.

Hypothesis lp : 0 < l.
Local Lemma sum (u w y : X) (s t c : R) :
    0 < s -> 0 < t -> 0 <= c ->
    (forall z, G s (u+v z) <= G s (w+v z) + c * G t (y+v z)) ->
    K (u,s) <= K (w,s) + c*K (y,t).
Proof.
move=> sp tp cp le.
have pg z (_ : @setT lattice z) : (0 <= (G t (y+v z))%:E)%E.
  rewrite lee_fin; exact (ltW (@aer_gaussian_positive R V 0 t n tp _)).
have pf z (_ : @setT lattice z) : (0 <= (G s (w+v z))%:E)%E.
  rewrite lee_fin; exact (ltW (@aer_gaussian_positive R V 0 s n sp _)).
have pc z (hz : @setT lattice z) : (0 <= c%:E*(G t (y+v z))%:E)%E.
  exact (mule_ge0 (ltac:(by rewrite lee_fin) : (0 <= c%:E)%E) (pg z hz)).
rewrite -lee_fin EFinD EFinM -(@aer_contact_gaussian_finite R n l u s lp sp)
  -(@aer_contact_gaussian_finite R n l w s lp sp)
  -(@aer_contact_gaussian_finite R n l y t lp tp) /aer_contact_gaussian_sum /=
  -(nonnegative_sum_scale cp pg) -(nonnegative_sum_add pf pc).
apply: nonnegative_sum_mono=> z _.
by rewrite -EFinM -EFinD lee_fin; exact: le.
Qed.

(** Source for [aer_contact_kernel_oscillation]: blueprint
    eq:ct:q-gradient. The same displacement occurs in every
    lattice translate. *)
Theorem aer_contact_kernel_oscillation (u w : X) (s : R) :
    0 < s -> mdist u w <= s ->
    `|K (u,s) - K (w,s)| <= (C * mdist u w / s) * K (u,2*s).
Proof.
move=> sp near.
have tp := mulr_gt0 (ltr0n R 2) sp.
have cp : 0 <= C*mdist u w/s :=
  divr_ge0 (mulr_ge0 (ltW aer_contact_oscillation_positive) (mdist_ge0 _ _))
    (ltW sp).
have both z : `|G s (u+v z) - G s (w+v z)| <=
    (C*mdist u w/s) * G (2*s) (u+v z).
  have eq : mdist (u+v z) (w+v z) = mdist u w.
    by rewrite !inner_metric_distanceE opprD addrACA subrr addr0.
  have step := @aer_contact_gaussian_oscillation (u+v z) (w+v z) s sp
    (ltac:(by rewrite eq)).
  by rewrite eq in step.
rewrite ler_norml; apply/andP; split.
- rewrite lerNl opprB lerBlDl.
  apply: (@sum w u u _ _ _ sp tp cp)=> z.
  by have := both z; rewrite ler_norml=> /andP[lo hi]; lra.
- rewrite lerBlDl.
  apply: (@sum u w u _ _ _ sp tp cp)=> z.
  by have := both z; rewrite ler_norml=> /andP[lo hi]; lra.
Qed.
End Kernel.
