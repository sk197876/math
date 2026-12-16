(** OpenAI (2026), proof of Proposition 4.3.
    Separate the central term of the periodised Gaussian
    from the other translates. *)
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

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Room.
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
Local Notation cube := (@aer_contact_cube R n l).

(** Source for [aer_contact_room]: blueprint eq:ct:bad-total.
    The whole closed ball lies in the interior of the
    fundamental cube. *)
Definition aer_contact_room x r :=
  forall y, ball x r y -> forall i, 0 < y i < l.

(** Source for [aer_contact_difference_distance]: blueprint
    eq:ct:bad-tail. The distance in the covering space
    is computed before taking the lattice sum. *)
Lemma aer_contact_difference_distance x y : d (x-y) = mdist x y.
Proof. by rewrite !inner_metric_distanceE sub0r inner_normN. Qed.

(** Source for [aer_contact_lattice_zero]: blueprint
    ct:new-conventions. The term indexed by zero is the
    original Euclidean Gaussian. *)
Lemma aer_contact_lattice_zero : v 0 = 0.
Proof. by apply/ffunP=> i; rewrite /v !ffunE mulr0z mul0r. Qed.

(** Source for [aer_contact_room_cell]: blueprint eq:ct:bad-total. *)
Lemma aer_contact_room_cell x r :
    aer_contact_room x r -> ball x r `<=` @aer_contact_cell R n l.
Proof.
move=> room y byx i; have /andP[lo hi] := room y byx i.
by rewrite (ltW lo) hi.
Qed.

Hypothesis lp : 0 < l.

(** Source for [aer_contact_other_images]: blueprint eq:ct:bad-tail.
    A nonzero translate of a point in the closed cube is
    outside any ball lying in its interior. *)
Lemma aer_contact_other_images x r y z :
    aer_contact_room x r -> cube y -> z != 0 ->
    r <= d (x-y+v z).
Proof.
move=> room cy nz.
rewrite leNgt; apply/negP=> lt; move: nz; apply/negP; rewrite negbK; apply/eqP.
have close : ball x r (y-v z).
  by rewrite /metric_closed_ball /= -aer_contact_difference_distance
    opprB addrA addrAC; exact (ltW lt).
apply/ffunP=> i; have inside := room _ close i.
rewrite /v !ffunE in inside.
have /andP[lo hi] := inside; have /andP[yp yl] := cy i.
rewrite ffunE; apply/eqP; rewrite eq_le -!ltzD1.
apply/andP; split.
- rewrite -(ltr_int R) intrD mulr0z mulr1z add0r.
  by rewrite -(ltr_pM2r lp) mul1r; lra.
- rewrite -(ltr_int R) intrD mulr0z mulr1z.
  by rewrite -(ltr_pM2r lp) mulrDl mul0r mul1r; lra.
Qed.

(** Source for [aer_contact_kernel_lower]: blueprint eq:ct:bad-tail.
    Keep the central term of the lattice sum. *)
Lemma aer_contact_kernel_lower (u : X) s : 0 < s -> G s u <= K (u,s).
Proof.
move=> sp.
rewrite -lee_fin -(@aer_contact_gaussian_finite R n l u s lp sp).
have h := @nonnegative_sum_term R [the choiceType of lattice] setT
  (fun z => (G s (u+v z))%:E) 0 I.
by rewrite aer_contact_lattice_zero addr0 in h.
Qed.

(** Source for [aer_contact_kernel_comparison]: blueprint
    eq:ct:bad-tail. The estimate for the central term allows
    one additional nonnegative summand. *)
Lemma aer_contact_kernel_comparison (u w : X) (s t b c : R) :
    0 < s -> 0 < t -> 0 <= b -> 0 <= c ->
    (forall z, G s (u+v z) <=
      (if z == 0 then b else 0) + c * G t (w+v z)) ->
    K (u,s) <= b + c*K (w,t).
Proof.
move=> sp tp bp cp le.
pose f (z : lattice) := if z == 0 then b else 0.
pose g z := G t (w+v z).
have pf z (_ : @setT lattice z) : (0 <= (f z)%:E)%E.
  by rewrite lee_fin /f; case: ifP=> //; exact: lexx.
have pg z (_ : @setT lattice z) : (0 <= (g z)%:E)%E.
  rewrite lee_fin; exact (ltW (@aer_gaussian_positive R V 0 t n tp _)).
have pc z (hz : @setT lattice z) : (0 <= c%:E*(g z)%:E)%E.
  apply: mule_ge0; first by rewrite lee_fin.
  exact: pg.
have sum : nonnegative_sum setT (fun z => (f z)%:E) = b%:E.
  rewrite (@nonnegative_sum_single_support R [the choiceType of lattice] setT
    (fun z => (f z)%:E) 0 I (pf 0 I)); first by rewrite /f eqxx.
  by move=> z _ nz; rewrite /f (negbTE nz).
have sumg : nonnegative_sum setT (fun z => (g z)%:E) = (K (w,t))%:E :=
  @aer_contact_gaussian_finite R n l w t lp tp.
rewrite -lee_fin EFinD EFinM -(@aer_contact_gaussian_finite R n l u s lp sp)
  -sum -sumg -(nonnegative_sum_scale cp pg) -(nonnegative_sum_add pf pc).
apply: nonnegative_sum_mono=> z _.
by rewrite -EFinM -EFinD lee_fin; exact: le.
Qed.
End Room.
