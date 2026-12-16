(** OpenAI (2026), Proposition 4.3. Replacing the periodic
    Gaussian by the truncated Euclidean kernel. *)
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
  ContactHeatKernel ContactScalar ContactRoom.
From OpenAI2026aer Require Import LocalisationWeight LocalisationImage LocalisationCost.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section NearHitImages.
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

Local Notation U := (@aer_contact_gaussian R n 1).
Local Notation Gx x s := (@aer_gaussian R V x s n).

(** Source for [aer_near_hit_images]: blueprint ct:separated,
    before eq:ct:nearhit-bank. On the central term the cut-off
    may differ from one outside the ball of radius a. Every
    other translate already lies outside this ball. *)
Theorem aer_near_hit_images (s a : R) (x y : X) (w : R) :
  0 < s -> 2*s <= l -> 0 <= a -> @aer_contact_room R n l x a ->
  cube y -> 0 <= w <= 1 -> (mdist x y < a -> w = 1) ->
  0 <= K (x-y,s)-w*Gx x s y <=
    ((s^+n)^-1*E (-((a/s)^+2/4)))*U (l^-1 *: (x-y),1).
Proof.
move=> sp ls an room cy /andP[wn w1] full.
have lp := lt_le_trans (mulr_gt0 (ltr0n R 2) sp) ls.
have eg : Gx x s y = G s (x-y).
  by rewrite /aer_gaussian aer_contact_difference_distance.
have gp := ltW (@aer_gaussian_positive R V 0 s n sp (x-y)).
rewrite eg; apply/andP; split.
- rewrite subr_ge0; apply: (le_trans _ (@aer_contact_kernel_lower R n l lp _ s sp)).
  by have := ler_wpM2r gp w1; rewrite mul1r.
pose u := x-y.
pose c := (s^+n)^-1 * E (-((a/s)^+2/4)).
have cn : 0 <= c.
  apply: mulr_ge0; last exact (ltW (real_exponential_positive laws _)).
  by rewrite invr_ge0 exprn_ge0 ?ltW.
pose f (z : lattice) := if z == 0 then w*G s u else 0.
pose g z := G 1 (l^-1 *: u + @aer_contact_lattice_vector R n 1 z).
have pf z (_ : @setT lattice z) : (0 <= (f z)%:E)%E.
  by rewrite lee_fin /f; case: ifP=> _; [exact (mulr_ge0 wn gp)|exact (lexx _)].
have pg z (_ : @setT lattice z) : (0 <= (g z)%:E)%E.
  rewrite lee_fin; exact (ltW (@aer_gaussian_positive R V 0 1 n ltr01 _)).
have pc z (hz : @setT lattice z) : (0 <= c%:E * (g z)%:E)%E.
  by apply: mule_ge0; [rewrite lee_fin|exact: pg].
have sum : nonnegative_sum setT (fun z => (f z)%:E) = (w*G s u)%:E.
  rewrite (@nonnegative_sum_single_support R [the choiceType of lattice] setT
    (fun z => (f z)%:E) 0 I (pf 0 I)); first by rewrite /f eqxx.
  by move=> z _ nz; rewrite /f (negbTE nz).
have sumg : nonnegative_sum setT (fun z => (g z)%:E) = (U (l^-1 *: u,1))%:E :=
  @aer_contact_gaussian_finite R n 1 _ 1 ltr01 ltr01.
rewrite lerBlDr [leRHS]addrC -lee_fin EFinD -sum EFinM
  -(@aer_contact_gaussian_finite R n l u s lp sp) -sumg
  -(nonnegative_sum_scale cn pg) -(nonnegative_sum_add pf pc).
apply: nonnegative_sum_mono=> z _.
rewrite -EFinM -EFinD lee_fin.
case: (ltP (d (u+v z)) a)=> far.
- have z0 : z = 0.
    apply/eqP; rewrite -[z == 0]negbK; apply/negP=> nz.
    by move: far; rewrite ltNge (@aer_contact_other_images R n l lp x a y z room cy nz).
  rewrite z0 aer_contact_lattice_zero addr0 in far *.
  rewrite /u aer_contact_difference_distance in far.
  rewrite /f eqxx (full far) mul1r lerDl.
  by have := pc 0 I; rewrite -EFinM lee_fin.
have le : G s (u+v z) <= c*g z.
  rewrite /g -(@aer_localisation_rescale R n l u z lp).
  exact (@aer_localisation_image R n l a s (u+v z) sp ls an far).
apply: (le_trans le); rewrite lerDr.
by have := pf z I; rewrite lee_fin.
Qed.
End NearHitImages.
