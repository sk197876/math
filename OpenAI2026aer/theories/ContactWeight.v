(** OpenAI (2026), proof of Proposition 4.3.
    A continuous periodic extension of the node weight. *)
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
From Federer Require Import NormMetricScaleContinuity EuclideanCoordinateMetric.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.
Import numFieldTopology.Exports numFieldNormedType.Exports.

Section Weight.
Variable R : realType.
Variable n : nat.
Local Notation line := (real_line_metric R).
Local Notation hB := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space hB).
Local Notation V := [the metricType R of X].
Local Notation lattice := {ffun 'I_n -> int}.
Local Notation d u := (mdist (0 : X) u).
Variables l r : R.
Local Notation v := (@aer_contact_lattice_vector R n l).
Local Notation idx := (@aer_contact_index R n l).
Local Notation red := (@aer_contact_reduce R n l).
Local Notation cube := (@aer_contact_cube R n l).
Local Notation room := (@aer_contact_room R n l).

(** Source for [aer_contact_midpoint]: blueprint ct:new-conventions.
    Choose coordinates with this point at the centre of
    the node. *)
Definition aer_contact_midpoint : X := [ffun _ => l/2].

(** Source for [aer_contact_midpoint_room]: blueprint eq:ct:stopping-q.
    A period greater than eight times the radius suffices
    to contain the closed fourfold enlargement strictly
    inside one cube. *)
Lemma aer_contact_midpoint_room :
    8*r < l -> room aer_contact_midpoint (4*r).
Proof.
move=> size y near i.
have le := le_trans (@euclidean_coordinate_nonexpanding R n i
  aer_contact_midpoint y) near.
by rewrite real_line_metric_distanceE /aer_contact_midpoint ffunE ler_norml in le;
  move/andP: le=> [lo hi]; apply/andP; split; lra.
Qed.

(** Source for [aer_contact_room_subset]: blueprint eq:ct:bad-total.
    Passing to a subball preserves the room in the cube. *)
Lemma aer_contact_room_subset (c x : X) (a b : R) :
    room c a -> mdist c x + b <= a -> room x b.
Proof.
move=> big price y near; apply: big.
exact (le_trans (metric_triangle c x y) (le_trans (lerD (lexx _) near) price)).
Qed.

Variable c : X.
Variable w : X -> line.
Hypothesis rp : 0 < r.
Hypothesis size : 8*r < l.
Hypothesis space : room c (4*r).
Hypothesis range : forall x, 0 <= w x <= 1.
Hypothesis lip : forall x y, `|w y-w x| <= mdist x y / r.
Hypothesis off : forall x, r < mdist c x -> w x = 0.
Let lp : 0 < l := lt_trans (mulr_gt0 (ltr0n R 8) rp) size.

Local Lemma translates (x y : X) (z t : lattice) :
    mdist (x+v z) (y+v t) = d (x-y+v (z-t)).
Proof.
have sub : v (z-t) = v z-v t.
  by apply/ffunP=> i; rewrite /v !ffunE intrB mulrBl.
by rewrite sub !inner_metric_distanceE sub0r inner_normN opprD addrACA.
Qed.

Local Lemma gap (x y : X) (z t : lattice) :
    cube y -> z != t -> w x != 0 -> r <= mdist (x+v z) (y+v t).
Proof.
move=> cy ne nz.
have inside : mdist c x <= r.
  rewrite leNgt; apply/negP=> gt; by rewrite (@off x gt) eqxx in nz.
have sub : room x r.
  apply: (@aer_contact_room_subset c x _ _ space); by move: rp; lra.
rewrite translates; apply: (@aer_contact_other_images R n l lp x r y _ sub cy).
by rewrite subr_eq0.
Qed.

(** Source for [aer_contact_weight_translate]: blueprint eq:ct:stopping-q.
    For equal cell indices use the original estimate. For
    distinct indices a point with nonzero weight has distance
    at least r from every translate in the other cell. *)
Lemma aer_contact_weight_translate (x y : X) (z t : lattice) :
    cube x -> cube y ->
    `|w y-w x| <= mdist (x+v z) (y+v t) / r.
Proof.
move=> cx cy; case: (eqVneq z t)=> eq.
- rewrite eq translates subrr (@aer_contact_lattice_zero R n l) addr0
    aer_contact_difference_distance; exact (@lip x y).
have width : `|w y-w x| <= 1.
  have /andP[a b] := range x; have /andP[h k] := range y.
  by rewrite ler_norml; apply/andP; split; lra.
case: (eqVneq (w x) 0)=> wx.
- case: (eqVneq (w y) 0)=> wy.
  + by rewrite wx wy subrr normr0 divr_ge0 ?mdist_ge0 ?ltW.
  apply: (le_trans width); rewrite ler_pdivlMr // mul1r metric_sym.
  apply: (@gap y x t z cx _ wy); by rewrite eq_sym.
apply: (le_trans width); rewrite ler_pdivlMr // mul1r.
exact (@gap x y z t cy eq wx).
Qed.

(** Source for [aer_contact_periodic_weight]: blueprint eq:ct:stopping-q.
    Reduction to the half-open cell determines a value on
    every face of every closed cell. *)
Definition aer_contact_periodic_weight (x : X) : line := w (red x).
Local Notation W := aer_contact_periodic_weight.

Local Lemma member x : cube (red x).
Proof.
exact (@aer_contact_cell_sub R n l _ (@aer_contact_reduction R n l lp x)).
Qed.

(** Source for [aer_contact_weight_value]: blueprint eq:ct:stopping-q.
    The value at any translated representative agrees with
    the original value on the closed cube. *)
Lemma aer_contact_weight_value (x : X) (z : lattice) :
    cube x -> W (x+v z) = w x.
Proof.
move=> cx.
have h := @aer_contact_weight_translate x (red (x+v z)) z (idx (x+v z))
  cx (member _).
by rewrite /red subrK mdistxx mul0r normr_le0 subr_eq0 in h; apply/eqP.
Qed.

(** Source for [aer_contact_weight_periodic]: blueprint eq:ct:stopping-q. *)
Lemma aer_contact_weight_periodic (x : X) (z : lattice) :
    W (x+v z) = W x.
Proof.
have add : v (idx x+z) = v (idx x)+v z.
  by apply/ffunP=> i; rewrite /v !ffunE intrD mulrDl.
have h := @aer_contact_weight_value (red x) (idx x+z) (member x).
by rewrite add /red addrA subrK in h.
Qed.

(** Source for [aer_contact_weight_lipschitz]: blueprint eq:ct:stopping-q. *)
Lemma aer_contact_weight_lipschitz x y :
    `|W y-W x| <= mdist x y / r.
Proof.
have h := @aer_contact_weight_translate (red x) (red y) (idx x) (idx y)
  (member x) (member y).
by rewrite /red !subrK in h.
Qed.

(** Source for [aer_contact_weight_extension]: blueprint eq:ct:stopping-q.
    The extension is continuous and periodic and has the
    original Lipschitz bound and range. *)
Theorem aer_contact_weight_extension :
    exists u : X -> line, continuous u /\
      (forall x, cube x -> u x = w x) /\
      (forall x, 0 <= u x <= 1) /\
      (forall x z, u (x+v z) = u x) /\
      forall x y, `|u y-u x| <= mdist x y / r.
Proof.
exists W; split.
- have ip : 0 <= r^-1 by rewrite invr_ge0 ltW.
  apply: (@metric_fixed_lipschitz_continuous R V line W _ ip)=> x y.
  by rewrite real_line_metric_distanceE distrC mulrC;
    exact (@aer_contact_weight_lipschitz x y).
split.
- move=> x cx; have h := @aer_contact_weight_value x 0 cx.
  by rewrite (@aer_contact_lattice_zero R n l) addr0 in h.
split; first by move=> x; exact (range (red x)).
split; first exact aer_contact_weight_periodic.
exact aer_contact_weight_lipschitz.
Qed.
End Weight.
