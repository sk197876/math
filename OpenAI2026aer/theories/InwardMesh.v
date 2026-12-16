(** OpenAI (2026), Lemma 8.1. The cell radius and comparison of the weights. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets cardinality functions reals constructive_ereal ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities InnerNormDifferential
  MetricClosedBalls FiniteSeparatedMetricNetUP EuclideanClosedBallCompact EuclideanUniformBallPacking
  CharacteristicFunctionUP CharacteristicFunctionSealed.
From OpenAI2026aer Require Import RadialKernel RadialWeights InwardCollarDepth.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope card_scope.
Local Open Scope ring_scope.

Section InwardMesh.
Variables (R : realType) (m : nat).
Local Notation V := (R_n R m).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation B := (@euclidean_inner_product R m).
Local Notation N := (inner_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation depth := (@aer_inward_depth R).
Variables (r h L : R).


(** Source for [aer_inward_interior]: blueprint in:collar.
    The bulk weight vanishes outside this ball. *)
Definition aer_inward_interior := r-h^+2*r.

(** Source for [aer_inward_mesh]: blueprint eq:in:localscalar.
    Choose the constant after the enlargement factor L. *)
Definition aer_inward_mesh := h^+2*r/(4*L).

Local Notation l := aer_inward_mesh.
Local Notation t := aer_inward_interior.
Local Notation D x := (depth r (N x^+2)).
Hypotheses (rp : 0 < r) (hp : 0 < h) (small : 8*h <= 1) (large : 1 <= L).

(** Source for [aer_inward_mesh_size]: blueprint eq:in:localscalar.
    Retain three quarters of the room to the outer sphere
    on each enlargement. *)
Lemma aer_inward_mesh_size :
  [ /\ 0 < l <= r, r/2 <= t <= r, 4*(L* l) = h^+2*r & l <= h^+2*r ].
Proof.
have pos := mulr_gt0 (exprn_gt0 2 hp) rp.
have tiny : h^+2 <= 1/2 by rewrite expr2; move: hp small; nra.
have hi := ler_wpM2r (ltW rp) tiny.
have ll := lt_le_trans ltr01 large.
have lp : 0 < l by rewrite /aer_inward_mesh divr_gt0 // mulr_gt0 // ltr0n.
have eqn : 4*(L* l) = h^+2*r.
  by rewrite mulrA mulrC /aer_inward_mesh divfK // gt_eqF // mulr_gt0 // ltr0n.
have le := ler_peMl (ltW lp) large.
rewrite /aer_inward_interior; split; try by apply/andP; split; lra.
- exact eqn.
lra.
Qed.

(** Source for [aer_inward_centre_depth]: blueprint eq:in:bulkvariation.
    Compare the squared depth to the ordinary radial depth. *)
Lemma aer_inward_centre_depth (z : X) :
  N z <= t -> h^+2 <= D z.
Proof.
move=> nz.
have nr : N z <= r by rewrite /aer_inward_interior in nz; have := mulr_ge0 (sqr_ge0 h) (ltW rp); lra.
have le : h^+2*r <= r-N z by rewrite /aer_inward_interior in nz; lra.
have bound := ler_wpM2r (ltW rp) le.
have slack : 0 <= r-N z by rewrite subr_ge0.
have extra := mulr_ge0 (inner_norm_nonnegative hB z) slack.
rewrite -(ler_pM2r (exprn_gt0 2 rp)) (aer_inward_depth_identity _ rp).
have eqn : r^+2-N z^+2 = (r-N z)*r + N z*(r-N z) by ring.
rewrite eqn [r^+2]expr2 mulrA.
by apply: (le_trans bound); rewrite lerDl.
Qed.

(** Source for [aer_inward_enlargement]: blueprint eq:in:localscalar.
    The same estimate gives room for the first variation test
    and for the estimate of signed excess. *)
Lemma aer_inward_enlargement (z x : X) :
  N z <= t -> mdist z x <= L* l -> N x < r.
Proof.
move=> nz close.
have [_ _ eqn _] := aer_inward_mesh_size.
have pos := mulr_gt0 (exprn_gt0 2 hp) rp.
have step := inner_norm_reverse_triangle hB z x.
rewrite inner_metric_distanceE in close.
rewrite /aer_inward_interior in nz.
move: (le_trans step close); rewrite ler_norml=> /andP[lo _]; lra.
Qed.

(** Source for [aer_inward_depth_difference]: blueprint eq:in:bulkvariation.
    The squared depth has Lipschitz constant two in units of r. *)
Lemma aer_inward_depth_difference (x y : X) :
  N x <= r -> N y <= r -> `|D x-D y|*r <= 2*mdist x y.
Proof.
move=> nx ny.
have move0 := inner_norm_reverse_triangle hB y x.
rewrite -(inner_metric_distanceE y x) metric_sym in move0.
have sum : `|N y+N x| <= 2*r.
  rewrite ger0_norm; first by lra.
  exact (addr_ge0 (inner_norm_nonnegative hB y) (inner_norm_nonnegative hB x)).
have le := ler_pM (normr_ge0 _) (normr_ge0 _) move0 sum.
have eqn : (D x-D y)*r^+2 = (N y-N x)*(N y+N x).
  by rewrite mulrBl !aer_inward_depth_identity //; ring.
rewrite -(ler_pM2r rp) -mulrA -expr2 -[r^+2](ger0_norm (sqr_ge0 _)) -normrM
  eqn normrM.
by rewrite (mulrC 2) -mulrA.
Qed.

(** Source for [aer_inward_cell_depth]: blueprint eq:in:localscalar.
    The oscillation is at most half the lower bound for
    the depth at the centre. *)
Lemma aer_inward_cell_depth (z x : X) :
  N z <= t -> mdist z x <= L* l ->
  [ /\ 0 < D x, D z <= 2*D x & D x <= 2*D z ].
Proof.
move=> nz close.
have [_ /andP[_ tr] eqn _] := aer_inward_mesh_size.
have nx := aer_inward_enlargement nz close.
have lower := aer_inward_centre_depth nz.
have pos := exprn_gt0 2 hp.
have small0 := aer_inward_depth_difference (le_trans nz tr) (ltW nx).
have step : `|D z-D x| <= h^+2/2.
  by rewrite -(ler_pM2r rp); lra.
rewrite ler_norml in step; move/andP: step=> [lo hi].
split; lra.
Qed.

(** Source for [aer_inward_cell_weight]: blueprint eq:in:bulkvariation.
    The weight at any two points in the comparison differs
    by a factor at most two to the power p. *)
Theorem aer_inward_cell_weight (p : nat) (z x : X) :
  N z <= t -> mdist z x <= L* l ->
  let u := aer_phi p r (N z^+2) in
  let v := aer_phi p r (N x^+2) in
  [ /\ 0 < u <= 1, 0 < v <= 1, u <= 2^+p*v & v <= 2^+p*u ].
Proof.
move=> nz close u v.
have [px lo hi] := aer_inward_cell_depth nz close.
have pz := lt_le_trans (exprn_gt0 2 hp) (aer_inward_centre_depth nz).
have uz : u = D z^+p.
  change ((Num.max 0 (D z))^+p = D z^+p).
  by rewrite (max_r (ltW pz)).
have vx : v = D x^+p.
  change ((Num.max 0 (D x))^+p = D x^+p).
  by rewrite (max_r (ltW px)).
have un := (andP (aer_phi_bounds p r (sqr_ge0 (N z)))).2.
have vn := (andP (aer_phi_bounds p r (sqr_ge0 (N x)))).2.
split.
- by apply/andP; split=> //; rewrite uz exprn_gt0.
- by apply/andP; split=> //; rewrite vx exprn_gt0.
- by rewrite uz vx -exprMn; exact (lerXn2r p (ltW pz) (le_trans (ltW pz) lo) lo).
by rewrite uz vx -exprMn; exact (lerXn2r p (ltW px) (le_trans (ltW px) hi) hi).
Qed.
End InwardMesh.
