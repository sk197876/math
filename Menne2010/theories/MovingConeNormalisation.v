(** Menne (2010), proof of 3.2, pp. 379–380.
    The similarities used to set a=0, r=1 and
    align the tangent plane preserve the cone
    inequality and rescale the moving ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness Hom OrthogonalMaps.
From Allard Require Import AllardGrassmann.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section MovingConeNormalisation.
Variables (R : realType) (k n : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Variables T T' : projection_grassmann R n k.
Local Notation L := (set_val T : Hom E E).
Local Notation L' := (set_val T' : Hom E E).
Variables F G : Hom E E.
Hypothesis GF : cancel G F.
Hypothesis orthogonal_F : is_orthogonal_map (@euclidean_inner_product R n) (@euclidean_inner_product R n) F.
Hypothesis rotates_plane : forall x, L' (F x) = F (L x).
Variables (a zeta : X) (r : R).
Hypothesis positive_r : 0 < r.
Local Notation transform x := (r^-1 *: F (x-a)).
Local Notation zeta' := (r^-1 *: F zeta).

Local Lemma inv_r_positive : 0 < r^-1.
Proof. by rewrite invr_gt0. Qed.

Local Lemma scaled_norm (x : E) : N (r^-1 *: F x) = N x/r.
Proof.
rewrite inner_normZ (ger0_norm (ltW inv_r_positive)).
have h := @orthogonal_map_norm R E E _ _ P P F orthogonal_F x.
by rewrite h mulrC.
Qed.

Lemma menne_normalised_cone_distance (x y : X) :
  mdist (transform x : X) (transform y : X) = mdist x y/r.
Proof.
rewrite !inner_metric_distanceE -scalerBr.
change (N (r^-1 *: (hom_as_linear F (x-a)-hom_as_linear F (y-a))) = N (x-y)/r).
rewrite -linearB scaled_norm.
have -> : (x-a)-(y-a) = x-y by rewrite opprB subrKA.
reflexivity.
Qed.

Theorem menne_normalised_cone_image (s t : R) :
  (fun x : X => (transform x : X)) @`
    [set x : X | mdist (a+zeta : X) x < t /\ s*N (x-a) < N (L (x-a))] =
  [set y : X | mdist (zeta' : X) y < t/r /\ s*N y < N (L' y)].
Proof.
have ball_comparison x : (mdist (zeta' : X) (transform x : X) < t/r) =
    (mdist (a+zeta : X) x < t).
  have centre : (transform (a+zeta) : X) = zeta' by rewrite (addrC a zeta) addrK.
  by rewrite -centre menne_normalised_cone_distance (ltr_pM2r inv_r_positive).
have plane_norm x : N (L' (transform x)) = N (L (x-a))/r.
  change (N (hom_as_linear L' (r^-1 *: F (x-a))) = N (L (x-a))/r).
  rewrite linearZ.
  change (N (r^-1 *: L' (F (x-a))) = N (L (x-a))/r).
  by rewrite rotates_plane scaled_norm.
have cone_comparison x : (s*N (transform x) < N (L' (transform x))) =
    (s*N (x-a) < N (L (x-a))).
  by rewrite scaled_norm plane_norm mulrA (ltr_pM2r inv_r_positive).
apply/seteqP; split=> y.
- by move=> [x [hball hcone] <-]; split; [rewrite ball_comparison | rewrite cone_comparison].
- move=> [hball hcone]; pose x := a+G (r*:y).
  have eq_y : transform x = y.
    by rewrite /x (addrC a (G (r*:y))) addrK GF scalerA mulVf ?gt_eqF // scale1r.
  exists x; last exact: eq_y.
  by rewrite -eq_y in hball hcone; split; [rewrite -ball_comparison | rewrite -cone_comparison].
Qed.

Theorem menne_normalised_cone_parameters (M d t : R) :
  0 <= d -> 0 < t -> Num.max d r <= M*t -> N zeta <= d -> L zeta = zeta -> d+t <= r ->
  [ /\ 0 <= d/r, 0 < t/r, Num.max (d/r) 1 <= M*(t/r), N zeta' <= d/r &
    L' zeta' = zeta' /\ d/r+t/r <= 1 ].
Proof.
move=> d0 t0 max_bound zeta_bound fixed_zeta radius_bound.
have inv_nonnegative := ltW inv_r_positive.
have r1 : r/r = 1 by rewrite divff ?gt_eqF.
have /andP [d_bound r_bound] : (d <= M*t) && (r <= M*t) by move: max_bound; rewrite ge_max.
have factor : M*(t/r) = M*t/r by ring.
split.
- exact: mulr_ge0 d0 inv_nonnegative.
- exact: mulr_gt0 t0 inv_r_positive.
- rewrite ge_max; apply/andP; split.
  + rewrite factor.
    change (d*r^-1 <= (M*t)*r^-1).
    exact (ler_wpM2r inv_nonnegative d_bound).
  + rewrite -r1 factor.
    change (r*r^-1 <= (M*t)*r^-1).
    exact (ler_wpM2r inv_nonnegative r_bound).
- change (N (r^-1 *: F zeta) <= d/r).
  rewrite (scaled_norm zeta).
  exact (ler_wpM2r inv_nonnegative zeta_bound).
- split.
  + change (hom_as_linear L' (r^-1 *: F zeta) = zeta').
    rewrite linearZ.
    change (r^-1 *: L' (F zeta) = zeta').
    by rewrite rotates_plane fixed_zeta.
  + rewrite -mulrDl -r1.
    change ((d+t)*r^-1 <= r*r^-1).
    exact (ler_wpM2r inv_nonnegative radius_bound).
Qed.

End MovingConeNormalisation.
