(** Menne (2010), proof of 3.1, p. 379.
    The affine inclusion of a horizontal coordinate slice
    preserves distances. The horizontal volume is its
    ambient Hausdorff measure with the same normalisation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric EuclideanLebesgueDimensions
  HausdorffMeasure HausdorffIsometricEmbedding EuclideanHausdorffLebesgue.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FlatLayerSliceHausdorff.
Variables (R : realType) (k l : nat).
Local Notation P n := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space (P (k+l))).
Local Notation Y := (inner_metric_space (P k)).
Local Notation F n := (real_norm_metric_space (inner_norm_real_norm (P n))).
Variables (p : X -> F k) (q : X -> F l) (j : F k -> F l -> X).
Hypothesis split_p : forall u v, p (j u v) = u.
Hypothesis split_q : forall u v, q (j u v) = v.
Hypothesis join_cancel : forall z, j (p z) (q z) = z.
Hypothesis square_distance : forall x y : X, (mdist x y)^+2 =
  (mdist (p x) (p y))^+2 + (mdist (q x) (q y))^+2.

Theorem menne_flat_layer_slice_hausdorff (v : F l) (C : set Y) :
  @hausdorff_measure R X k ((p @^-1` C) `&` (q @^-1` [set v])) =
    @euclidean_lebesgue_measure R k C.
Proof.
pose J (x : Y) := j x v.
have inverse : cancel J (fun z : X => (p z : Y)) by move=> x; exact: split_p.
have isometry x y : mdist (J x) (J y) = mdist (x : Y) y.
  have equivalent : mdist (x : Y) y = mdist (x : F k) (y : F k) by [].
  rewrite equivalent.
  have h := square_distance (J x) (J y).
  rewrite /J !split_p !split_q mdistxx expr0n // addr0 in h.
  apply/le_anti/andP; split.
  - by rewrite -(ler_sqr (mdist_ge0 (J x) (J y)) (mdist_ge0 (x : F k) (y : F k))) h lexx.
  - by rewrite -(ler_sqr (mdist_ge0 (x : F k) (y : F k)) (mdist_ge0 (J x) (J y))) h lexx.
have image : J @` C = (p @^-1` C) `&` (q @^-1` [set v]).
  apply/seteqP; split=> z.
  - move=> [x hx <-]; split.
    + by change (C (p (J x))); rewrite split_p.
    + exact: split_q.
  - move=> [px qx].
    exists (p z); first exact: px.
    by rewrite /J -[v]qx join_cancel.
rewrite -image (@hausdorff_isometric_embedding_invariance R Y X J (fun z : X => (p z : Y)) inverse isometry).
exact: (euclidean_hausdorff_spherical_lebesgue C).1.
Qed.

End FlatLayerSliceHausdorff.
