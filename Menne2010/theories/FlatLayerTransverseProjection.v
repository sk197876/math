(** Menne (2010), proof of 3.1, p. 379.
    A ball has a continuous central section of its orthogonal
    coordinate projection. Fibre saturation identifies the
    projected support with the support seen on this section. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm RealNormUP
  HilbertFormCompactness NormMetric NormMetricScaleContinuity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FlatLayerTransverseProjection.
Variables (R : realType) (k l : nat).
Local Notation P n := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space (P (k+l))).
Local Notation F n := (real_norm_metric_space (inner_norm_real_norm (P n))).
Variables (p : X -> F k) (q : X -> F l) (j : F k -> F l -> X).
Hypothesis split_p : forall u v, p (j u v) = u.
Hypothesis split_q : forall u v, q (j u v) = v.
Hypothesis square_distance : forall x y : X, (mdist x y)^+2 =
  (mdist (p x) (p y))^+2 + (mdist (q x) (q y))^+2.
Variables (a : X) (r : R) (S : set X).
Local Notation U := [set x : X | mdist a x < r].
Local Notation B := [set v : F l | mdist (q a) v < r].
Local Notation central := (j (p a)).

Theorem menne_flat_layer_transverse_projection :
  0 < r -> closed S ->
  (forall x z, U x -> U z -> q x = q z -> S x -> S z) ->
  q @` U = B /\
  q @` (U `&` S) = B `&` (central @^-1` S) /\
  closed (central @^-1` S).
Proof.
move=> r0 closed_S saturation.
have central_distance v : mdist a (central v) = mdist (q a) v.
  have squared := square_distance a (central v).
  rewrite split_p split_q mdistxx expr0n // add0r in squared.
  apply/le_anti/andP; split.
  - by rewrite -(ler_sqr (mdist_ge0 a (central v)) (mdist_ge0 (q a) v)) squared lexx.
  - by rewrite -(ler_sqr (mdist_ge0 (q a) v) (mdist_ge0 a (central v))) squared lexx.
have q_B x : U x -> B (q x).
  move=> hx; change (is_true (mdist a x < r)) in hx.
  change (mdist (q a) (q x) < r).
  rewrite -(ltr_sqr (mdist_ge0 (q a) (q x)) (ltW r0)).
  have h : (mdist a x)^+2 < r^+2 by rewrite (ltr_sqr (mdist_ge0 a x) (ltW r0)).
  rewrite square_distance in h.
  apply: le_lt_trans _ h; by rewrite lerDr sqr_ge0.
have section_B v : B v -> U (central v) by move=> hv; change (mdist a (central v) < r); rewrite central_distance.
have central_continuous : continuous central.
  apply: (@metric_fixed_lipschitz_continuous R (F l) X central 1 ler01)=> u v.
  rewrite mul1r -(ler_sqr (mdist_ge0 (central u) (central v)) (mdist_ge0 u v)) square_distance
    !split_p !split_q mdistxx expr0n // add0r.
  exact: lexx.
split.
- apply/seteqP; split=> v.
  + by move=> [x hx <-]; exact: q_B.
  + by move=> hv; exists (central v); [exact: section_B | exact: split_q].
split.
- apply/seteqP; split=> v.
  + move=> [x [hxU hxS] <-]; split; first exact: q_B.
    change (S (central (q x))).
    apply: (saturation x _ hxU (section_B _ (q_B x hxU)) _ hxS).
    by rewrite split_q.
  + move=> [hv hS]; exists (central v); last exact: split_q.
    by split; first exact: section_B.
- exact: (continuous_closedP central).1 central_continuous S closed_S.
Qed.

End FlatLayerTransverseProjection.
