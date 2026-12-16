(** Menne (2010), 3.1, p. 379.
    Pass relative closedness, isolation and fibres from normal
    coordinates to the orthogonal projection used in the statement. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormMetric Hom.
From Allard Require Import AllardGrassmann AllardOrthogonalProjectors.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FlatLayerNormalProjection.
Variables (R : realType) (k l : nat).
Local Notation E n := (R_n R n).
Local Notation P n := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space (P (k+l))).
Local Notation Y := (real_norm_metric_space (inner_norm_real_norm (P l))).
Variable T : projection_grassmann R (k+l) k.
Local Notation proj := (set_val T : Hom (E (k+l)) (E (k+l))).
Local Notation normal := (fun x : X => (x-proj x : X)).
Variable q : Hom (E (k+l)) (E l).
Hypothesis q_continuous : continuous (q : X -> Y).
Hypothesis q_kernel : forall x : X, q x = 0 <-> proj x = x.

Lemma menne_flat_layer_normal_coordinate (x : X) : q (normal x) = q x.
Proof.
have idem := orthogonal_projector_idempotent (projection_grassmannP T).
have qT : q (proj x) = 0 := (q_kernel (proj x)).2 (idem x).
change (hom_as_linear q (x-proj x) = q x).
by rewrite linearB !hom_as_linearE qT subr0.
Qed.

Lemma menne_flat_layer_normal_fibre (x z : X) : normal x = normal z <-> q x = q z.
Proof.
split.
- move=> equal; have h := congr1 (fun v : X => q v) equal.
  by rewrite !menne_flat_layer_normal_coordinate in h.
- move=> equal.
  have qb : q (x-z) = 0.
    change (hom_as_linear q (x-z) = 0).
    by rewrite linearB !hom_as_linearE equal subrr.
  have same := (q_kernel (x-z)).1 qb.
  change (hom_as_linear proj (x-z) = x-z) in same.
  rewrite linearB !hom_as_linearE in same.
  apply/eqP; rewrite -subr_eq0.
  have algebra : (x-proj x)-(z-proj z) = (x-z)-(proj x-proj z).
    by rewrite !opprB (addrC (proj z) (-z)) addrACA (addrC (-proj x) (proj z)).
  by rewrite algebra same subrr.
Qed.

Theorem menne_flat_layer_normal_support_transfer (U A : set X) :
  A `<=` U ->
  (exists H : set Y, closed H /\ (q : X -> Y) @` A = ((q : X -> Y) @` U) `&` H) ->
  (forall y : Y, ((q : X -> Y) @` A) y ->
    exists W : set Y, [ /\ open W, W y & W `&` ((q : X -> Y) @` A) = [set y] ]) ->
  (exists H : set X, closed H /\ normal @` A = (normal @` U) `&` H) /\
  (forall y : X, (normal @` A) y ->
    exists W : set X, [ /\ open W, W y & W `&` (normal @` A) = [set y] ]).
Proof.
move=> A_U [H [closed_H rel_closed]] isolated.
split.
- exists ((q : X -> Y) @^-1` H); split.
  + exact: (continuous_closedP (q : X -> Y)).1 q_continuous H closed_H.
  + apply/seteqP; split=> y.
    * move=> [x Ax <-]; split; first by exists x; [exact: A_U x Ax |].
      change (H (q (normal x))); rewrite menne_flat_layer_normal_coordinate.
      have h : ((q : X -> Y) @` A) (q x) by exists x.
      by rewrite rel_closed in h; exact: h.2.
    * move=> [[x Ux <-] Hy].
      change (H (q (normal x))) in Hy.
      rewrite menne_flat_layer_normal_coordinate in Hy.
      have h : ((q : X -> Y) @` A) (q x) by rewrite rel_closed; split; first by exists x.
      have [z Az equal] := h.
      exists z; first exact Az.
      exact: (menne_flat_layer_normal_fibre z x).2 equal.
- move=> y [x Ax <-].
  have h : ((q : X -> Y) @` A) (q x) by exists x.
  have [W [open_W Wx only]] := isolated (q x) h.
  exists ((q : X -> Y) @^-1` W); split.
  + exact: (continuousP (q : X -> Y)).1 q_continuous W open_W.
  + by change (W (q (normal x))); rewrite menne_flat_layer_normal_coordinate.
  + apply/seteqP; split=> z.
    * move=> [Wz [w Aw value]].
      change (W (q z)) in Wz.
      subst z.
      rewrite menne_flat_layer_normal_coordinate in Wz.
      have h0 : (W `&` ((q : X -> Y) @` A)) (q w) by split=> //; exists w.
      rewrite only in h0.
      exact: (menne_flat_layer_normal_fibre w x).2 h0.
    * move=> ->; split; last by exists x.
      by change (W (q (normal x))); rewrite menne_flat_layer_normal_coordinate.
Qed.

End FlatLayerNormalProjection.
