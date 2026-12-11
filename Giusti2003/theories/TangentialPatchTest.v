(** Giusti (2003), Theorem 10.3, p. 352, (10.11).
    The squared cutoff and its translation control the support
    of the differentiated smooth tests on the boundary patch. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric LocalUniquenessExample
  NormDifferentialUP NormRegularity NormRegularityOperations DifferenceQuotientBasics
  EuclideanLebesgueDimensions EuclideanAdditiveGroup EllipticSystemForms.
From Giusti2003 Require Import TangentialDifferenceTest TangentialDifferenceSmoothTest.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TangentialPatchTest.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation normal := (@coordinate_head R n).
Local Notation U := [set x : E | 0 < normal x].
Variables (e : X) (t : R).
Hypothesis hE : normal e = 0.
Variable zeta : X -> R^o.
Local Notation test u := (giusti_10_3_tangential_test e zeta u t).

Theorem giusti_10_3_tangential_smooth_test_on_patch (W K : set E) (u : X -> Y) :
  (forall x, W x -> norm_domain_interior NX W x) ->
  W `<=` U -> closed K ->
  (forall x, ~ K x -> zeta x = 0) ->
  (forall x, U x -> (K x \/ K (x+(-t)*:e)) -> W x) ->
  is_elliptic_system_test U u -> norm_class_all_orders GX GS U zeta ->
  is_elliptic_system_test W (test u).
Proof.
move=> hW hWU hK hOff hInside hu hz.
have [hClass [C [hC [hCU hCOff]]]] := @giusti_10_3_tangential_smooth_test R n k e hE u zeta t hu hz.
pose S : set E := [set x | K x \/ K (x+(-t)*:e)].
have hS : closed S.
  have hT : continuous (fun x : E => (x+(-t)*:e : E)).
    have eT : (fun x : E => (x+(-t)*:e : E)) = @euclidean_translation R n.+1 ((-t)*:e).
      by apply: funext=> x; rewrite /euclidean_translation addrC.
    rewrite eT; exact: euclidean_translation_continuous.
  exact: (closedU hK ((continuous_closedP (fun x : E => (x+(-t)*:e : E))).1 hT K hK)).
have hSOff x : ~ S x -> test u x = 0.
  move=> hx.
  have hx0 : ~ K x by move=> hy; apply: hx; left.
  have hx1 : ~ K (x+(-t)*:e) by move=> hy; apply: hx; right.
  by rewrite /giusti_10_3_tangential_test /difference_quotient_dir (hOff _ hx0)
    (hOff _ hx1) !expr0n // !scale0r ?subrr ?scaler0.
split.
- move=> r; exact: (@norm_class_open_restriction R X Y NX NY GX GY U W (test u) r hWU hW (hClass r)).
exists (C `&` S); split; first exact: compact_closedI hC hS.
split.
- by move=> x [hx hSx]; apply: hInside; [exact: hCU | exact: hSx].
move=> x hx; case: (pselect (C x))=> hCx; last exact: hCOff x hCx.
apply: hSOff=> hSx.
exact: hx (conj hCx hSx).
Qed.
End TangentialPatchTest.
