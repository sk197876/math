(** Menne (2012), proof of Lemma 5.7(8), pp. 33–34.
    Apply the Lipschitz bound of the vertical distance to the
    point on the nearby full fibre supplied by 3.14(5). *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm Hom
  CoveringFamilyUP LipschitzUP RealMetricBackground.
From Allard Require Import AllardGrassmann.
From Menne2010 Require Import MultiplePoints ApproximationStatement.
From Menne2012 Require Import Approximation315HeightNear Approximation315CoordinateSections.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonNear.
Variables (R : realType) (m k Q : nat).
Local Notation IP := (@euclidean_inner_productP R (m+k)).
Local Notation E := (R_n R (m+k)).
Local Notation X := (inner_metric_space IP).
Local Notation Y := (inner_metric_space (@euclidean_inner_productP R m)).
Local Notation Z := (inner_metric_space (@euclidean_inner_productP R k)).
Local Notation N := (inner_norm IP).
Variables (T : projection_grassmann R (m+k) m) (p : Hom E (R_n R m)) (q : Hom E (R_n R k)).
Local Notation Tm := (set_val T : Hom E E).
Variables (C : set X) (d : X -> real_line_metric R) (g : Y -> R) (L : R).
Hypothesis projections : menne_3_14_projections T p q.
Hypothesis lip_d : @is_metric_lipschitz_bound R X (real_line_metric R) C d (Num.sqrt 2).

Theorem menne2012_5_7_8_comparison_near (x z : X) :
  C x -> C z -> d z <= g (p z : Y) ->
  N ((z-x)-Tm (z-x)) <= L*N (Tm (z-x)) ->
  d x <= Num.sqrt 2*(1+L)*mdist (p x : Y) (p z) + g (p z : Y).
Proof.
move=> Cx Cz below transverse.
have h := lip_d.2 x z Cx Cz.
rewrite real_line_metric_distanceE in h.
have near := (menne_3_15_height_near_geometry projections transverse).1.
have difference := le_trans (ler_norm (d x-d z)) h.
rewrite lerBlDr in difference.
apply: le_trans difference _.
rewrite -mulrA.
exact: lerD (ler_wpM2l (sqrtr_ge0 _) near) below.
Qed.

End ComparisonNear.
