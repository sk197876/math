(** Giusti (2003), Lemma 3.4, pp. 95–96. Reflect the upper
    half-ball in its flat face. Only the normal coordinate changes
    sign, and the face has zero Lebesgue measure. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanCoordinateMetric
  FiniteCoordinates InnerProductUP OrthonormalFamilies InnerMetric InnerNorm InnerNormedTopology
  CoordinateProjection EllipticSymbolOperator HilbertFormCompactness RealNormUP NormMetricContinuity UnitNormalGeometry NormalReflectionBoundary
  OrthogonalMaps EuclideanLebesgueDimensions EuclideanCoordinateHyperplaneNull
  MeasureUP MeasureRestriction MeasurePushforward MeasureAlmostBasic.
From Giusti2003 Require Import BoundaryOrthogonalPatchIntegral.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryReflectionGeometry.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation dot := (@euclidean_inner_product R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation e := (@coordinate_basis R m ord0).
Local Notation Leb := (@euclidean_lebesgue_measure R m).

Definition giusti_3_4_flat_reflection : {linear X -> X} :=
  GRing.Linear.clone _ _ _ _ (normal_reflection hX e) _.
Local Notation Q := giusti_3_4_flat_reflection.

Local Lemma giusti_3_4_unit_normal : dot e e = 1.
Proof. by rewrite euclidean_inner_basis /coordinate_basis ffunE eqxx. Qed.

Lemma giusti_3_4_flat_reflection_orthogonal : is_orthogonal_map dot dot Q.
Proof. exact: (@normal_reflection_orthogonal R X dot hX e giusti_3_4_unit_normal). Qed.

Lemma giusti_3_4_flat_reflectionK : cancel Q Q.
Proof. exact: (@normal_reflectionK R X dot hX e giusti_3_4_unit_normal). Qed.

Lemma giusti_3_4_flat_reflection_coordinate x (i : 'I_m) :
  (Q x) i = if i == ord0 then -x i else x i.
Proof.
change (normal_reflection hX e x i = if i == ord0 then -x i else x i).
rewrite /normal_reflection (inner_coordinateE hX e x) euclidean_inner_basis.
rewrite !ffunE /coordinate_basis ?ffunE.
case: (eqVneq i ord0)=> [->|hi]; first by rewrite ?eqxx ?scalar_scaleE ?mulr1; ring.
by rewrite ?(negbTE hi) ?scalar_scaleE ?mulr0 ?subr0.
Qed.

Definition giusti_3_4_flat_fold (x : X) : X :=
  if x ord0 < 0 then Q x else x.
Local Notation fold := giusti_3_4_flat_fold.

Lemma giusti_3_4_flat_fold_coordinate x (i : 'I_m) :
  fold x i = if i == ord0 then Num.norm (x i) else x i.
Proof.
rewrite /giusti_3_4_flat_fold.
case: (ltP (x ord0) 0)=> hx; first by rewrite giusti_3_4_flat_reflection_coordinate;
  case: (eqVneq i ord0)=> [->|//]; rewrite (ler0_norm (ltW hx)).
by case: (eqVneq i ord0)=> [->|//]; rewrite (ger0_norm hx).
Qed.

Lemma giusti_3_4_flat_fold_distance x y : NX (fold x-fold y) <= NX (x-y).
Proof.
rewrite -(ler_sqr (inner_norm_nonnegative hX _) (inner_norm_nonnegative hX _)) !inner_norm_sqr.
rewrite /euclidean_inner_product; apply: ler_sum=> i _.
rewrite !ffunE !giusti_3_4_flat_fold_coordinate.
case: (i == ord0); last by rewrite lexx.
rewrite -!expr2.
have h : Num.norm (Num.norm (x i)-Num.norm (y i))<=Num.norm (x i-y i) := @real_norm_change_bound R R^o _ (@scalar_absolute_value_norm R) (x i) (y i).
have hS : Num.norm (Num.norm (x i)-Num.norm (y i))^+2 <= Num.norm (x i-y i)^+2.
  by rewrite (ler_sqr (normr_ge0 _) (normr_ge0 _)).
have eS (z : R) : (Num.norm z)^+2 = z^+2.
  case: (lerP 0 z)=> hz; first by rewrite (ger0_norm hz).
  by rewrite (ler0_norm (ltW hz)) !expr2 mulrNN.
by rewrite !eS in hS.
Qed.

Variable r : R.
Local Notation upper := [set x : E | (NX x < r) /\ (0 < x ord0)].
Local Notation lower := [set x : E | (NX x < r) /\ (x ord0 < 0)].
Local Notation face := [set x : E | (NX x < r) /\ (x ord0 = 0)].

Lemma giusti_3_4_reflected_half_ball : (Q : E -> E) @` upper = lower.
Proof.
have hEq x : lower (Q x) <-> upper x.
  have hN := @orthogonal_map_norm R X X dot dot hX hX Q giusti_3_4_flat_reflection_orthogonal x.
  split; move=> [hR hX0]; split.
  - by rewrite -hN.
  - by move: hX0; rewrite giusti_3_4_flat_reflection_coordinate eqxx oppr_lt0.
  - by rewrite hN.
  by rewrite giusti_3_4_flat_reflection_coordinate eqxx oppr_lt0.
apply/seteqP; split=> x.
- by move=> [y hy <-]; exact: (hEq y).2 hy.
move=> hx; exists (Q x); last exact: giusti_3_4_flat_reflectionK.
by apply: (hEq (Q x)).1; rewrite giusti_3_4_flat_reflectionK.
Qed.

Lemma giusti_3_4_flat_face_null : Leb face=0%E.
Proof.
apply: (@measure_null_subset R E Leb (@euclidean_lebesgue_is_measure R m) _
  [set x : E | x ord0=0]); last exact: (@euclidean_coordinate_hyperplane_null R m ord0 0).
by move=> x [_ hx].
Qed.

Lemma giusti_3_4_reflection_measure :
  measure_pushforward (Q : E -> E) (measure_restrict Leb upper) = measure_restrict Leb lower.
Proof.
rewrite -giusti_3_4_reflected_half_ball.
exact: (@giusti_10_3_orthogonal_patch_pushforward R m Q giusti_3_4_flat_reflection_orthogonal upper).
Qed.
End BoundaryReflectionGeometry.
