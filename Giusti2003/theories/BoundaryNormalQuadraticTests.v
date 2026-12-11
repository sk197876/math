(** Giusti (2003), section 10.2, proof of (10.39).
    Use the affine approximants to obtain compact zero-trace
    approximants for the normal quadratic. Both the functions
    and their derivatives agree eventually at each point above
    the flat face. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals topology num_normedtype normed_module.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanCoordinateTopology EuclideanCoordinateMetric FiniteCoordinates FieldCoordinateFunctional InnerMetric
  InnerNorm InnerNormInequalities InnerNormedTopology HilbertFormCompactness RealNormUP Hom NormHigherCurveDerivativeUP
  NormDifferentialUP NormDifferentialLinear NormDifferentialScalarProduct NormDifferentialDirectional
  NormClassOneUP NormRegularity NormRegularityOperations NormRegularityBilinear
  NormOpenDomainLaws NormFiniteLinearBound CurrentMapDifferential
  EllipticSystemForms EllipticCutoffDifferential.
From Giusti2003 Require Import BoundaryHalfCube BoundaryHalfCubeCutoff BoundaryChartZeroTraceTest.
From Federer Require Import ProjectedThickeningBounds EllipticTestExtension NormRegularityOperations NormDifferentialSubtraction NormDifferentialLocal.
From Giusti2003 Require Import BoundaryNormalAffineTests.
From Giusti2003 Require Import BoundaryNormalQuadratic.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryNormalQuadraticTests.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation E := (inner_metric_space hX).
Local Notation half := [set x : E | 0 < @coordinate_head R n x].
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation p := (@field_coordinate_functional R m ord0).
Local Notation D f := (@current_map_differential R m k setT f).

Variable b : Y.
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation poly := (@giusti_10_9_normal_quadratic R n k b).
Local Notation grad := (@giusti_10_9_normal_gradient R n k b).

Theorem giusti_10_39_normal_quadratic_tests :
  exists (v : X -> Y) (v_j : nat -> X -> Y) (K : set E) (C0 C1 : R),
    is_elliptic_system_test setT v /\
    (forall j, is_elliptic_system_test half (v_j j)) /\ compact K /\
    (forall x, Q r x -> v x=poly x /\ D v x=grad x) /\
    (forall j x, ~ K x -> v_j j x-v x = 0 /\ D (v_j j) x-D v x = 0) /\
    (forall j x, K x -> NY (v_j j x-v x) <= C0 /\ NH (D (v_j j) x-D v x) <= C1) /\
    (forall x, half x -> exists J : nat, forall j, (J<=j)%N ->
      v_j j x=v x /\ D (v_j j) x=D v x).
Proof.
have [v [v_j [K [C0 [C1 [hV [hVj [hK [hQ [hOff [hB hLim]]]]]]]]]]] :=
  @giusti_10_25_normal_affine_tests R n k ((2:R)^-1*:b) r hr.
pose q (f : X -> Y) (x : X) := (x ord0)*:f x.
have hb : norm_bounded_linear NX NS p.
  exists 1; split; first exact: ler01.
  by move=> x; change (`|x ord0| <= 1*NX x); rewrite mul1r; exact: euclidean_coordinate_norm_bound.
have hP U (hU : forall x, U x -> norm_domain_interior NX U x) j : norm_class GX GS U p j.
  exact: (@norm_class_linear R X R^o NX NS GX GS U p j hU hb).
have hT := (fun x : X => @norm_full_domain_interior R X NX x).
have hHalf := @giusti_8_5_flat_half_space_interior R n.
have hTest U (hU : forall x, U x -> norm_domain_interior NX U x) f :
    is_elliptic_system_test U f -> is_elliptic_system_test U (q f).
  move=> hf; split.
  - move=> j; exact: (norm_class_scalar_product (@hP U hU j) (hf.1 j)).
  have [S [hS [hSU hOff0]]] := hf.2.
  by exists S; split=> //; split=> // x hx; rewrite /q hOff0 ?scaler0.
have hV0 := @hTest setT (fun x _ => hT x) v hV.
have hVj0 j := @hTest half hHalf (v_j j) (hVj j).
have hP0 x := @norm_differential_linear R X R^o NX NS GX GS setT x p (hT x) hb.
have hDiff f (U : set E) : is_elliptic_system_test U f ->
    forall x, has_norm_differential NX NY setT f x (D f x).
  move=> hf x; have [hF _] := @elliptic_test_whole_extension R m k U f hf.
  exact: (@current_map_differential_actual R m k setT f hF x Logic.I).
have hQdiff f x L : has_norm_differential NX NY setT f x L ->
  has_norm_differential NX NY setT (q f) x
    (hom_comp (scalar_coefficient_linear_map (f x)) p+(x ord0)*:L).
  move=> hF.
  exact: (norm_differential_scalar_product GX GY (hP0 x) hF).
have hErr j x : D (q (v_j j)) x-D (q v) x =
    hom_comp (scalar_coefficient_linear_map (v_j j x-v x)) p+(x ord0)*:(D (v_j j) x-D v x).
  have hU := @hDiff (v_j j) half (hVj j) x.
  have hV1 := @hDiff v setT hV x.
  have hW := norm_differential_subtract GX GY (@hDiff (q (v_j j)) half (hVj0 j) x) (@hDiff (q v) setT hV0 x).
  have hW0 := @hQdiff (fun y => v_j j y-v y) x _ (norm_differential_subtract GX GY hU hV1).
  have e : (fun y => q (v_j j) y-q v y) = q (fun y => v_j j y-v y).
    by apply: funext=> y; rewrite /q scalerBr.
  rewrite e in hW.
  exact: (norm_differential_unique GX GY hW hW0).
have [B0 [hB0 hKB]] := @euclidean_compact_inner_norm_bound R m K hK.
have hBound x (hx : K x) : `|x ord0| <= B0.
  apply: le_trans (@euclidean_coordinate_norm_bound R m ord0 x) _.
  exact: hKB x hx.
exists (q v),(fun j => q (v_j j)),K,(B0*C0),(C0+B0*C1).
split; first exact: hV0.
split; first exact: hVj0.
split; first exact: hK.
split.
- have e x (hx : Q r x) : q v x=poly x.
    by rewrite /q (hQ x hx).1 /giusti_10_9_normal_quadratic !scalerA expr2.
  move=> x hx; split; first exact: e x hx.
  have h0 := @giusti_10_9_normal_quadratic_differential R n k b x.
  have h1 := @hDiff (q v) setT hV0 x.
  have hX0 := @giusti_10_7_half_cube_interior R n r x hx.
  have h2 := @norm_differential_restrict R X Y NX NY _ (Q r) (q v) x _
    (fun _ _ => Logic.I) hX0 h1.
  have h3 := @norm_differential_restrict R X Y NX NY _ (Q r) poly x _
    (fun _ _ => Logic.I) hX0 h0.
  have h4 := @norm_differential_domain_agreement R X Y NX NY GX (Q r) (q v) poly x _ e h2.
  exact: (norm_differential_unique GX GY h4 h3).
split.
- move=> j x hx; have [he hde] := hOff j x hx.
  rewrite hErr he hde scaler0 addr0.
  split; first by rewrite /q -scalerBr he scaler0.
  by apply: hom_ext=> y; rewrite hom_compE /scalar_coefficient_linear_map /= scaler0 ?hom_zeroE.
split.
- move=> j x hx; have [hV1 hD1] := hB j x hx.
  have hC0 := le_trans (inner_norm_nonnegative hY _) hV1.
  have hC1 := le_trans (inner_norm_nonnegative hH _) hD1.
  split.
  + rewrite /q -scalerBr inner_normZ.
    exact: ler_pM (normr_ge0 _) (inner_norm_nonnegative hY _) (hBound x hx) hV1.
  rewrite hErr; apply: le_trans (inner_norm_triangle hH _ _) _.
  have hLin y : `|p y| <= 1*NX y by rewrite mul1r; exact: euclidean_coordinate_norm_bound.
  have hL0 := @elliptic_cutoff_rank_one_bound R m k p (v_j j x-v x) 1 ler01 hLin.
  rewrite mul1r in hL0.
  rewrite inner_normZ; apply: lerD (le_trans hL0 hV1) _.
  exact: ler_pM (normr_ge0 _) (inner_norm_nonnegative hH _) (hBound x hx) hD1.
move=> x hx; have [J hJ] := hLim x hx.
exists J=> j hj; have [he hde] := hJ j hj.
split; first by rewrite /q he.
have hd0 : D (q (v_j j)) x-D (q v) x = 0.
  rewrite hErr he hde !subrr scaler0 addr0.
  by apply: hom_ext=> y; rewrite hom_compE /scalar_coefficient_linear_map /= scaler0 ?hom_zeroE.
change (D (q (v_j j)) x=D (q v) x).
apply/eqP; by rewrite -subr_eq0 hd0.
Qed.
End BoundaryNormalQuadraticTests.
