(** Kolasiński, Lemma 9.14. The cutoff graph gives a continuous
    ambient tangent field, and its tangent above a base point in
    the half-cylinder is the projector of the original comparison. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  EuclideanHomInnerCharts HilbertFormCompactness RealNormUP NormRegularity NormDifferentialUP
  NormDifferentialLocal NormDifferentialDirectional EllipticInwardBalls CurrentMapDifferential
  NormBoundedLinearTopology NormMetric NormMetricScaleContinuity NormClassZeroTopology FiniteNormEquivalence FiniteCoordinates HomInner EuclideanHomCompositionBound InnerProductUP
  MetricClosedBalls CoveringFamilyUP LipschitzUP TangentConeUP InnerNormedTopology.
From Allard Require Import AllardGrassmann AllardOrthogonalProjectors AllardFiniteTangentProjector AllardHomInnerProduct.
From Menne2012 Require Import ProjectionPairGeometry.
From MK2 Require Import Section8LemmaSetting HeightCylinderGeometry DecayComparisonChart DecayComparisonPlaneIdentification.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayCutoffGraphTangent.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Local Notation H := (Hom (E n) (E n)).
Local Notation HP := (@euclidean_hom_inner_productP R n n).
Local Notation AP := (hom_inner_productP (IP n) (IP n) (@coordinate_basisP R n)).
Local Notation Y := (inner_metric_space AP).
Local Notation GA := (projection_grassmann R n m).
Variables (T : GA) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Variables (w : E m -> E n) (P : X m -> GA) (s : R).
Local Notation M := (w @` setT).
Local Notation tangent := (@allard_finite_tangent_projector R n m M).
Local Notation cyl := (@mk2_closed_cylinder R n m T (0:X n) (s/2) (s/2)).
Local Notation B t := (@metric_closed_ball R (X m) 0 t).
Local Notation O t := (@metric_open_ball R (X m) 0 t).
Local Notation proj F := (set_val (F : GA) : H).

Theorem mk2_9_14_tangent_of_cutoff_comparison :
  0 < s -> mk2_8_2_projections T p q -> cancel w p -> norm_class_all_orders (GN m) (GN n) setT w ->
  (forall x, B (s/2) x -> exists D : Hom (E m) (E n),
    has_norm_differential (N m) (N n) setT w x D /\ forall y, proj (P x) y=y <-> range D y) ->
  continuous (fun z : X n => (tangent (w (p z)) : Y)) /\
  forall z, cyl z -> O (4*s) (p z) /\ tangent (w (p z)) = proj (P (p z)).
Proof.
move=> s0 frame section_w smooth_w actual_P.
have [Dw [S [actual_w smooth_S image_S]]] := @mk2_9_13_comparison_graph_smooth_tangent_projector R n m
  setT p w (w 0) smooth_w (fun x _ => section_w x) (ltac:(by exists 0)).
have domain : p @^-1` setT = (setT : set (E n)) by apply/seteqP; split.
rewrite domain in smooth_S.
have S_value x : tangent (w x) = S (w x).
  have Wx : M (w x) by exists x.
  have [projector image] := image_S _ Wx.
  pose grass := projection_grassmann_of projector.
  have tangent_image := @mk2_9_13_comparison_graph_tangent_range R m n setT p w x (Dw x)
    Logic.I smooth_w (fun y _ => section_w y) (actual_w x Logic.I).
  have fixed v : proj grass v=v <-> range (Dw x) v.
    rewrite /grass projection_grassmann_ofE -tangent_image -image; split.
    - move=> e; exists v; exact e.
    move=> [y <-]; exact (orthogonal_projector_idempotent projector y).
  have h := @mk2_9_14_comparison_uses_same_tangent_projector R m n setT p w x (Dw x) grass
    Logic.I smooth_w (fun y _ => section_w y) (actual_w x Logic.I) fixed.
  by rewrite /grass projection_grassmann_ofE in h.
have continuous_smooth (V W : lmodType R) (BV : V -> V -> R) (BW : W -> W -> R)
    (IV : is_inner_product BV) (IW : is_inner_product BW) (f : V -> W) :
  norm_class (inner_norm_real_norm IV) (inner_norm_real_norm IW) setT f 0%N ->
  continuous (f : inner_metric_space IV -> inner_metric_space IW).
  move=> smooth x.
  have source : continuous (fun y : inner_metric_space IV => (y : real_norm_metric_space (inner_norm_real_norm IV))).
    by move=> y U hU; exact: ((inner_real_norm_same_nbhs IV y U).2 hU).
  have target : continuous (fun y : real_norm_metric_space (inner_norm_real_norm IW) => (y : inner_metric_space IW)).
    by move=> y U hU; exact: ((inner_real_norm_same_nbhs IW y U).1 hU).
  have local := @norm_class_zero_continuous_at R V W (inner_norm IV) (inner_norm IW)
    (inner_norm_real_norm IV) (inner_norm_real_norm IW) setT f x ((norm_class_zeroP (inner_norm_real_norm IV) (inner_norm_real_norm IW) setT f).1 smooth) Logic.I.
  exact: continuous_comp (source x) (continuous_comp local (target (f x))).
have cont_p : continuous (fun z : X n => (p z : X m)).
  apply: (@metric_fixed_lipschitz_continuous R (X n) (X m) _ 1 ler01)=> x y.
  rewrite !inner_metric_distanceE mul1r -(linB (hom_linear p)).
  exact: (@menne_projection_contract R m l T p q (mk2_8_2_projections_menne frame) (x-y)).1.
have cont_w := @continuous_smooth _ _ _ _ (IP m) (IP n) w (smooth_w 0%N).
have cont_S := @continuous_smooth _ _ _ _ (IP n) HP S (smooth_S 0%N).
have cont_same : continuous (fun F : inner_metric_space HP => (F : Y)).
  apply: (@metric_fixed_lipschitz_continuous R (inner_metric_space HP) Y _ 1 ler01)=> x y.
  by rewrite !inner_metric_distanceE mul1r euclidean_hilbert_hom_normE.
split.
- have same : (fun z : X n => (tangent (w (p z)) : Y))=(fun z : X n => (S (w (p z)) : Y)).
    by apply: funext=> z; rewrite S_value.
  rewrite same=> z.
  exact: continuous_comp (cont_p z) (continuous_comp (cont_w (p z))
    (continuous_comp (cont_S (w (p z))) (cont_same (S (w (p z)))))).
move=> z [parallel _].
have p_near : B (s/2) (p z).
  rewrite /metric_closed_ball /mkset inner_metric_distanceE sub0r inner_normN.
  by move: parallel; rewrite subr0 (mk2_8_2_projections_norms frame z).1.
have factor : s/2 < 4*s.
  have regroup : (4:R)*s*2 = 8*s by ring.
  rewrite ltr_pdivrMr ?ltr0n // regroup.
  by rewrite -{1}(mul1r s) ltr_pM2r ?s0 ?ltr1n.
split; first exact (le_lt_trans p_near factor).
have [D [diff fixed]] := actual_P _ p_near.
exact: (@mk2_9_14_comparison_uses_same_tangent_projector R m n setT p w (p z) D (P (p z))
  Logic.I smooth_w (fun y _ => section_w y) diff fixed).
Qed.

End DecayCutoffGraphTangent.

Section DecayCutoffComparisonDerivative.
Variables (R : realType) (m l : nat).
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation N d := (inner_norm (IP d)).
Local Notation GN d := (inner_norm_real_norm (IP d)).
Variable s : R.
Variables (u v : X m -> X l) (Dv : X m -> Hom (E m) (E l)).
Local Notation O := (@metric_open_ball R (X m) 0 s).
Local Notation B := (@metric_closed_ball R (X m) 0 (s/2)).
Local Notation U := [set x : X m | N m (x-0) < 32*s].
Local Notation Du := (@current_map_differential R m l U u).

Theorem mk2_9_14_cutoff_derivative_on_comparison_base :
  0 < s -> norm_class_all_orders (GN m) (GN l) U u ->
  (forall x, N m x <= 3*s/2 -> v x = u x) ->
  (forall x, has_norm_differential (N m) (N l) setT v x (Dv x)) ->
  forall x, B x -> Dv x = Du x.
Proof.
move=> s0 smooth agrees actual x near.
have half : s/2 < s.
  rewrite ltr_pdivrMr ?ltr0n // [s*2]mulrC.
  by rewrite -{1}(mul1r s) ltr_pM2r ?s0 ?ltr1n.
have x_O : O x := le_lt_trans near half.
have nested : O `<=` U.
  move=> y; rewrite /metric_open_ball /mkset metric_sym inner_metric_distanceE=> Hy.
  apply: lt_le_trans Hy _.
  by rewrite -{1}(mul1r s) ler_pM2r ?ler1n.
have coincide y : O y -> v y = u y.
  move=> Hy; apply: agrees.
  have norm_near : N m y < s by move: Hy; rewrite /metric_open_ball /mkset inner_metric_distanceE sub0r inner_normN.
  apply: le_trans (ltW norm_near) _.
  rewrite ler_pdivlMr ?ltr0n //.
  by rewrite [s*2]mulrC ler_pM2r ?ler_nat.
have interior := @elliptic_euclidean_ball_interior R m 0 s x x_O.
have cut_local := @norm_differential_restrict R (E m) (E l) (N m) (N l) setT O v x (Dv x)
  (fun _ _ => Logic.I) interior (actual x).
have raw_local := @norm_differential_restrict R (E m) (E l) (N m) (N l) U O u x (Du x)
  nested interior (@current_map_differential_actual R m l U u smooth x (nested x x_O)).
have cut_as_raw := @norm_differential_domain_agreement R (E m) (E l) (N m) (N l)
  (GN m) O v u x (Dv x) coincide cut_local.
exact: (@norm_differential_unique R (E m) (E l) (N m) (N l) (GN m) (GN l)
  O u x (Dv x) (Du x) cut_as_raw raw_local).
Qed.

End DecayCutoffComparisonDerivative.
