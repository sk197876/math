(** Federer (1969), 4.2.13, p. 410, as used in the modular theorem,
    4.2.26, p. 431. Bounded source subsets of the positive-weight
    domain retract into a finite union of compact m dimensional
    cubical images of finite Hausdorff measure. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP InnerNorm InnerNormInequalities HilbertFormCompactness
  GrassmannAbbreviations
  EuclideanInnerProduct InnerMetric EuclideanLebesgueHaar LipschitzUP
  MetricLipschitzComposition CubicalSkeleton CubicalRetraction
  CubicalRetractionSymmetry CubicalSkeletonCurrentCover
  CubicalSkeletonCurrentChart CubicalSkeletonCurrentCell
  IntegralGeometricDeformationMap IntegralGeometricDeformationChoice
  HausdorffMeasure CompactLipschitzImageMass MeasureUP MeasureBasic
  MeasureFiniteIndexedMass.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuGeometricImageFinite.
Variable R : realType.
Variables n k : nat.
Local Notation m := (k.+1).
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation En := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Em := (inner_metric_space (@euclidean_inner_productP R m)).
Variables g gi : Hom X X.
Hypothesis hg : forall x, NX (g x) = NX x.
Hypothesis hgi : forall x, NX (gi x) = NX x.
Variable eps : R.
Hypothesis heps : 0 < eps.
Variable a : X.
Hypothesis hmn : (m < n)%N.
Local Notation Phi := (integral_geometric_chart g eps).
Local Notation Psi := (integral_geometric_unchart gi eps).
Local Notation v := (integral_geometric_weight g eps a m).
Local Notation F := (integral_geometric_retraction g gi eps a m).
Local Notation u := (@cubical_retraction_weight R n m).
Local Notation sigma := (@cubical_retraction R n m).
Local Notation H := (@hausdorff_measure R En m).

(** Source for [nu_deformation_integral_geometric_image_finite]:
    the same cubical cell cover as in the proof of 4.2.13, p. 410,
    with compact cells rather than their affine planes, and with
    Hausdorff finiteness by 2.10.11, p. 176. *)
Lemma nu_deformation_integral_geometric_image_finite (B : set X) rho :
  (forall x, B x -> NX x <= rho) -> (forall x, B x -> 0 < v x) ->
  (H (F @` B) < +oo)%E.
Proof.
move=> hB hV.
pose r := NX a + eps^-1 * rho + Num.sqrt n%:R.
have [q [e [_ [he hcov]]]] := cubical_closed_cells_enumeration m
  (@integral_geometric_closed_ball_compact R n 0 r).
pose W := @cubical_closed_unit_box R m.
pose L j (y : Em) : En := Psi (cubical_cube_chart (e j) y).
pose D j := L j @` W.
have hBox : @compact Em W :=
  @euclidean_closed_box_compact R m (fun _ => -1) (fun _ => 1).
have hLip j : @is_metric_lipschitz R Em En setT (L j).
  apply: (@metric_lipschitz_whole_composite R Em En En _ _).
  - exact: (cubical_cube_chart_inner_lipschitz (he j)).
  exact: (integral_geometric_unchart_inner_lipschitz hgi heps).
have hD j : (H (D j) < +oo)%E :=
  compact_lipschitz_image_finite_hausdorff_mass (hLip j) hBox.
have hm := @hausdorff_measure_is_measure R En m.
apply: le_lt_trans _ (measure_finite_indexed_union_finite_mass hm hD).
apply: (measure_mono hm)=> y [x hx <-].
have hux : 0 < u (a + Phi x).
  by rewrite -(integral_geometric_weight_pos g eps a hmn); exact: hV.
have hsk := federer_4_2_6_retraction_skeleton (ltnW hmn) hux.
have [z hz hzc] := cubical_skeleton_closed_cells (ltnW hmn) hsk.
have hK : NX (sigma (a + Phi x) - 0) <= r.
  rewrite subr0.
  have := inner_norm_triangle (@euclidean_inner_productP R n)
    (sigma (a + Phi x) - (a + Phi x)) (a + Phi x).
  rewrite subrK=> htri; apply: le_trans htri _.
  rewrite /r addrC; apply: lerD; last first.
    exact: federer_4_2_6_retraction_displacement.
  apply: le_trans (inner_norm_triangle (@euclidean_inner_productP R n) a _) _.
  rewrite lerD2l (integral_geometric_chart_norm hg heps).
  apply: ler_wpM2l; last exact: hB.
  by rewrite invr_ge0; exact: ltW heps.
have [j hj] := hcov z hz (ex_intro _ (sigma (a + Phi x)) (conj hK hzc)).
exists j; first exact: I.
move: hzc; rewrite -hj -(cubical_cube_chart_closed_image (he j)).
move=> [z' hz' hEq].
exists z'=> //.
change (Psi (cubical_cube_chart (e j) z') = Psi (sigma (a + Phi x))).
by rewrite hEq.
Qed.
End NuGeometricImageFinite.
