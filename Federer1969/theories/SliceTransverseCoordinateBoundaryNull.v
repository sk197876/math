(** Federer (1969), 4.3.11, p. 449: the exceptional boundary
    of the coordinate slice has zero measure on the vertical
    fibre. Apply the Lipschitz Hausdorff inequality of 2.10.11,
    p. 176, twice, and 2.10.35, p. 197, in the vertical space. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  FiniteCoordinates NormFiniteLinearBound EuclideanBlockCoordinates EuclideanBlockLinearMaps
  EuclideanLebesgueDimensions EuclideanHausdorffLebesgue HausdorffMeasure
  HausdorffRestrictedLipschitz MeasureUP MeasureBasic MeasureAlmostBasic LipschitzUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [slice_transverse_coordinate_boundary_null]:
    pull the null exceptional set in Federer 4.3.11, p. 449,
    back to the last coordinate domain of the transverse chart. *)
Theorem slice_transverse_coordinate_boundary_null (R : realType) N n k
    (z : R_n R n) (Phi : R_n R N->R_n R (n+k))
    (B : set (R_n R (n+k))) (A : set (R_n R N))
    (L : R) :
  @is_metric_lipschitz_bound R
    (inner_metric_space (@euclidean_inner_productP R N))
    (inner_metric_space (@euclidean_inner_productP R (n+k))) setT Phi L ->
  @hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R N)) k A=0%E ->
  (forall v, B (@euclidean_block_join R n k (z,v)) ->
    (Phi @` A) (@euclidean_block_join R n k (z,v))) ->
  @euclidean_lebesgue_measure R k [set v | B (@euclidean_block_join R n k (z,v))]=0%E.
Proof.
move=> hLip hA hIn.
pose I a := inner_metric_space (@euclidean_inner_productP R a).
pose X a := R_n R a.
pose NX a := inner_norm (@euclidean_inner_productP R a).
pose hNX a := inner_norm_real_norm (@euclidean_inner_productP R a).
pose q := @euclidean_last_block_map R n k.
have hImg := @hausdorff_lipschitz_on_bound R (I N) (I (n+k)) setT Phi L k A hLip (subsetT A).
have hImg0 : @hausdorff_measure R (I (n+k)) k (Phi @` A)=0%E.
  rewrite hA mule0 in hImg.
  by apply/eqP; rewrite eq_le hImg (measure_nonnegative (@hausdorff_measure_is_measure R (I (n+k)) k)).
have [c [hc hC]] := @norm_finite_linear_bounded R (X (n+k)) (X k) (NX (n+k)) (NX k)
  (hNX (n+k)) (hNX k) (n+k) (@coordinate_basis R (n+k)) (@coordinate_basisP R (n+k)) q.
have hQ : @is_metric_lipschitz_bound R (I (n+k)) (I k) setT q c.
  split; first exact: hc.
  move=> a b _ _; rewrite !inner_metric_distanceE -(linB (hom_linear q)).
  exact: hC.
have hImgK := @hausdorff_lipschitz_on_bound R (I (n+k)) (I k) setT q c k (Phi @` A) hQ (subsetT _).
have hImgK0 : @hausdorff_measure R (I k) k (q @` (Phi @` A))=0%E.
  rewrite hImg0 mule0 in hImgK.
  by apply/eqP; rewrite eq_le hImgK (measure_nonnegative (@hausdorff_measure_is_measure R (I k) k)).
pose S := [set v : I k | B (@euclidean_block_join R n k (z,v))].
have hSub : S `<=` q @` (Phi @` A).
  move=> v hv; exists (@euclidean_block_join R n k (z,v)); first exact: hIn v hv.
  exact: (congr1 snd (@euclidean_block_joinK R n k (z,v))).
rewrite -(@euclidean_hausdorff_spherical_lebesgue R k S).1.
exact: (@measure_null_subset R (I k) (@hausdorff_measure R (I k) k)
  (@hausdorff_measure_is_measure R (I k) k) _ _ hSub hImgK0).
Qed.
