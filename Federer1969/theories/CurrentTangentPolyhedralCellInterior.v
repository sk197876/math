(** Federer (1969), 4.3.17(1), p. 457. A polyhedral cell is
    an injectively parameterized affine plane near almost every
    point of its support. Rank-deficient images have null support. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import
  Hom ModuleQuotient AffineMaps AffineSubspaceSpace GrassmannAbbreviations
  GrassmannSubspaces EuclideanInnerProduct FiniteCoordinates RealNormUP
  NormMetric NormDifferentialUP NormOpenDomainLaws NormFiniteLinearBound
  InnerNorm InnerMetric HilbertFormCompactness LipschitzUP LinearRankUP
  LinearRankAtLeast LinearFullRank FiniteSourceLinearRank
  EuclideanInjectiveRetraction HausdorffMeasure NullLipschitzArea MeasureUP
  MeasureAlmostUP MeasureAlmostBasic CurrentSpaces CurrentSupportGeometry
  CompactAffineImageSupport EuclideanRestrictedCompactSupport
  PolyhedralConvexCellDefinitions CurrentTangentPolyhedralCells
  CurrentTangentPolyhedralInterior
  SubspaceSums.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentPolyhedralCellInterior.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j : nat.
Local Notation m := j.+1.
Local Notation X i := (R_n R i).
Local Notation NX i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hNX i :=
  (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation IT i := (inner_metric_space (@euclidean_inner_productP R i)).
Local Notation Full i := (@setT (X i)).
Local Notation hFull i := (fun (x : X i) (_ : True) =>
  @norm_full_domain_interior R (X i) (NX i) x).
Local Notation spt := (@current_support R h2 n (Full n) (hFull n) m).
Local Notation H i := (@hausdorff_measure R (IT i) m).
Variable W : set (X m).
Hypothesis hW : is_compact_polyhedral_region W.
Variable f : X m -> X n.
Hypothesis hf : is_affine_map f.
Local Notation S := (@polyhedral_oriented_cell_image R h2 n m W hW.1 f hf).
Local Notation L := (@HomMap R (X m) (X n) (affine_linear_part f)
  (introT (asboolP _) (@affine_linear_part_linear R (X m) (X n) f hf))).

(** Source for [current_tangent_cell_affine_support]:
    An oriented cell in the proof of 4.3.17(1), p. 457, is supported in the
    range of its affine parametrization. *)
Lemma current_tangent_cell_affine_support : spt S `<=` f @` W.
Proof.
move=> y hy.
have [x hx <-] := current_join_affine_current_support hy.
exists x; last reflexivity.
exact: (@compact_euclidean_restricted_support R h2 m W _ hW.1 x hx).
Qed.

(** Source for [current_tangent_cell_affine_difference]:
    Differences under the affine cell parametrization in 4.3.17(1), p. 457,
    equal its linear part on source differences. *)
Lemma current_tangent_cell_affine_difference x y : f x - f y = L (x-y).
Proof. by rewrite linearB /= /affine_linear_part opprB addrA subrK. Qed.

(** Source for [current_tangent_cell_affine_lipschitz]:
    The affine cell parametrization of 4.3.17(1), p. 457, carries Hausdorff-
    null sets to Hausdorff-null sets. *)
Lemma current_tangent_cell_affine_lipschitz : exists c : R,
  @is_metric_lipschitz_bound R (IT m) (IT n) setT f c.
Proof.
have [c [hc hB]] := @norm_finite_linear_bounded R (X m) (X n)
  (NX m) (NX n) (hNX m) (hNX n) m
  (@coordinate_basis R m) (@coordinate_basisP R m) L.
exists c; split; first exact hc.
move=> x y _ _; rewrite !inner_metric_distanceE
  current_tangent_cell_affine_difference; exact: hB.
Qed.

(** Source for [current_tangent_cell_singular_support_null]:
    The rank-deficient original cell is carried by an affine plane of
    dimension strictly less than its current degree. This supports Federer
    4.3.17(1), pp. 457–458. *)
Lemma current_tangent_cell_singular_support_null :
  ~ injective L -> H n (spt S) = 0%E.
Proof.
move=> hNot.
have [r [hRank hr]] := @finite_source_linear_rank_exists R (X m) (X n) L m
  (@coordinate_basis R m) (@coordinate_basisP R m).
have hrm : (r < m)%N.
  rewrite ltnNge; apply/negP=> hmr; apply: hNot.
  apply: (@linear_full_rankP R (X m) (X n) m
    (@coordinate_basis R m) (@coordinate_basisP R m) L).1.
  exact: (@linear_rank_at_leastP R (X m) (X n) L r m hRank).2 hmr.
pose P := f @` (Full m).
pose V := @GrassmannSubspace R (X n) r
  (range_subspace (hom_as_linear L)) hRank.
have hPlane : @is_affine_subspace_dim R (X n) r P.
  exists (f 0),V.
  apply/seteqP; split=> y.
  - move=> [x _ <-]; by exists x.
  move=> [x hx]; exists x; first exact: I.
  change (y - f 0 = f x - f 0) in hx.
  have e := congr1 (fun z => z + f 0) hx.
  by rewrite !subrK in e.
have hNull := @current_tangent_lower_affine_plane_null R n r m P hrm hPlane.
apply: (measure_null_subset (@hausdorff_measure_is_measure R (IT n) m) _ hNull).
move=> y hy; have [x _ <-] := @current_tangent_cell_affine_support y hy.
by exists x.
Qed.

(** Source for [current_tangent_cell_interior_almost]:
    At a point in the full-measure part of its support, the original cell
    has an injective affine parameterization by a point in the interior of
    the defining compact region. This supports Federer 4.3.17(1), pp.
    457–458. *)
Theorem current_tangent_cell_interior_almost :
  measure_almost_everywhere_on (H n) (spt S) [set y : IT n |
    exists x : X m, exists i : Hom (X m) (X n),
    exists k : Hom (X n) (X m), [/\ y = f x,
    norm_domain_interior (NX m) W x, cancel i k &
    forall z, f z = y + i (z-x)]].
Proof.
case: (pselect (injective L))=> hI; last first.
  apply: (@measure_null_subset R (IT n) (H n)
    (@hausdorff_measure_is_measure R (IT n) m) _ (spt S) _
    (current_tangent_cell_singular_support_null hI)).
  by move=> y [hy _].
have [k [_ hk]] := euclidean_injective_bounded_left_inverse hI.
pose A := W `\` (norm_domain_interior (NX m) W).
have hA : H m A = 0%E := @current_tangent_polyhedral_region_interior R j W hW.
have [c hc] := current_tangent_cell_affine_lipschitz.
have hN := @null_hausdorff_lipschitz_image R (IT m) (IT n) f c m A hc hA.
apply: (@measure_null_subset R (IT n) (H n)
  (@hausdorff_measure_is_measure R (IT n) m) _ (f @` A) _ hN).
move=> y [hy hNo].
have [x hx eX] := @current_tangent_cell_affine_support y hy.
exists x; last exact eX.
split; first exact hx.
move=> hInt; apply: hNo.
exists x, L, k; constructor.
- exact: esym eX.
- exact hInt.
- exact hk.
move=> z.
by rewrite -eX -current_tangent_cell_affine_difference addrC subrK.
Qed.
End CurrentTangentPolyhedralCellInterior.
