(** Federer (1969), 4.2.29, pp. 434–435. The real integration
    region is a union of components of the regular locus.
    Its closure within the current domain stays in the
    variety, and can meet the regular locus in U only in
    a selected component. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom ScalarRestriction ComplexScalarSealed
  FiniteCoordinates GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm InnerMetric HilbertFormCompactness
  HolomorphicCoordinateNorm ComplexNormUP StandardHermitian
  HermitianRealImaginary ComplexEuclideanCoordinates
  ComplexEuclideanCoordinateTopology HolomorphicVarietyGermUP
  HolomorphicSetNonemptyCentres HolomorphicSetDimension
  HolomorphicRegularLocusUP HolomorphicRegularLocusSealed
  HolomorphicSubmanifoldRealCoordinates AnalyticSubmanifoldUP
  EuclideanSubmanifoldUP SubmanifoldOpenRestriction SubmanifoldComponentsUnion
  ContinuousAtClosureValue InnerOwnNormTopology HausdorffMeasure MeasureBasic
  HolomorphicRegularLocusManifold HolomorphicVarietyCurrentMeasure.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolomorphicVarietyCurrentGeometry.
Variable R : realType.
Variables n m : nat.
Local Notation CX := (coordinate_space (ComplexScalars.C R) n).
Local Notation X := (R_n R (n+n)).
Local Notation cb := (hermitian_real_inner_product
  (@standard_hermitian_productP R n)).
Local Notation hNC := (complex_norm_real (@holomorphic_coordinate_norm_laws R
  n)).
Local Notation CT := (real_norm_metric_space hNC).
Local Notation hB := (@euclidean_inner_productP R (n+n)).
Local Notation hNX := (inner_norm_real_norm hB).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation XI := (inner_metric_space hB).
Local Notation unpair := (@complex_from_real_coordinate_hom R n).
Variables W U A S : set CX.
Hypothesis hA : @open CT A.
Hypothesis hU : @open CT U.
Hypothesis hSA : S `<=` A.
Hypothesis hAW : A `<=` W.
Hypothesis hUA : U `<=` A.
Hypothesis hS : @is_holomorphic_set_in R CX (inner_norm cb) hNC A S.
Hypothesis hDim : @holomorphic_set_dimension R n S = m.
Hypothesis hClU : W `&` @closure CT U `<=` A.
Local Notation WR := (unpair @^-1` W).
Local Notation UR := (unpair @^-1` U).
Local Notation AR := (unpair @^-1` A).
Local Notation SR := (unpair @^-1` S).
Local Notation L := (@HolomorphicRegularLocus.value R n m A S).
Local Notation LR := (unpair @^-1` L).
Local Notation M := (LR `&` UR).
Variable J : set X.
Hypothesis hJ : J `<=` M.
Local Notation B := (\bigcup_(a in J) @connected_component XT M a).
Local Notation Cl D := (@closure XT D).

(** Source for [holomorphic_regular_components_geometry]:
    the selected original components in Federer 4.2.29,
    p. 434 are an open submanifold of the regular locus and
    are closed relative to its part in U. *)
Lemma holomorphic_regular_components_geometry :
  @relatively_open_set XT LR B /\
  @is_euclidean_submanifold R (n+n) (m+m)%N 1%N B /\
  B `<=` M /\ M `&` Cl B `<=` B.
Proof.
have hReg := @holomorphic_regular_locus_manifold R n m A S.
have hRegR := analytic_submanifold_class_one
  (@holomorphic_submanifold_paired_real_coordinates R n m L hReg).
have hUR : @open XT UR := (@continuousP XT CT unpair).1
  (@complex_from_real_coordinate_hom_continuous R n) U hU.
have hM := @euclidean_submanifold_open_restriction R (n+n) (m+m)%N 1%N
  LR UR hRegR hUR.
have [O [hO e]] := @submanifold_components_union_relatively_open
  R (n+n) (m+m)%N 1%N M J hM.
have hBMO : B = LR `&` (UR `&` O) by rewrite e setIA.
split; first by exists (UR `&` O); split=> //; exact: openI hUR hO.
split.
- rewrite e; exact: (@euclidean_submanifold_open_restriction R
    (n+n) (m+m)%N 1%N M O hM hO).
split; first by rewrite e; move=> x [].
exact: (@submanifold_components_union_relative_closure R
  (n+n) (m+m)%N 1%N M J hM).
Qed.

(** Source for [holomorphic_regular_components_closure]: the
    closure bound on the support in Federer 4.2.29, p. 435,
    retaining the ambient set W. *)
Lemma holomorphic_regular_components_closure : WR `&` Cl B `<=` SR.
Proof.
have hBM := (@holomorphic_regular_components_geometry).2.2.1.
have hBSubU : B `<=` UR by move=> x hx; exact: (hBM x hx).2.
have hBSubS : B `<=` SR.
  move=> x hx; exact: ((@HolomorphicRegularLocus.laws R n m A S (unpair x)).1
    (hBM x hx).1).1.
move=> x [hxW hxB].
have hxU := @closureS XT B UR hBSubU x hxB.
have hCont := @complex_from_real_coordinate_hom_continuous R n.
have hxUC := @continuous_at_closure_closed_value XT CT unpair UR x
  (@closure CT U) (hCont x) (@closed_closure CT U)
  (fun y hy => @subset_closure CT U (unpair y) hy) hxU.
have hxA := @hClU (unpair x) (conj hxW hxUC).
apply: contrapT=> hxNot.
have [V [hV [hxV hVEmpty]]] := @holomorphic_set_outside_empty_neighbourhood
  R CX (inner_norm cb) hNC A S (unpair x) hS hxA hxNot.
have hVReal : @open XT (unpair @^-1` V) := (@continuousP XT CT unpair).1
  hCont V hV.
rewrite closureEnbhs in hxB.
have [y [hyB hyV]] := hxB B (unpair @^-1` V) (fun y hy => hy)
  (open_nbhs_nbhs (conj hVReal hxV)).
have hNonempty : (S `&` V) (unpair y) := conj (hBSubS y hyB) hyV.
by rewrite hVEmpty in hNonempty.
Qed.

(** Source for [holomorphic_regular_components_locally_finite]:
    the restriction of H^2m to the integration region in
    Federer 4.2.29, p. 434 is finite on compact subsets of W. *)
Lemma holomorphic_regular_components_locally_finite (K : set XT) :
  compact K -> K `<=` WR ->
  (@hausdorff_measure R XT (m+m)%N (B `&` K) < +oo)%E.
Proof.
move=> hK hKW.
pose D := K `&` Cl UR.
have hD : @compact XT D := compact_closedI hK (@closed_closure XT UR).
have hCont := @complex_from_real_coordinate_hom_continuous R n.
have hDSubA : D `<=` AR.
  move=> x [hxK hxU].
  have hxUC := @continuous_at_closure_closed_value XT CT unpair UR x
    (@closure CT U) (hCont x) (@closed_closure CT U)
    (fun y hy => @subset_closure CT U (unpair y) hy) hxU.
  exact: (@hClU (unpair x) (conj (hKW x hxK) hxUC)).
have hMass := @holomorphic_variety_paired_compact_mass R n A S hA hSA hS m
  D hDim hD hDSubA.
have hBM := (@holomorphic_regular_components_geometry).2.2.1.
rewrite inner_own_norm_hausdorff.
apply: le_lt_trans _ hMass.
apply: (@measure_mono R XI _ (@hausdorff_measure_is_measure R XI (m+m)%N)).
move=> x [hxB hxK].
have hxM := hBM x hxB.
split; first exact: conj hxK (@subset_closure XT UR x hxM.2).
exact: ((@HolomorphicRegularLocus.laws R n m A S (unpair x)).1 hxM.1).1.
Qed.
End HolomorphicVarietyCurrentGeometry.
