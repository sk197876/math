(** Federer (1969), 4.1.31, pp. 389, 391:
    the standard orientation of R^n restricts
    to every open subset. Its Hausdorff
    measure is locally finite by 2.10.35,
    p. 197. These are the original
    inputs for the C1 image theorem;
    no connectedness of the open subset
    or global finite measure is required. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient RealNormUP NormMetric
  InnerNorm InnerMetric InnerOwnNormTopology HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading FiniteCoordinates FiniteExteriorPowers
  CurrentCoefficientNorms EuclideanSubmanifoldUP SubmanifoldOpenRestriction
  SubmanifoldOrientationUP SubmanifoldOrientationOpenRestriction
  StandardEuclideanOrientation EuclideanHausdorffLebesgue
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  HausdorffMeasure MeasureUP MeasureBasic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section TopOrientationGeometry.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (@setT X).
Local Notation top := (e_lambda (@coordinate_basis R n) (ord_tuple n)).
Local Notation VT := (real_norm_metric_space (@current_vector_mass_real_norm R h2 n n)).

(** Source for [euclidean_top_norm_hausdorff_lebesgue]:
    the exact all-set equality of 2.10.35,
    p. 197, in the norm topology
    of the currents used in 4.1.31,
    pp. 389 and 391. *)
Theorem euclidean_top_norm_hausdorff_lebesgue (A : set X) :
  @hausdorff_measure R XT n A=@euclidean_lebesgue_measure R n A.
Proof.
rewrite inner_own_norm_hausdorff.
exact: (@euclidean_hausdorff_spherical_lebesgue R n A).1.
Qed.

(** Source for [euclidean_top_local_hausdorff_finite]:
    the local finiteness required by
    4.1.31(1), p. 389, for a
    full-dimensional Euclidean subset. It follows
    from 2.10.35 and the preceding
    compact finiteness of Lebesgue measure. *)
Theorem euclidean_top_local_hausdorff_finite (A : set X) :
  forall K : set XT, compact K ->
    (@hausdorff_measure R XT n (A `&` K)< +oo)%E.
Proof.
move=> K hK.
rewrite euclidean_top_norm_hausdorff_lebesgue.
apply: (le_lt_trans (@measure_mono R X (@euclidean_lebesgue_measure R n)
  (euclidean_lebesgue_is_measure R n) (A `&` K) K _)
  (@euclidean_distribution_measure_compact_finite R n K hK)).
by move=> x hx; exact hx.2.
Qed.

(** Source for [euclidean_open_top_submanifold]:
    an open part of standard R^n
    is the original full-dimensional class-one
    submanifold of 4.1.31, p. 391,
    by the locality of 3.1.19(1), p. 231. *)
Theorem euclidean_open_top_submanifold (hPositive : (0<n)%N)
    (A : set X) :
  @open XT A -> @is_euclidean_submanifold R n n 1%N A.
Proof.
move=> hA.
have hFull := (@standard_euclidean_orientable R h2 n hPositive).2.1.
have h := @euclidean_submanifold_open_restriction R n n 1%N Full A hFull hA.
by rewrite setTI in h.
Qed.

(** Source for [euclidean_open_standard_orienting_field]:
    the usual orientation on R^n in
    4.1.31, p. 391, restricted to
    any actual open subset. *)
Theorem euclidean_open_standard_orienting_field (A : set X) :
  @open XT A ->
  @is_submanifold_orienting_field R h2 n n A
    (fun _ : set_type (A : set XT)=>(top : VT)).
Proof.
move=> hA.
have h := @submanifold_orientation_restriction_laws R h2 n n Full A
  (fun _ : set_type (Full : set XT)=>(top : VT)) hA
  (@standard_euclidean_orienting_field R h2 n).
change (@is_submanifold_orienting_field R h2 n n (Full `&` A)
  (fun _ : set_type ((Full `&` A) : set XT)=>(top : VT))) in h.
by rewrite setTI in h.
Qed.
End TopOrientationGeometry.
