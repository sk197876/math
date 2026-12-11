(** Federer (1969), 4.1.31, p.391:
    the closure of the original bounded
    open Euclidean set is compact in
    the norm metric used by actual
    currents. Transfer the preceding Euclidean
    bounded-closure theorem through the identical
    inner-product and own-norm metrics. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness NormMetric CoveringFamilyUP
  MetricDiameterMaps MetricBoundedClosureLaws HomeomorphicImageClosure
  EuclideanDistributionMeasureContext.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section EuclideanNormBoundedClosure.
Variable R:realType.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation hInner:=(@euclidean_inner_productP R n).
Local Notation IT:=(inner_metric_space hInner).
Local Notation XT:=(real_norm_metric_space (inner_norm_real_norm hInner)).

(** Source for [euclidean_norm_metric_bounded_inner]:
    the original boundedness hypothesis of
    4.1.31, p.391, has the same
    meaning in the preceding Euclidean
    inner metric. Both distances are
    literally the norm of the difference. *)
Lemma euclidean_norm_metric_bounded_inner (A:set X):
  @metric_set_bounded R XT A -> @metric_set_bounded R IT A.
Proof.
move=>hBound.
have hNonexpanding (x y:XT):
    @mdist R IT (x:IT) (y:IT)<=@mdist R XT x y.
  exact:le_refl.
have hDiameter:=@extended_metric_diameter_nonexpanding R XT IT
  (fun x:XT=>(x:IT)) hNonexpanding A.
rewrite image_id in hDiameter.
exact:le_lt_trans hDiameter hBound.
Qed.

(** Source for [euclidean_norm_metric_bounded_closure_compact]:
    compactness of Clos A needed before
    applying submanifold constancy in 4.1.31,
    p.391. Empty A and dimension zero
    are retained; openness is unnecessary. *)
Theorem euclidean_norm_metric_bounded_closure_compact (A:set X):
  @metric_set_bounded R XT A -> @compact XT (@closure XT A).
Proof.
move=>hBound.
have hBoundInner:=euclidean_norm_metric_bounded_inner hBound.
have hCompactInner:=@euclidean_bounded_closure_compact R n A hBoundInner.
have hCompact:@compact XT ((fun x:IT=>(x:XT)) @` @closure IT A).
  apply:continuous_compact hCompactInner.
  exact:continuous_subspaceT (@euclidean_distribution_inner_to_norm R n).
have hClosure:=@homeomorphic_image_closure IT XT
  (fun x:IT=>(x:XT)) (fun x:XT=>(x:IT)) A
  (fun x=>erefl x) (fun x=>erefl x)
  (@euclidean_distribution_inner_to_norm R n)
  (@euclidean_distribution_norm_to_inner R n).
rewrite !image_id in hClosure.
by rewrite image_id -hClosure in hCompact.
Qed.

(** Source for [bounded_open_norm_boundary_compact]:
    the literal boundary Clos A minus A
    of the original open set in
    4.1.31, p.391, is compact. No
    connectedness or boundary regularity is
    required for this supporting fact. *)
Theorem bounded_open_norm_boundary_compact (A:set X):
  @open XT A -> @metric_set_bounded R XT A ->
  @compact XT (@closure XT A `\` A).
Proof.
move=>hOpen hBound.
exact:compact_closedI (euclidean_norm_metric_bounded_closure_compact hBound)
  (open_closedC hOpen).
Qed.
End EuclideanNormBoundedClosure.
