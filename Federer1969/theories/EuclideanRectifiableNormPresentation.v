(** General topology supporting Federer (1969),
    4.1.28, p. 385: the original
    Hausdorff rectifiable carrier is unchanged between
    the Euclidean inner metric and its
    norm presentation. Reuse the actual identity
    isometry and the Lipschitz-image theorem of
    3.2.14, p. 252. *)
From mathcomp Require Import boolp all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerOwnNormTopology
  LipschitzUP RectifiableSetUP HausdorffMeasure FiniteMeasureRectifiableImages.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [euclidean_rectifiable_norm_presentation]:
    the actual carrier rectifiability in
    4.1.28(4), p. 385, is available
    in the norm metric used by its
    current space. Neither the carrier nor
    its Hausdorff outer measure changes. *)
Theorem euclidean_rectifiable_norm_presentation (R : realType) n m
    (B : set (R_n R n)) :
  let IT := inner_metric_space (@euclidean_inner_productP R n) in
  let NT := real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)) in
  let H := @hausdorff_measure R IT m in
  @is_measure_m_rectifiable R IT H m B ->
  @is_measure_m_rectifiable R NT H m B.
Proof.
move=> IT NT H hRect.
have hIdentity : @is_metric_lipschitz R IT NT B (fun x => x).
  exists 1%R; split; first exact: ltr01.
  split; first exact: ler01.
  move=> x y _ _.
  change (inner_norm (@euclidean_inner_productP R n) (x-y) <=
    1*inner_norm (@euclidean_inner_productP R n) (x-y)).
  by rewrite mul1r.
have hImage := @hausdorff_measure_rectifiable_lipschitz_image R IT NT m B
  (fun x => x) hIdentity hRect.
rewrite image_id in hImage.
have hMeasures : @hausdorff_measure R NT m = H.
  apply: funext => A.
  exact: (@inner_own_norm_hausdorff R (R_n R n) (@euclidean_inner_product R n)
    (@euclidean_inner_productP R n) m A).
by rewrite hMeasures in hImage.
Qed.
