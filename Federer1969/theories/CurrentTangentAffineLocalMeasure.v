(** Federer (1969), 4.3.17(1), p. 457. The translated plane
    has locally finite actual Hausdorff measure, so 4.1.31
    applies to its class-one diffeomorphic image. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear AffineMaps EuclideanAffineSmooth
  GrassmannAbbreviations EuclideanInnerProduct RealNormUP NormMetric
  NormDifferentialUP NormRegularity NormClassZeroTopology NormOpenDomainLaws
  InnerNorm InnerMetric InnerOwnNormTopology HilbertFormCompactness
  EuclideanLinearJacobian EuclideanDistributionMeasureContext
  EuclideanLebesgueDimensions HausdorffMeasure MeasureUP MeasureBasic
  MeasurePushforward MeasureRestriction MeasureScaleIntegral
  CurrentTangentAffineJacobianAction.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentAffineLocalMeasure.
Variable R : realType.
Variables n m : nat.
Local Notation X i := (R_n R i).
Local Notation NX i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hNX i :=
  (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation XT i := (real_norm_metric_space (hNX i)).
Local Notation Full i := (@setT (X i)).
Local Notation hFull i := (fun (x : X i) (_ : True) =>
  @norm_full_domain_interior R (X i) (NX i) x).
Local Notation H := (@hausdorff_measure R (XT n) m).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Variables (i : Hom (X m) (X n)) (k : Hom (X n) (X m)).
Hypothesis hi : cancel i k.
Variable b : X n.
Local Notation f := (fun x : X m => b + i x).
Local Notation U := (f @` (Full m)).
Local Notation J := (@euclidean_linear_jacobian R m n m i).

(** Source for [current_tangent_affine_plane_locally_finite]:
    The original affine source plane has finite H^m on each compact test
    support, even though its whole H^m may be infinite. This supports
    Federer 4.3.17(1), pp. 457–458. *)
Lemma current_tangent_affine_plane_locally_finite : (m <= n)%N ->
  forall K : set (XT n), compact K -> (H (U `&` K) < +oo)%E.
Proof.
move=> hmn K hK.
pose g (y : X n) := k y - k b.
have hEq : cancel f g.
  by move=> x; rewrite /g (linD (hom_linear k)) (hi x)
    (addrC (k b) x) addrK.
have hg : is_affine_map g.
  have [h _ _ _] := @affine_isomorphism R (X n) (X m)
    (hom_as_linear k) (-k b).
  have e y : g y = -k b + k y by rewrite /g addrC.
  by move=> x y c d hcd; rewrite !e h.
have hG := @euclidean_affine_map_smooth R n m (Full n) (hFull n) g hg.
have hGC : continuous (g : XT n -> XT m).
  move=> x; exact: (@norm_class_zero_continuous_at R (X n) (X m)
    (NX n) (NX m) (hNX n) (hNX m) (Full n) g x
    (norm_class_continuous (hG 0%N)) Logic.I).
have hCompact := continuous_compact (continuous_subspaceT hGC) hK.
have hFin := @euclidean_distribution_measure_compact_finite R m (g @` K)
  hCompact.
have hSubset : f @^-1` K `<=` g @` K.
  move=> x hx; by exists (f x); last exact: hEq.
have hPre := @measure_mono R (XT m) Leb (euclidean_lebesgue_is_measure R m)
  _ _ hSubset.
have hPreFin := le_lt_trans hPre hFin.
rewrite inner_own_norm_hausdorff.
change ((measure_restrict (@hausdorff_measure R
  (inner_metric_space (@euclidean_inner_productP R n)) m) U) K < +oo)%E.
rewrite (@current_tangent_affine_jacobian_measure R n m i b hmn).
rewrite /measure_scale /measure_pushforward.
have hMu0 := measure_nonnegative (euclidean_lebesgue_is_measure R m) (f @^-1`
  K).
have hFinNum : Leb (f @^-1` K) \is a fin_num.
  by rewrite (ge0_fin_numE hMu0).
rewrite -(fineK hFinNum) -EFinM ltry.
by [].
Qed.
End CurrentTangentAffineLocalMeasure.
