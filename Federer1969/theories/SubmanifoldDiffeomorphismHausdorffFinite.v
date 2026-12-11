(** Federer (1969), 4.1.31, p. 391:
    the original local Hausdorff finiteness
    passes to f(B). The actual
    inverse gives a compact source
    carrier; the preceding compact Lipschitz
    and Hausdorff image bounds give
    finiteness in the target. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP
  NormClassOneUP NormRegularity NormDiffeomorphismUP
  NormClassOneCompactLipschitz LipschitzUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  HausdorffMeasure HausdorffRestrictedLipschitz MeasureUP MeasureBasic
  SubmanifoldDiffeomorphismDomain.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [submanifold_diffeomorphism_local_hausdorff_finite]:
    the target orientation current in
    4.1.31, p. 391, has
    the same local finiteness requirement
    already used to define its
    source in (1), p. 389.
    No global finite-mass or uniform
    Lipschitz bound is assumed. *)
Theorem submanifold_diffeomorphism_local_hausdorff_finite
    (R : realType) n m (U V B : set (R_n R n))
    (f g : R_n R n -> R_n R n)
    (hD : is_norm_diffeomorphism
      (inner_norm_real_norm (@euclidean_inner_productP R n))
      (inner_norm_real_norm (@euclidean_inner_productP R n)) U V f g 1%N)
    (hBU : B `<=` U) :
  (forall K : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n))),
    compact K -> K `<=` U ->
    (@hausdorff_measure R (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n))) m (B `&` K)< +oo)%E) ->
  forall K : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n))),
    compact K -> K `<=` V ->
    (@hausdorff_measure R (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n))) m ((f @` B) `&` K)< +oo)%E.
Proof.
move=> hFinite K hK hKV.
pose X := R_n R n.
pose NX := inner_norm (@euclidean_inner_productP R n).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R n).
pose XT := real_norm_metric_space hNX.
pose H := @hausdorff_measure R XT m.
have [hPreCompact hPreU] := @norm_diffeomorphism_inverse_compact R n U V f g hD K hK hKV.
have hSourceFinite := hFinite (g @` K) hPreCompact hPreU.
have hClass := (@norm_class_firstP R X X NX NX hNX hNX U f).1
  (norm_diffeomorphism_forward_class hD).
have hLip := @norm_class_one_compact_lipschitz R X X NX NX hNX hNX
  U (g @` K) f hClass hPreU hPreCompact.
have [L [hL hLBound]] := hLip.
have hBound := @hausdorff_lipschitz_on_bound R XT XT (g @` K) f L m
  (B `&` (g @` K)) hLBound (fun x hx => hx.2).
have hImage : f @` (B `&` (g @` K))=(f @` B) `&` K.
  apply/seteqP; split=> y.
  - move=> [x [hxB [z hz hZX]] <-]; split; first by exists x.
    rewrite -hZX (@norm_diffeomorphism_right_inverse R X X NX NX hNX hNX
      U V f g 1%N hD z (@hKV z hz)); exact hz.
  - move=> [[x hxB hXY] hyK].
    exists x; last exact hXY.
    split; first exact hxB.
    exists y; first exact hyK.
    rewrite -hXY; exact: (@norm_diffeomorphism_left_inverse R X X NX NX
      hNX hNX U V f g 1%N hD x (@hBU x hxB)).
rewrite hImage in hBound.
have hNumbers : H (B `&` (g @` K)) \is a fin_num.
  rewrite (ge0_fin_numE (measure_nonnegative (@hausdorff_measure_is_measure R XT m) _)).
  exact hSourceFinite.
apply: (le_lt_trans hBound).
change (((L ^+ m)%R%:E * H (B `&` (g @` K))) < +oo)%E.
rewrite -(fineK hNumbers) -EFinM.
exact: ltry.
Qed.
