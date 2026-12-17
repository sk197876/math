(** Federer (1969), 4.3.16, p. 456: comparable positive
    blowup scales yield the same oriented tangent cone. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric NormDifferentialUP InnerNorm
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  NormOpenDomainLaws CurrentSpaces CurrentDilation DeformationTheoremDilation
  CurrentTangentLocalFlat CurrentTangentRescaling CurrentOrientedCone
  CurrentTangentSequence CurrentTangentScaleComposition CurrentTangentDilationContinuity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentComparableScales.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation N := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) => @norm_full_domain_interior R X N x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation Dil t ht T := (@current_dilation R h2 n m t ht T).
Local Notation Rescale b r hr T := (@current_tangent_rescale R h2 n m b r hr T).
Local Notation Seq := (@is_current_local_flat_sequence_limit R h2 n m).
Local Notation Cone := (@is_oriented_current_cone R h2 n m).

(** Source for [current_tangent_scales_comparable]: the relative
    growth condition in Federer 4.3.16, p. 456. Eventual positive
    lower and finite upper bounds on the ratios express the two
    strict bounds on their lower and upper limits. *)
Definition current_tangent_scales_comparable (r s : nat -> R) : Prop :=
  exists (a b : R) (J : nat), 0 < a /\ forall j, (J <= j)%N ->
    a <= s j / r j <= b.

(** Source for [federer_4_3_16_comparable_scales]: the
    comparable-scale assertion in Federer 4.3.16, p. 456.
    Apply the dilation of ratio s_j/r_j to the local flat error. *)
Theorem federer_4_3_16_comparable_scales (T Q : C) (x : X)
    (r s : nat -> R) (hr : forall j, 0 < r j) (hs : forall j, 0 < s j) :
  current_tangent_scales_escape r ->
  Seq (fun j => Rescale x (r j) (hr j) T) Q ->
  Cone Q ->
  current_tangent_scales_comparable r s ->
  current_tangent_scales_escape s /\ Seq (fun j => Rescale x (s j) (hs j) T) Q.
Proof.
move=> hEscape hLimit hCone [a [b [K [ha hBounds]]]].
split.
- move=> L hL.
  have [I hI] := hEscape (L/a) (divr_gt0 hL ha).
  exists (maxn I K)=> j; rewrite geq_max=> /andP [hjI hjK].
  have /andP [hal _] := hBounds j hjK.
  have hLr := hI j hjI.
  rewrite ler_pdivrMr // in hLr.
  rewrite ler_pdivlMr // in hal.
  rewrite mulrC in hLr.
  exact: le_trans hLr hal.
- move=> W hW hC delta hd.
  have [V [eta [hV [hVC [he hNear]]]]] :=
    @current_dilation_near_uniform R h2 n m W delta a b hC hd ha.
  have [I hI] := hLimit V hV hVC eta he.
  exists (maxn I K)=> j; rewrite geq_max=> /andP [hjI hjK].
  have /andP [hLo hHi] := hBounds j hjK.
  pose t := s j/r j.
  have ht : 0 < t := divr_gt0 (hs j) (hr j).
  have h := hNear (Rescale x (r j) (hr j) T - Q) t ht hLo hHi (hI j hjI).
  rewrite current_dilation_subtract (hCone t ht) in h.
  have hE : Dil t ht (Rescale x (r j) (hr j) T) = Rescale x (s j) (hs j) T.
    rewrite /current_tangent_rescale current_dilation_compose.
    apply: deformation_dilation_congr.
    by rewrite /t divfK ?gt_eqF.
  by rewrite hE in h.
Qed.
End CurrentTangentComparableScales.
