(** Federer (1969), 4.3.16, p. 456. The ordinary translation
    followed by dilation is the actual proper smooth image by
    the one map x ↦ r · (x − b). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals topology.
From Federer Require Import
  Hom TensorUP GrassmannAbbreviations EuclideanInnerProduct
  EuclideanAdditiveGroup
  AffineMaps EuclideanAffineSmooth RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormRegularity NormClassZeroTopology InnerNorm
  HilbertFormCompactness LipschitzUP LipschitzBasic CurrentSpaces
  CurrentProperSupport CurrentPushforwardSealed
  CurrentPushforwardDataIndependence CurrentTranslations CurrentDilation
  CurrentSplitMapProperSupport CurrentTangentRescaling
  CurrentTangentProperComposition.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentRescalingMap.
Variable R : realType.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation hi := (fun (_ : X) (_ : True) => (Logic.I : True)).
Variable b : X.
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation s := (fun x : X => r *: (x-b)).

(** Source for [current_tangent_rescale_map_smooth]:
    The affine rescaling in 4.3.17, p. 457, is smooth on the whole ambient
    space. *)
Lemma current_tangent_rescale_map_smooth : norm_class_all_orders hNX hNX Full s.
Proof.
apply: (@euclidean_affine_map_smooth R n n Full hFull).
have [hTr _ _ _] := @affine_isomorphism R X X (@linear_id R X) (-b).
have e : (fun x : X => x-b) = (fun x : X => -b + @linear_id R X x).
  apply: funext=> x; by rewrite /= addrC.
have hA : is_affine_map (fun x : X => x-b) by rewrite e.
exact: (@affine_map_scale R X X r (fun x : X => x-b) hA).
Qed.

(** Source for [current_tangent_rescale_map_local]:
    The affine rescaling in 4.3.17, p. 457, is locally Lipschitz. *)
Lemma current_tangent_rescale_map_local :
  @is_locally_metric_lipschitz R XT XT Full s.
Proof.
have hLip : @is_metric_lipschitz_bound R XT XT Full s r.
  split; first exact: ltW hr.
  move=> x y _ _; rewrite !real_norm_metric_distanceE -scalerBr.
  by rewrite !opprB addrA subrK inner_normZ (ger0_norm (ltW hr)).
exact: metric_lipschitz_is_local (metric_lipschitz_of_bound hLip).
Qed.

Hypothesis h2 : (1 + 1 : R) != 0.
Variable k : nat.
Local Notation C := (@current_space R h2 n Full hFull k).
Local Notation Proper T f :=
  (@is_current_proper_on_support R h2 n n k Full hFull Full T f hi).

(** Source for [current_tangent_rescale_map_proper]:
    The affine rescaling in 4.3.17, p. 457, is proper on the original
    current support. *)
Lemma current_tangent_rescale_map_proper (T : C) : Proper T s.
Proof.
pose g (y : X) := b + r^-1 *: y.
have hG : norm_class_all_orders hNX hNX Full g.
  apply: (@euclidean_affine_map_smooth R n n Full hFull).
  have [h _ _ _] := @affine_isomorphism R X X
    (hom_as_linear (@current_dilation_hom R n r^-1)) b.
  move=> x y c d hcd.
  have e z : g z = b + @current_dilation_hom R n r^-1 z.
    by rewrite /g -current_dilation_mapE.
  by rewrite !e h.
have hSC : continuous (s : XT -> XT).
  move=> x; exact: (@norm_class_zero_continuous_at R X X NX NX hNX hNX
    Full s x (norm_class_continuous (current_tangent_rescale_map_smooth 0%N))
    Logic.I).
apply: (@current_split_map_proper_on_support R h2 n n k Full Full hFull
  T s g hi hi _ hSC (norm_class_continuous (hG 0%N)))=> x _.
by rewrite /g scalerA mulVf ?(lt0r_neq0 hr) ?scale1r // addrC subrK.
Qed.
Arguments current_tangent_rescale_map_proper : clear implicits.

(** Source for [current_tangent_rescale_proper_image]:
    The actual scale map of 4.3.16 is the composition of the ordinary
    translation and ordinary dilation already used for T. This supports
    Federer 4.3.17(1), pp. 457–458. *)
Theorem current_tangent_rescale_proper_image (T : C) :
  @current_tangent_rescale R h2 n k b r hr T =
  @CurrentPushforward.value R h2 n n k Full Full hFull hFull T s hi
    current_tangent_rescale_map_smooth (current_tangent_rescale_map_proper T).
Proof.
pose t := @euclidean_translation R n (-b).
pose d := @current_dilation_map R n r.
have e : (fun x : X => d (t x)) = s.
  apply: funext=> x; by rewrite /d /t current_dilation_mapE
  /euclidean_translation addrC.
have hC : norm_class_all_orders hNX hNX Full (fun x => d (t x)).
  by rewrite e; exact: current_tangent_rescale_map_smooth.
have hP : Proper T (fun x => d (t x)).
  by rewrite e; exact: (current_tangent_rescale_map_proper T).
pose S := @current_translation_pushforward R h2 n k (-b) T.
have eI : @current_dilation_image R n r = hi := Prop_irrelevance _ _.
have hDP : Proper S d.
  rewrite -eI; exact: (@current_dilation_proper R h2 n k r hr S).
have eDP : @current_dilation R h2 n k r hr S =
    @CurrentPushforward.value R h2 n n k Full Full hFull hFull S d hi
      (@current_dilation_smooth R n r) hDP.
  exact: current_pushforward_data_independent.
have h := @current_tangent_proper_compose R h2 n n n k T t d
  (@current_translation_smooth R n (-b)) (@current_dilation_smooth R n r) hC
  (@current_translation_proper R h2 n k (-b) T) hP hDP.
rewrite /current_tangent_rescale -/S eDP h.
clear h.
move: hC hP; rewrite e => hC hP.
exact: current_pushforward_data_independent.
Qed.
End CurrentTangentRescalingMap.
