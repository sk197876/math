(** Federer (1969), 4.3.20, pp. 460–461. Interchanging the
    spatial factors negates the difference and fixes the diagonal.
    Reflection of the target has determinant sign (-1)^n. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals topology bigop.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct NormOpenDomainLaws NormRegularity
  EuclideanBlockCoordinates EuclideanBlockLinearMaps EuclideanCartesianSwap EuclideanCartesianSwapLinear
  EuclideanLinearMaps ExteriorDeterminant NormDifferentialDirectional CurrentSpaces CurrentSupportGeometry CurrentDilation
  CurrentOpenIdentitySmooth CurrentEuclideanLinearSmooth CurrentProperSupport CurrentInvertibleMapProperSupport
  CurrentPushforwardSealed CurrentLipschitzPushforwardSmooth CurrentLipschitzLocalSupportAgreement
  CurrentAmbientProperProductSwap FlatCurrentsUP LipschitzUP LipschitzBasic MapSliceSmoothLimit
  CurrentIntersectionMaps.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentIntersectionSwapMaps.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable n : nat.
Local Notation M := (n+n)%N.
Local Notation X i := (R_n R i).
Local Notation N i := (inner_norm (@euclidean_inner_productP R i)).
Local Notation hN i := (inner_norm_real_norm (@euclidean_inner_productP R i)).
Local Notation XT i := (real_norm_metric_space (hN i)).
Local Notation Full i := (@setT (X i)).
Local Notation hFull i := (fun x : X i => fun _ : True => @norm_full_domain_interior R (X i) (N i) x).
Local Notation Range i := (fun (_ : X i) (_ : True) => (Logic.I : True)).
Local Notation C i d := (@current_space R h2 i (Full i) (hFull i) d).
Local Notation Loc i d := (@is_locally_flat_current R h2 i d (Full i) (hFull i)).
Local Notation f := (@current_intersection_difference R n).
Local Notation g := (@current_intersection_diagonal R n).
Local Notation G := (@euclidean_cartesian_swap_map R n n).
Local Notation H := (@current_dilation_map R n (-1)).
Local Notation hG := (@euclidean_cartesian_swap_smooth R n n (Full M) (hFull M)).
Local Notation hI := (@current_open_identity_smooth R M (Full M) (hFull M)).
Local Notation lp i j F hF := (@map_slice_smooth_local_lipschitz R i j (Full i) F hF).
Local Notation hGP k Z := (@current_ambient_swap_support_proper R h2 n n k Z).
Local Notation Push k Z := (@CurrentPushforward.value R h2 M M k (Full M) (Full M)
  (hFull M) (hFull M) Z G (Range M) hG (hGP k Z)).

(** Source for [intersection_reflection_inverse]: negation in
    the interchange of Federer 4.3.20, p. 460, is involutive. *)
Lemma intersection_reflection_inverse : cancel H H.
Proof. by move=> x; rewrite !current_dilation_mapE !scaleN1r opprK. Qed.

(** Source for [intersection_reflection_distance]: the target
    negation in Federer 4.3.20, p. 460, preserves each distance. *)
Lemma intersection_reflection_distance (x y : XT n) : mdist (H x : XT n) (H y) = mdist x y.
Proof.
rewrite !real_norm_metric_distanceE !current_dilation_mapE -scalerBr.
by rewrite (real_seminorm_scale (hN n).1) normrN1 mul1r.
Qed.

(** Source for [intersection_reflection_lip]: the target negation
    of Federer 4.3.20, p. 460, has Lipschitz bound one. *)
Lemma intersection_reflection_lip : @is_metric_lipschitz R (XT n) (XT n) (Full n) H.
Proof.
apply: (@metric_lipschitz_of_bound R (XT n) (XT n) _ H 1).
by split; [exact: ler01|move=> x y _ _; rewrite intersection_reflection_distance mul1r].
Qed.

(** Source for [intersection_reflection_sign]: determinant sign
    for the negated difference in Federer 4.3.20, p. 460. *)
Lemma intersection_reflection_sign x (D : Hom (X n) (X n)) :
  has_norm_differential (N n) (N n) (Full n) H x D ->
  Num.sg (@euclidean_det R n (hom_as_linear D)) = (-1:R)^+n.
Proof.
move=> hD.
have hL := @current_euclidean_linear_differential R n n (@current_dilation_hom R n (-1))
  (Full n) (hFull n) x Logic.I.
have eD := norm_differential_unique (hN n) (hN n) hD hL.
rewrite eD.
pose A := @euclidean_diagonal_map R n (fun _ => -1).
have e : euclidean_det (hom_as_linear (@current_dilation_hom R n (-1))) = euclidean_det A.
  rewrite /euclidean_det; apply: det_ext=> v.
  rewrite hom_as_linearE -/(H v) current_dilation_mapE.
  by apply/ffunP=> i; rewrite /A /= /euclidean_diagonal !ffunE.
by rewrite e /A euclidean_diagonal_det prodr_const card_ord sgrX sgrN1.
Qed.

(** Source for [intersection_swap_difference]: interchange of the
    two coordinates in Federer 4.3.20, p. 460, negates x-y. *)
Lemma intersection_swap_difference w : f (G w) = H (f w).
Proof.
change ((@euclidean_first_block_map R n n) (G w) - (@euclidean_last_block_map R n n) (G w) = H (f w)).
by rewrite euclidean_cartesian_swap_first euclidean_cartesian_swap_last current_dilation_mapE scaleN1r opprB.
Qed.

Local Lemma intersection_swap_diagonal x : G (g x)=g x.
Proof.
rewrite current_intersection_diagonalE.
change (euclidean_cartesian_swap (euclidean_block_join (x,x)) = euclidean_block_join (x,x)).
by rewrite /euclidean_cartesian_swap euclidean_block_joinK.
Qed.

(** Source for [intersection_swap_supported_slice]: the block swap
    fixes the diagonal carrier in Federer 4.3.20, p. 460. The
    support agreement is 4.1.15, pp. 371–373. *)
Lemma intersection_swap_supported_slice d (Z : C M d) :
  Loc M d Z -> (forall w, @current_support R h2 M (Full M) (hFull M) d Z w -> f w=0) -> Push d Z = Z.
Proof.
move=> hZ hSupp.
have hProper : @is_current_proper_on_support R h2 M M d (Full M) (hFull M) (Full M)
    Z id (Range M).
  apply: (@current_invertible_map_proper_on_support R h2 M M d (Full M) (Full M) (hFull M)
    Z id id (Range M) (Range M))=> //.
  exact: norm_class_continuous (hI 0%N).
have he w : @current_support R h2 M (Full M) (hFull M) d Z w -> G w=id w.
  move=> hw.
  have hD : (g @` setT) w by rewrite -current_intersection_kernel_diagonal; exact: hSupp w hw.
  by move: hD=> [x _ <-]; exact: intersection_swap_diagonal.
have hEqual := @current_lipschitz_local_support_agreement R h2 M M d (Full M) (Full M) (hFull M) (hFull M)
  G id (Range M) (Range M) (lp M M G hG) (lp M M id hI) Z hZ (hGP d Z) hProper he.
rewrite (@current_lipschitz_pushforward_smooth R h2 M M d (Full M) (Full M) (hFull M) (hFull M)
  G (Range M) (lp M M G hG) hG Z hZ (hGP d Z))
  (@current_lipschitz_pushforward_smooth R h2 M M d (Full M) (Full M) (hFull M) (hFull M)
  id (Range M) (lp M M id hI) hI Z hZ hProper) in hEqual.
by rewrite current_support_proper_identity_pushforward in hEqual.
Qed.
End CurrentIntersectionSwapMaps.
