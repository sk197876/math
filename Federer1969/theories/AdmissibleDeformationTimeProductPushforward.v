(** Federer (1969), 4.1.14, p. 371, with 4.1.11, p. 366, and 4.1.8,
    pp. 360-361: the interval product commutes with Lipschitz images,
        [0,1] x f#T = (1_R x f)#([0,1] x T),
    for every flat current T on an open Z and every locally Lipschitz
    f mapping Z into an open V.  Federer uses this naturality tacitly,
    e.g. for [0,1] x Q rectifiable when Q is rectifiable (4.1.24,
    p. 380).  Let K be a flat index of T.  Smooth f near K by
    globally smooth maps g_i with a common global Lipschitz constant
    and g_i(W) contained in V for an open neighbourhood W of K
    (4.1.2, pp. 346-347, 2.10.43, p. 201); restrict T to W, where both
    images are unchanged (4.1.14, p. 371), and apply Federer's limit
    argument on W (AdmissibleDeformationTimeProductLimit.v). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormRegularity InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct EuclideanCartesianMap LipschitzUP
  OpenLocalLipschitzCompact SmoothCompactSet CurrentSpaces FlatCurrentsUP
  FlatCurrentFinite
  CurrentSupportGeometry CurrentOpenRestriction CurrentFlatOpenRestriction
  CurrentLipschitzCompactImage CurrentApproximationOpenRestriction
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzSourceNeighbourhood
  CurrentCartesianDomain CurrentCartesianProductSealed CurrentHomotopyUP
  CurrentHomotopyDomain CurrentHomotopyTimeSegment CurrentCompactTimeCylinder
  CurrentFlatTimeCylinder CurrentFlatTimeProductImageNeighbourhood
  AdmissibleDeformationTimeProductSmoothing AdmissibleDeformationTimeProductMap
  AdmissibleDeformationTimeProductLimit.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [current_time_product_flat]: [0,1] x T is flat if T
    is flat, Federer 4.1.12, p. 369 (product of a normal and a flat
    current), as used for the interval products of 4.1.14,
    pp. 371-372. *)
Lemma current_time_product_flat (R : realType) (h2 : (1 + 1 : R) != 0)
    n p (A : set R) (hA : @is_homotopy_parameter_interval R A)
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (T : @current_space R h2 n U hU p) :
  @is_flat_current R h2 n p U hU T ->
  @is_flat_current R h2 (1 + n)%N (1 + p)%N
    (@current_homotopy_product_domain R n A U)
    (@current_cartesian_domain_open R 1%N n
      (@current_homotopy_time_domain R A) U
      (@current_homotopy_time_domain_open R A hA) hU)
    (@CartesianCurrentProduct.value R h2 1%N n 1%N p
      (@current_homotopy_time_domain R A) U
      (@current_homotopy_time_domain_open R A hA) hU
      (@current_homotopy_time_segment R A hA h2) T).
Proof.
move=> [K hK].
exists (@current_compact_time_cylinder R n A U hA K).
exact: (@flat_current_time_cylinder R h2 n p A U hA hU K T hK).
Qed.

Section TimeProductPushforward.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable A : set R.
Hypothesis hA : @is_homotopy_parameter_interval R A.
Variables d nu p : nat.
Local Notation X := (R_n R d).
Local Notation Y := (R_n R nu).
Local Notation Line := (R_n R 1%N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R d)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R nu)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation hNY :=
  (inner_norm_real_norm (@euclidean_inner_productP R nu)).
Local Notation hNZ :=
  (inner_norm_real_norm (@euclidean_inner_productP R (1 + d)%N)).
Local Notation hNW :=
  (inner_norm_real_norm (@euclidean_inner_productP R (1 + nu)%N)).
Local Notation AT := (@current_homotopy_time_domain R A).
Local Notation hAT := (@current_homotopy_time_domain_open R A hA).
Local Notation S0 := (@current_homotopy_time_segment R A hA h2).
Variables (Z : set X) (V : set Y).
Hypothesis hZ : forall x, Z x -> norm_domain_interior NX Z x.
Hypothesis hV : forall y, V y -> norm_domain_interior NY V y.
Arguments hZ : clear implicits.
Local Notation AZ := (@current_homotopy_product_domain R d A Z).
Local Notation AV := (@current_homotopy_product_domain R nu A V).
Local Notation hAZ := (@current_cartesian_domain_open R 1%N d AT Z hAT hZ).
Local Notation hAV := (@current_cartesian_domain_open R 1%N nu AT V hAT hV).
Variable f : X -> Y.
Hypothesis hImage : forall x, Z x -> V (f x).
Arguments hImage : clear implicits.
Hypothesis hLocal : @is_locally_metric_lipschitz R
  (real_norm_metric_space hNX) (real_norm_metric_space hNY) Z f.
Local Notation F :=
  (@euclidean_cartesian_map R 1%N d 1%N nu (fun t : Line => t) f).

(** Source for [current_time_product_lipschitz_pushforward]:
    [0,1] x f#T = (1_R x f)#([0,1] x T) for flat T and locally
    Lipschitz f, Federer 4.1.14, p. 371, with 4.1.11, p. 366, and
    4.1.8, pp. 360-361.  The proofs of the image, local Lipschitz
    and flatness conditions of the right side are arbitrary; they
    are supplied by [current_time_product_map_image],
    [current_time_product_map_local_lipschitz] and
    [current_time_product_flat]. *)
Theorem current_time_product_lipschitz_pushforward
    (T : @current_space R h2 d Z hZ p)
    (hT : @is_flat_current R h2 d p Z hZ T)
    (hImageF : forall z, AZ z -> AV (F z))
    (hLocalF : @is_locally_metric_lipschitz R (real_norm_metric_space hNZ)
      (real_norm_metric_space hNW) AZ F)
    (hFlatP : @is_flat_current R h2 (1 + d)%N (1 + p)%N AZ hAZ
      (@CartesianCurrentProduct.value R h2 1%N d 1%N p AT Z hAT hZ S0 T)) :
  @CartesianCurrentProduct.value R h2 1%N nu 1%N p AT V hAT hV S0
    (@CurrentFlatLipschitzPushforward.value R h2 d nu p Z V hZ hV
      f hImage hLocal T hT) =
  @CurrentFlatLipschitzPushforward.value R h2 (1 + d)%N (1 + nu)%N
    (1 + p)%N AZ AV hAZ hAV F hImageF hLocalF
    (@CartesianCurrentProduct.value R h2 1%N d 1%N p AT Z hAT hZ S0 T)
    hFlatP.
Proof.
have [K hK] := hT.
have [L [hL hBound]] := @norm_open_local_lipschitz_compact R X Y NX NY
  hNX hNY Z f (smooth_compact_carrier K) hZ hLocal (smooth_compact_is_compact K)
  (smooth_compact_in_domain K).
have hImageK x (hx : smooth_compact_carrier K x) : V (f x).
  exact: hImage x (smooth_compact_in_domain K x hx).
have [W [g hg]] := @current_global_smooth_approximation_exists R d nu Z V
  hZ hV K f L hBound hImageK.
pose hW := global_smooth_domain_open hg.
pose hKW := global_smooth_domain_contains hg.
pose hWZ := global_smooth_domain_inside hg.
pose KW := @current_compact_index_in_open R d Z W K hKW.
pose S := @current_open_restriction R h2 d p W Z hW hZ hWZ T.
have hSK : @is_flat_current_supported_in R h2 d p W hW KW S.
  exact: (@flat_current_open_restriction R h2 d p Z W hZ hW hWZ K hKW T hK).
have hS : @is_flat_current R h2 d p W hW S by exists KW.
have hSupport : @current_support R h2 d Z hZ p T `<=` W.
  move=> x hx.
  exact: hKW _ (@flat_current_supported_support R h2 d p Z hZ K T hK x hx).
have hCompact := @flat_supported_current_compact R h2 d p Z hZ K T hK.
pose hImageW := fun x (hx : W x) => hImage x (hWZ x hx).
pose hLocalW := @metric_local_lipschitz_domain_restriction R
  (real_norm_metric_space hNX) (real_norm_metric_space hNY) Z W f hWZ hLocal.
pose AW := @current_homotopy_product_domain R d A W.
pose hAW := @current_cartesian_domain_open R 1%N d AT W hAT hW.
have hAWZ : AW `<=` AZ by move=> z hz; exact: conj hz.1 (hWZ _ hz.2).
pose hImageFW := fun z (hz : AW z) => hImageF z (hAWZ z hz).
pose hLocalFW := @metric_local_lipschitz_domain_restriction R
  (real_norm_metric_space hNZ) (real_norm_metric_space hNW) AZ AW F hAWZ
  hLocalF.
have hFlatPW := @current_time_product_flat R h2 d p A hA W hW S hS.
have hSource := @current_flat_lipschitz_pushforward_open_restriction R h2
  d nu p Z W V hZ hW hV hWZ f hImage hLocal T hT hSupport hS.
have hCore := @current_time_product_lipschitz_pushforward_approximation R h2
  A hA d nu p W V hW hV f hImageW hLocalW KW S hSK g L
  (global_smooth_bound_nonnegative hg) (global_smooth_class hg)
  (global_smooth_image hg) (global_smooth_lipschitz hg)
  (global_smooth_uniform hg) hS hImageFW hLocalFW hFlatPW.
have hTarget := @current_flat_time_product_image_neighbourhood R h2 d
  (1 + nu)%N p A A Z W AV hA hA hZ hW hAV (fun t ht => ht) hWZ F hImageF
  hImageFW
  hLocalF hLocalFW T hCompact hSupport hFlatP hFlatPW.
by rewrite hSource hCore hTarget.
Qed.
End TimeProductPushforward.
