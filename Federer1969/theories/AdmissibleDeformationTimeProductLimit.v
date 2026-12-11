(** Federer (1969), 4.1.14, pp. 370-371, with 4.1.11, p. 366: the
    interval product commutes with Lipschitz images,
    [0,1] x f#T = (1_R x f)#([0,1] x T), when f is approximated near
    a flat index K of T by globally smooth maps g_i with a common
    global Lipschitz constant and g_i(W) contained in V.  Federer's
    limit argument: (1_R x g_i)#([0,1] x T) = [0,1] x g_i#T
    (4.1.11, p. 366) converges weakly to (1_R x f)#([0,1] x T) by the
    definition of 4.1.14, p. 370, applied to the smooth sequence
    1_R x g_i near [0,1] x K, and converges in a flat norm to
    [0,1] x f#T by 4.1.12, p. 369; weak limits are unique. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormRegularity InnerNorm HilbertFormCompactness GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct EuclideanCartesianMap LipschitzUP
  SmoothCompactSet SmoothCompactNeighbourhoods SmoothClassOpenRestriction
  SmoothLipschitzDifferentialRestriction CurrentSpaces FlatCurrentsUP
  CurrentLipschitzCompactImage CurrentCompactLipschitzPushforwardUP
  CurrentFlatLipschitzPushforwardUP CurrentFlatLipschitzPushforwardSealed
  CurrentSmoothApproximationUP CurrentCompactPushforwardAlgebra
  CurrentLipschitzImageOriginalApproximation CurrentWeakSequenceLimit
  CurrentFlatSequenceLimitUP CurrentFlatSequenceLimits
  CurrentCartesianDomain CurrentCartesianProductSealed CurrentHomotopyUP
  CurrentHomotopyDomain CurrentHomotopyTimeSegment CurrentCompactTimeCylinder
  CurrentFlatTimeCylinder AdmissibleDeformationTimeProductMap
  AdmissibleDeformationTimeProductSmooth.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section TimeProductLimit.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable A : set R.
Hypothesis hA : @is_homotopy_parameter_interval R A.
Variables n nu p : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R nu).
Local Notation Line := (R_n R 1%N).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R nu)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY :=
  (inner_norm_real_norm (@euclidean_inner_productP R nu)).
Local Notation hNZ :=
  (inner_norm_real_norm (@euclidean_inner_productP R (1 + n)%N)).
Local Notation hNW :=
  (inner_norm_real_norm (@euclidean_inner_productP R (1 + nu)%N)).
Local Notation AT := (@current_homotopy_time_domain R A).
Local Notation hAT := (@current_homotopy_time_domain_open R A hA).
Local Notation S0 := (@current_homotopy_time_segment R A hA h2).
Variables (W : set X) (V : set Y).
Hypothesis hW : forall x, W x -> norm_domain_interior NX W x.
Hypothesis hV : forall y, V y -> norm_domain_interior NY V y.
Local Notation AW := (@current_homotopy_product_domain R n A W).
Local Notation AV := (@current_homotopy_product_domain R nu A V).
Local Notation hAW := (@current_cartesian_domain_open R 1%N n AT W hAT hW).
Local Notation hAV := (@current_cartesian_domain_open R 1%N nu AT V hAT hV).
Local Notation Time f :=
  (@euclidean_cartesian_map R 1%N n 1%N nu (fun t : Line => t) f).
Local Notation Product T := (@CartesianCurrentProduct.value R h2 1%N n 1%N p
  AT W hAT hW S0 T).
Local Notation ImageProduct Q := (@CartesianCurrentProduct.value R h2 1%N nu
  1%N p AT V hAT hV S0 Q).
Variable f : X -> Y.
Hypothesis hImage : forall x, W x -> V (f x).
Hypothesis hLocal : @is_locally_metric_lipschitz R
  (real_norm_metric_space hNX) (real_norm_metric_space hNY) W f.
Variable K : smooth_compact_set hNX W.
Variable T : @current_space R h2 n W hW p.
Hypothesis hTK : @is_flat_current_supported_in R h2 n p W hW K T.
Variables (g : nat -> X -> Y) (L : R).
Hypothesis hL : 0 <= L.
Hypothesis hClass : forall i, norm_class_all_orders hNX hNY setT (g i).
Hypothesis hImageG : forall i x, W x -> V (g i x).
Hypothesis hLipschitz : forall i x y, NY (g i x - g i y) <= L * NX (x - y).
Hypothesis hUniform : forall eta : R, 0 < eta -> exists N : nat,
  forall i : nat, (N <= i)%N -> forall x, smooth_compact_carrier K x ->
    NY (g i x - f x) < eta.

(** Source for [current_time_product_lipschitz_pushforward_approximation]:
    [0,1] x f#T = (1_R x f)#([0,1] x T), Federer 4.1.14, p. 371,
    with 4.1.11, p. 366, by the limit argument of 4.1.14, p. 370,
    for globally smooth approximations g_i of f near K. *)
Theorem current_time_product_lipschitz_pushforward_approximation
    (hT : @is_flat_current R h2 n p W hW T)
    (hImageF : forall z, AW z -> AV (Time f z))
    (hLocalF : @is_locally_metric_lipschitz R (real_norm_metric_space hNZ)
      (real_norm_metric_space hNW) AW (Time f))
    (hFlatP : @is_flat_current R h2 (1 + n)%N (1 + p)%N AW hAW
      (Product T)) :
  ImageProduct (@CurrentFlatLipschitzPushforward.value R h2 n nu p W V hW hV
    f hImage hLocal T hT) =
  @CurrentFlatLipschitzPushforward.value R h2 (1 + n)%N (1 + nu)%N (1 + p)%N
    AW AV hAW hAV (Time f) hImageF hLocalF (Product T) hFlatP.
Proof.
pose Kc := @current_compact_time_cylinder R n A W hA K.
have hPK := @flat_current_time_cylinder R h2 n p A W hA hW K T hTK.
have hApproxF := @current_time_product_smooth_approximation R n nu A hA
  W V hW K f g L hL hClass hImageG hLipschitz hUniform.
have hApprox : @is_current_smooth_approximation R n nu W V K f g.
  constructor.
  - exact: hImageG.
  - move=> i; exact: (@smooth_class_open_restriction R X Y NX NY hNX hNY
      setT W (g i) (fun _ _ => Logic.I) hW (hClass i)).
  - exists L; split; first exact: hL.
    move=> i x hx.
    exact: (@smooth_global_lipschitz_differential_restriction R n nu
      (g i) L W hL (hClass i) (hLipschitz i) hW x
      (smooth_compact_in_domain K x hx)).
  - exact: hUniform.
pose Q := @CurrentFlatLipschitzPushforward.value R h2 n nu p W V hW hV
  f hImage hLocal T hT.
have hQ := (@CurrentFlatLipschitzPushforward.laws R h2 n nu p W V hW hV
  f hImage hLocal T hT).2 K hTK.
pose FP := @CurrentFlatLipschitzPushforward.value R h2 (1 + n)%N (1 + nu)%N
  (1 + p)%N AW AV hAW hAV (Time f) hImageF hLocalF (Product T) hFlatP.
have hFP := (@CurrentFlatLipschitzPushforward.laws R h2 (1 + n)%N
  (1 + nu)%N (1 + p)%N AW AV hAW hAV (Time f) hImageF hLocalF (Product T)
  hFlatP).2 Kc hPK.
have hWeak := @current_lipschitz_image_original_approximation_weak R h2
  (1 + n)%N (1 + nu)%N (1 + p)%N AW AV hAW hAV (Time f) hImageF hLocalF
  Kc (Product T) hPK FP hFP (fun i => Time (g i)) hApproxF.
pose fK := @current_lipschitz_compact_image R n nu W V hW f hImage hLocal K.
have [E hE] := @smooth_compact_neighbourhood_exists R Y NY hNY nu
  (@coordinate_basis R nu) (@coordinate_basisP R nu) V hV fK.
have hInside x (hx : smooth_compact_carrier K x) :
    norm_domain_interior NY (smooth_compact_carrier E) (f x).
  by apply: hE; exists x.
have hFlat := @current_lipschitz_image_original_approximation_flat R h2
  n nu p W V hW hV f hImage hLocal K T hTK Q hQ g hApprox E hInside.
have [E2 hProduct] := @current_time_product_flat_factor_limit R h2 A hA
  nu p V hV E _ Q hFlat.
pose hTc := @flat_supported_current_compact R h2 n p W hW K T hTK.
pose hPc := @flat_supported_current_compact R h2 (1 + n)%N (1 + p)%N AW hAW
  Kc (Product T) hPK.
have hSequence : (fun i => @current_compact_map_pushforward R h2 (1 + n)%N
    (1 + nu)%N AW AV hAW hAV (Time (g i))
    (current_smooth_approximation_image hApproxF i)
    (current_smooth_approximation_class hApproxF i) (1 + p)%N (Product T)
    hPc) =
  (fun i => ImageProduct (@current_compact_map_pushforward R h2 n nu W V
    hW hV (g i) (current_smooth_approximation_image hApprox i)
    (current_smooth_approximation_class hApprox i) p T hTc)).
  apply: funext => i.
  exact: (@current_time_product_approximation_pushforward R h2 A hA n nu p
    W V hW hV (g i) (hClass i) (current_smooth_approximation_image hApprox i)
    (current_smooth_approximation_class hApprox i)
    (current_smooth_approximation_image hApproxF i)
    (current_smooth_approximation_class hApproxF i) T hTc hPc).
rewrite hSequence in hWeak.
have hWeakProduct := @current_flat_sequence_limit_weak R h2 (1 + nu)%N
  (1 + p)%N AV hAV E2 _ _ hProduct.
exact: (@current_weak_sequence_limit_unique R h2 (1 + nu)%N (1 + p)%N AV hAV
  _ _ _ hWeakProduct hWeak).
Qed.
End TimeProductLimit.
