(** Federer (1969), 4.2.10, p. 408: "P = 0 because M(P) <= eps^m while
    4.2.5 shows that M(P) is an integral multiple of (2 eps)^m".  The
    chain P of the deformation theorem 4.2.9, p. 406, lies in the dilated
    skeleton mu_eps[W'_m] and its boundary in mu_eps[W'_(m-1)] (mu_eps is
    the dilation of 4.2.8, p. 405).  The image of P under mu_(1/eps)
    (4.1.14, p. 370, for the Lipschitz map mu_(1/eps)) is an integral
    current in W'_m with boundary in W'_(m-1) (4.1.24, p. 380) and mass at
    most eps^(-m) M(P) (4.1.14, p. 371); the scale one gap of
    IntegralIsoperimetricCubeGap.v shows that this image is zero when
    M(P) < (2 eps)^m, and P is its image under mu_eps. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness InnerMetric
  GrassmannAbbreviations EuclideanInnerProduct AffineMaps LipschitzUP
  SmoothCompactSet CurrentDomain CurrentSpaces CurrentBoundary
  CurrentMassSealed CurrentMassBasic FlatCurrentsUP NormalCurrentsUP
  IntegralCurrentClassesUP IntegralCurrentUnionInclusions
  RectifiableCurrentApproximationUP RectifiableCurrentPushforward
  CurrentLipschitzCompactImage CurrentFlatLipschitzPushforwardSealed
  CurrentFlatLipschitzPushforwardBasic CurrentFlatLipschitzPushforwardBoundary
  CurrentFlatLipschitzComposition CurrentFlatIdentityPushforward
  CurrentFlatLipschitzSupportAgreement CurrentFlatPushforwardZero
  CurrentNormalLipschitzMassBound CurrentLocallyFlatBoundary
  CurrentDilation FlatBoxRigidityBox CubicalSkeleton
  IntegralIsoperimetricCubeGap.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section IsoperimetricDilation.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables k n : nat.
Local Notation m := k.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation FullX := (fun _ : X => True).
Local Notation hFullX := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C j := (@current_space R h2 n FullX hFullX j).
Local Notation spt j := (@current_support R h2 n FullX hFullX j).
Local Notation bd j := (@current_boundary R h2 n j FullX hFullX).
Local Notation M j := (@CurrentMass.value R h2 n j FullX hFullX).
Local Notation Flat j := (@is_flat_current R h2 n j FullX hFullX).
Local Notation mu e := (@current_dilation_map R n e).

(** Source for [isoperimetric_dilation_affine]: supporting lemma; the
    dilation mu_e(x) = e x of Federer 4.2.8, p. 405, is an affine map in
    the sense of 2.7.16, p. 133; used for 4.2.10, p. 408. *)
Lemma isoperimetric_dilation_affine e : is_affine_map (mu e).
Proof.
move=> v w a b _; rewrite !current_dilation_mapE scalerDr !scalerA.
by rewrite [e * a]mulrC [e * b]mulrC.
Qed.

(** Source for [isoperimetric_dilation_lipschitz]: supporting lemma; for
    e >= 0 the dilation mu_e of Federer 4.2.8, p. 405, has Lipschitz
    constant e, |e x - e y| = e |x - y|; used for the mass estimate of
    4.1.14, p. 371, in 4.2.10, p. 408. *)
Lemma isoperimetric_dilation_lipschitz e (A : set X) : 0 <= e ->
  @is_metric_lipschitz_bound R XT XT A (mu e) e.
Proof.
move=> he; split=> // x y _ _.
rewrite !real_norm_metric_distanceE !current_dilation_mapE -scalerBr.
by rewrite (real_seminorm_scale hNX.1) ger0_norm.
Qed.

Local Notation hImage := (fun (x : X) (_ : True) => Logic.I).
Local Notation hLocal e :=
  (@flat_box_affine_local R n n (mu e) (isoperimetric_dilation_affine e)).
Local Notation Push j e :=
  (@CurrentFlatLipschitzPushforward.value R h2 n n j FullX FullX hFullX
    hFullX (mu e) hImage (hLocal e)).

(** Source for [isoperimetric_dilation_inverse]: supporting lemma;
    mu_e# mu_(1/e)# P = P for e > 0 and a flat current P, by the
    composition rule of Federer 4.1.14, p. 371, since
    mu_e o mu_(1/e) is the identity (4.2.8, p. 405); used for 4.2.10,
    p. 408. *)
Lemma isoperimetric_dilation_inverse j e (P : C j) (hP : Flat j P) :
  0 < e -> Push j e (Push j e^-1 P hP)
    (proj1 (@CurrentFlatLipschitzPushforward.laws R h2 n n j FullX FullX
      hFullX hFullX (mu e^-1) hImage (hLocal e^-1) P hP)) = P.
Proof.
move=> he.
rewrite -(@current_flat_lipschitz_pushforward_composition R h2 n n n j
  FullX FullX FullX hFullX hFullX hFullX (mu e^-1) (mu e) hImage hImage
  (hLocal e^-1) (hLocal e) P hP).
have hIdLocal := @flat_box_affine_local R n n (fun x => x)
  (linear_affine_map idfun).
rewrite -[RHS](@current_flat_lipschitz_identity_pushforward R h2 n j
  FullX hFullX hImage hIdLocal P hP).
apply: current_flat_lipschitz_support_agreement=> x _.
rewrite !current_dilation_mapE scalerA mulfV ?scale1r //.
by rewrite gt_eqF.
Qed.

(** Source for [isoperimetric_dilation_integral]: supporting lemma; the
    image of an integral current under the Lipschitz map mu_e is
    integral, Federer 4.1.24, p. 380 ("f# R_(m,K) is contained in
    R_(m,f(K))") with the boundary formula of 4.1.14, p. 371; used for
    4.2.10, p. 408. *)
Lemma isoperimetric_dilation_integral e (P : C m) (hP : Flat m P) :
  is_integral_current P -> is_integral_current (Push m e P hP).
Proof.
move=> [K hK].
have [hRP hRB] : @is_rectifiable_current_supported_in R h2 n m FullX hFullX
    K P /\ @is_rectifiable_current_supported_in R h2 n k FullX hFullX K
    (bd k P) := hK.
have hB : Flat k (bd k P) := flat_current_boundary hP.
exists (@current_lipschitz_compact_image R n n FullX FullX hFullX (mu e)
  hImage (hLocal e) K); split.
  exact: rectifiable_current_lipschitz_pushforward hRP.
rewrite (@current_flat_lipschitz_pushforward_boundary R h2 n n k FullX FullX
  hFullX hFullX (mu e) hImage (hLocal e) P hP hB).
exact: rectifiable_current_lipschitz_pushforward hRB.
Qed.

(** Source for [isoperimetric_dilated_skeleton_gap]: supporting theorem;
    an integral current P of positive dimension m with
    spt P in mu_eps[W'_m], spt boundary P in mu_eps[W'_(m-1)] and
    M(P) < (2 eps)^m is zero.  Federer 4.2.10, p. 408: "P = 0 because
    M(P) <= eps^m while 4.2.5 shows that M(P) is an integral multiple of
    (2 eps)^m"; here the image of P under mu_(1/eps) is zero by the scale
    one gap [cubical_skeleton_integral_mass_gap]. *)
Theorem isoperimetric_dilated_skeleton_gap (eps : R) (P : C m) :
  0 < eps -> is_integral_current P ->
  spt m P `<=` [set eps *: x | x in cubical_skeleton n m] ->
  spt k (bd k P) `<=` [set eps *: x | x in cubical_skeleton n k] ->
  (M m P < ((2 * eps) ^+ m)%:E)%E -> P = 0.
Proof.
move=> heps hI hS hB hM.
have hN := integral_current_is_normal hI.
have [hP hPM] := normal_current_is_flat_finite_mass hN.
have hBP : Flat k (bd k P) := flat_current_boundary hP.
have hinv : 0 < eps^-1 by rewrite invr_gt0.
have hP'0 : Push m eps^-1 P hP = 0.
  have hBack x : (exists2 y, cubical_skeleton n m y & eps *: y = x) ->
      cubical_skeleton n m (mu eps^-1 x).
    case=> y hy <-; rewrite current_dilation_mapE scalerA mulVf ?scale1r //.
    by rewrite gt_eqF.
  have hBack' x : (exists2 y, cubical_skeleton n k y & eps *: y = x) ->
      cubical_skeleton n k (mu eps^-1 x).
    case=> y hy <-; rewrite current_dilation_mapE scalerA mulVf ?scale1r //.
    by rewrite gt_eqF.
  apply: cubical_skeleton_integral_mass_gap.
  - exact: isoperimetric_dilation_integral hI.
  - move=> y /current_flat_lipschitz_pushforward_support [x hx <-].
    exact: hBack (hS x hx).
  - rewrite (@current_flat_lipschitz_pushforward_boundary R h2 n n k FullX
      FullX hFullX hFullX (mu eps^-1) hImage (hLocal eps^-1) P hP hBP).
    move=> y /current_flat_lipschitz_pushforward_support [x hx <-].
    exact: hBack' (hB x hx).
  - have [K hK] := hP.
    have hImg := (@CurrentFlatLipschitzPushforward.laws R h2 n n m FullX
      FullX hFullX hFullX (mu eps^-1) hImage (hLocal eps^-1) P hP).2 K hK.
    have hBound := @current_flat_lipschitz_image_mass_bound R h2 n n m FullX
      FullX hFullX hFullX (mu eps^-1) hImage (hLocal eps^-1) K P _ _ hK hPM
      hImg (isoperimetric_dilation_lipschitz _ (ltW hinv)).
    apply: le_lt_trans hBound _.
    have [a [ha0 hPa]] := current_finite_mass_value hPM.
    rewrite hPa -EFinM lte_fin; rewrite hPa lte_fin in hM.
    have hx : 0 < eps^-1 ^+ m := exprn_gt0 m hinv.
    rewrite -(ltr_pM2l hx) in hM.
    by rewrite -exprMn mulrCA mulVf ?mulr1 // gt_eqF in hM.
have h0F : Flat m 0.
  rewrite -hP'0; exact: (proj1 (@CurrentFlatLipschitzPushforward.laws R h2
    n n m FullX FullX hFullX hFullX (mu eps^-1) hImage (hLocal eps^-1) P hP)).
rewrite -(isoperimetric_dilation_inverse hP heps).
rewrite (@current_flat_lipschitz_pushforward_congruence R h2 n n m FullX
  FullX hFullX hFullX (mu eps) hImage (hLocal eps) _ 0 _ h0F hP'0).
exact: current_flat_lipschitz_pushforward_zero.
Qed.

End IsoperimetricDilation.
