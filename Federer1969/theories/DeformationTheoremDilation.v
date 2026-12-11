(** Federer (1969), 4.2.9, p. 406, first sentence of the proof: "Since
    the general theorem is easily reduced to the special case eps = 1 by
    means of the map mu_eps, we assume that eps = 1."  This file
    supplies the properties of the images mu_e# T (4.2.8, p. 405) used
    in that reduction: linearity, commutation with the boundary, the
    mass formula M(mu_e# T) = e^m M(T), the support inclusion
    spt mu_e# T c mu_e(spt T), and the preservation of normal,
    rectifiable, integral, polyhedral and integral polyhedral currents.
    The image mu_e# T is A's [current_dilation] (CurrentDilation.v). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct AffineMaps VectorSetSum SmoothCompactSet
  LipschitzUP CurrentSpaces CurrentBoundary CurrentIntegrationCriterion
  CurrentMassSealed CurrentMassRepresentation
  NormalisedCurrentSealed NormalCurrentsUP FlatCurrentsUP MeasurePushforward
  MeasureScaleIntegral CurrentPushforwardSealed CurrentPushforwardLinear
  CurrentPushforwardBoundary CurrentPushforwardSupport
  CurrentPushforwardNormality CurrentPushforwardDataIndependence
  CurrentFlatSmoothPushforward CurrentFlatLipschitzPushforwardSealed
  RectifiableCurrentApproximationUP RectifiableCurrentPushforward
  IntegralCurrentClassesUP IntegralCurrentUnionInclusions
  PolyhedralCurrentAlgebra PolyhedralCurrentUnion PolyhedralAffineImages
  EuclideanAffineSmooth CurrentCompactPushforwardAlgebra
  EuclideanClosedSupportTube CubicalSkeleton CurrentDilation
  FlatBoxRigidityBox DeformationTheoremStatement DeformationTheoremClasses.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section DeformationTheoremDilation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation M p T := (@CurrentMass.value R h2 n p Full hFull T).
Local Notation bd j T := (@current_boundary R h2 n j Full hFull T).
Local Notation spt p T := (@current_support R h2 n Full hFull p T).
Local Notation rep p T :=
  (@is_integration_representable_current R h2 n p Full hFull T).
Local Notation normal p T := (@is_normal_current R h2 n Full hFull p T).
Local Notation rect p T := (@is_rectifiable_current R h2 n Full hFull p T).
Local Notation integral p T := (@is_integral_current R h2 n Full hFull p T).
Local Notation polyhedral p T :=
  (@is_polyhedral_current R h2 n p Full hFull T).
Local Notation integral_polyhedral p T :=
  (@is_integral_polyhedral_current R h2 n p Full hFull T).
Local Notation tube := (@euclidean_closed_support_tube R n).

Variable e : R.
Hypothesis he : 0 < e.
Local Notation dil p T := (@current_dilation R h2 n p e he T).

(** Source for [deformation_dilation_linear]: mu_e#(c S + T) =
    c mu_e# S + mu_e# T, by 4.1.7, p. 359; supporting lemma for the
    reduction to eps = 1 in Federer 4.2.9, p. 406. *)
Lemma deformation_dilation_linear p c (S T : C p) :
  dil p (c *: S + T) = c *: dil p S + dil p T.
Proof.
exact: (@current_pushforward_linear R h2 n n p Full Full hFull hFull
  (current_dilation_map e) (current_dilation_image e)
  (current_dilation_smooth n e) c S T (current_dilation_proper (T := S) he)
  (current_dilation_proper (T := T) he)
  (current_dilation_proper (T := c *: S + T) he)).
Qed.

(** Source for [deformation_dilation_add]: mu_e#(S + T) = mu_e# S +
    mu_e# T; supporting lemma for the reduction to eps = 1 in Federer
    4.2.9, p. 406. *)
Lemma deformation_dilation_add p (S T : C p) :
  dil p (S + T) = dil p S + dil p T.
Proof. by have := deformation_dilation_linear 1 S T; rewrite !scale1r. Qed.

(** Source for [deformation_dilation_zero]: mu_e# 0 = 0; supporting
    lemma for the reduction to eps = 1 in Federer 4.2.9, p. 406. *)
Lemma deformation_dilation_zero p : dil p 0 = 0.
Proof.
have := deformation_dilation_add (0 : C p) 0; rewrite addr0.
by move=> /(congr1 (fun x => x - dil p 0)); rewrite subrr addrK.
Qed.

(** Source for [deformation_dilation_boundary]: d mu_e# T = mu_e# dT,
    4.1.7, p. 359; supporting lemma for the reduction to eps = 1 in
    Federer 4.2.9, p. 406. *)
Lemma deformation_dilation_boundary p (T : C p.+1) :
  bd p (dil p.+1 T) = dil p (bd p T).
Proof.
rewrite /current_dilation (@current_pushforward_boundary R h2 n n p Full Full
  hFull hFull T (current_dilation_map e) (current_dilation_image e)
  (current_dilation_smooth n e) (current_dilation_proper (T := T) he)).
exact: current_pushforward_data_independent.
Qed.

(** Source for [deformation_dilation_mass]: M(mu_e# T) = e^m M(T) for
    T representable by integration, from ||mu_e# T|| = e^m mu_e# ||T||
    (Federer 4.2.8, p. 405) and M(T) = ||T||(R^n) (4.1.7, p. 358);
    supporting lemma for the reduction to eps = 1 in 4.2.9, p. 406. *)
Lemma deformation_dilation_mass p (T : C p) :
  rep p T -> M p (dil p T) = ((e ^+ p)%:E * M p T)%E.
Proof.
move=> hT.
have hS := federer_4_2_8_representable he hT.
rewrite (current_represented_mass_total hS) (federer_4_2_8 hT hS).
by rewrite (current_represented_mass_total hT) /measure_scale
  /measure_pushforward preimage_setT.
Qed.

(** Source for [deformation_dilation_mass_scaled]: M(mu_e# T)/e^m =
    M(T), Federer 4.2.8, p. 405; supporting lemma for the estimates (2),
    (3) of 4.2.9, p. 406, after the reduction to eps = 1. *)
Lemma deformation_dilation_mass_scaled p (T : C p) :
  rep p T -> (M p (dil p T) * ((e ^+ p)^-1)%:E = M p T)%E.
Proof.
move=> hT; rewrite deformation_dilation_mass // muleC muleA -EFinM.
by rewrite mulVf ?mul1e // lt0r_neq0 // exprn_gt0.
Qed.

(** Source for [deformation_dilation_support]: spt mu_e# T c
    mu_e(spt T), 4.1.7, p. 359; supporting lemma for (4), (5) of
    Federer 4.2.9, p. 406, after the reduction to eps = 1. *)
Lemma deformation_dilation_support p (T : C p) :
  spt p (dil p T) `<=` [set e *: x | x in spt p T].
Proof.
move=> y /(@current_pushforward_support_image R h2 n n p Full Full hFull hFull
  T (current_dilation_map e) (current_dilation_image e)
  (current_dilation_smooth n e) (current_dilation_proper (T := T) he))
  [x hx <-].
by exists x=> //; rewrite current_dilation_mapE.
Qed.

(** Source for [deformation_dilation_normal]: mu_e# maps N_m(R^n) into
    itself, 4.1.7, p. 359; supporting lemma for the reduction to eps = 1
    in Federer 4.2.9, p. 406. *)
Lemma deformation_dilation_normal p (T : C p) :
  normal p T -> normal p (dil p T).
Proof.
exact: (@current_pushforward_normal R h2 n n Full Full hFull hFull
  (current_dilation_map e) (current_dilation_image e)
  (current_dilation_smooth n e) p T (current_dilation_proper (T := T) he)).
Qed.

(** Source for [deformation_dilation_affine]: mu_e is linear, hence
    affine in the sense of 2.7.16, p. 133; supporting lemma for the
    reduction to eps = 1 in Federer 4.2.9, p. 406. *)
Lemma deformation_dilation_affine :
  is_affine_map (@current_dilation_map R n e).
Proof.
move=> v w a b _; rewrite !current_dilation_mapE scalerDr !scalerA.
by rewrite (mulrC e a) (mulrC e b).
Qed.

(** Source for [deformation_dilation_local]: mu_e is locally
    Lipschitzian; supporting lemma for the reduction to eps = 1 in
    Federer 4.2.9, p. 406 (images of rectifiable currents, 4.1.24,
    p. 380). *)
Lemma deformation_dilation_local :
  @is_locally_metric_lipschitz R XT XT Full (current_dilation_map e).
Proof. exact: flat_box_affine_local deformation_dilation_affine. Qed.

(** Source for [deformation_dilation_rectifiable]: mu_e# maps R_m(R^n)
    into itself, 4.1.24, p. 380 (locally Lipschitzian images); supporting
    lemma for (6), (7) of Federer 4.2.9, p. 406, after the reduction to
    eps = 1. *)
Lemma deformation_dilation_rectifiable p (T : C p) :
  rect p T -> rect p (dil p T).
Proof.
move=> hR.
have hF := (rectifiable_current_is_flat_finite_mass hR).1.
have E := @current_flat_lipschitz_pushforward_smooth R h2 n n p Full Full
  hFull hFull (current_dilation_map e) (current_dilation_image e)
  deformation_dilation_local T hF (current_dilation_smooth n e)
  (current_dilation_proper (T := T) he).
have [K hK] := hR.
rewrite /current_dilation -E; eexists.
exact: (@rectifiable_current_lipschitz_pushforward R h2 n n p Full Full
  hFull hFull (current_dilation_map e) (current_dilation_image e)
  deformation_dilation_local K T hF hK).
Qed.

(** Source for [deformation_dilation_integral]: mu_e# maps I_m(R^n),
    m > 0, into itself, since it maps R_m(R^n) into itself and commutes
    with d (4.1.24, p. 381; 4.1.7, p. 359); supporting lemma for (6) of
    Federer 4.2.9, p. 406, after the reduction to eps = 1. *)
Lemma deformation_dilation_integral p (T : C p.+1) :
  integral p.+1 T -> integral p.+1 (dil p.+1 T).
Proof.
move=> [K [hT hB]].
have hRT : rect p.+1 T by exists K.
have hRB : rect p (bd p T) by exists K.
apply: deformation_integral_of_rectifiable.
  exact: deformation_dilation_rectifiable.
rewrite deformation_dilation_boundary.
exact: deformation_dilation_rectifiable.
Qed.

(** Source for [deformation_dilation_integral_zero]: mu_e# maps
    I_0(R^n) = R_0(R^n) into itself (4.1.24, p. 381); supporting lemma
    for (6) of Federer 4.2.9, p. 406, in case m = 0. *)
Lemma deformation_dilation_integral_zero (T : C 0%N) :
  integral 0%N T -> integral 0%N (dil 0%N T).
Proof.
move=> [K hK]; have hR : rect 0%N T by exists K.
exact: deformation_dilation_rectifiable hR.
Qed.

(** Source for [deformation_dilation_compact_image]: mu_e# T is the
    image of 4.1.7, p. 359, used for affine images of polyhedral chains
    in 4.1.32, p. 392; supporting lemma for (5), (8), (9) of Federer
    4.2.9, p. 406, after the reduction to eps = 1. *)
Lemma deformation_dilation_compact_image p (T : C p)
    (hc : compact [set x : XT | spt p T x]) :
  dil p T = @current_compact_map_pushforward R h2 n n Full Full hFull hFull
    (current_dilation_map e) (fun _ _ => I)
    (euclidean_affine_map_smooth hFull deformation_dilation_affine) p T hc.
Proof. exact: current_pushforward_data_independent. Qed.

(** Source for [deformation_dilation_polyhedral]: mu_e# maps P_m(R^n)
    into itself (affine images, 4.1.32, p. 393); supporting lemma for
    (5), (8), (9) of Federer 4.2.9, p. 406, after the reduction to
    eps = 1. *)
Lemma deformation_dilation_polyhedral p (T : C p) :
  polyhedral p T -> polyhedral p (dil p T).
Proof.
move=> hP.
have hc : compact [set x : XT | spt p T x] :=
  (real_polyhedral_current_is_normal hP).2.
rewrite (deformation_dilation_compact_image hc).
exact: (@real_polyhedral_affine_union R h2 n n p (current_dilation_map e)
  deformation_dilation_affine T hc hP).
Qed.

(** Source for [deformation_dilation_integral_polyhedral]: mu_e# maps
    integral polyhedral chains to integral polyhedral chains (affine
    images, 4.1.32, p. 392); supporting lemma for (6), (8), (9) of
    Federer 4.2.9, p. 406, after the reduction to eps = 1. *)
Lemma deformation_dilation_integral_polyhedral p (T : C p) :
  integral_polyhedral p T -> integral_polyhedral p (dil p T).
Proof.
move=> hP.
have hc : compact [set x : XT | spt p T x] :=
  (real_polyhedral_current_is_normal
    (integral_polyhedral_union_is_polyhedral hP)).2.
rewrite (deformation_dilation_compact_image hc).
exact: (@integral_polyhedral_affine_union R h2 n n p (current_dilation_map e)
  deformation_dilation_affine T hc hP).
Qed.

(** Source for [deformation_dilation_tube]: mu_e{y : dist(y, B) <= r}
    c {x : dist(x, A) <= r e} whenever B c mu_(1/e)(A); supporting lemma
    for (4) of Federer 4.2.9, p. 406, after the reduction to eps = 1
    (with the tubes A + {v : |v| <= r} of 4.1.18, p. 375). *)
Lemma deformation_dilation_tube (A B : set X) (r : R) :
  B `<=` [set e^-1 *: a | a in A] ->
  [set e *: y | y in tube B r] `<=` tube A (r * e).
Proof.
move=> hB _ [y /vector_set_sum_membership [b [v [hb [hv ->]]]] <-].
have [a ha hab] := hB b hb.
apply/vector_set_sum_membership; exists a, (e *: v); split=> //; split.
  rewrite /= (inner_normZ (@euclidean_inner_productP R n)).
  rewrite ger0_norm ?(ltW he) // mulrC.
  by rewrite ler_pM2r.
by rewrite -hab scalerDr scalerA mulfV ?scale1r // lt0r_neq0.
Qed.

(** Source for [deformation_dilation_skeleton]: spt mu_e# P c
    mu_e(W'_k) whenever spt P c W'_k; supporting lemma for (5) of
    Federer 4.2.9, p. 406, after the reduction to eps = 1. *)
Lemma deformation_dilation_skeleton p k (P : C p) :
  spt p P `<=` cubical_skeleton n k ->
  spt p (dil p P) `<=` deformation_dilated_skeleton e k.
Proof.
move=> hP y /deformation_dilation_support [x hx <-].
by exists x=> //; exact: hP.
Qed.
End DeformationTheoremDilation.

Section DeformationTheoremDilationInverse.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation M p T := (@CurrentMass.value R h2 n p Full hFull T).
Local Notation rep p T :=
  (@is_integration_representable_current R h2 n p Full hFull T).

(** Source for [deformation_dilation_congr]: mu_e# T depends only on e
    and T (4.2.8, p. 405); supporting lemma for the reduction to eps = 1
    in Federer 4.2.9, p. 406. *)
Lemma deformation_dilation_congr (e e' : R) (he : 0 < e) (he' : 0 < e') p
    (T : C p) :
  e = e' -> current_dilation he T = current_dilation he' T.
Proof. by move=> E; subst e'; rewrite (Prop_irrelevance he he'). Qed.

(** Source for [deformation_dilation_cancel]: mu_e# mu_(1/e)# T = T
    (4.1.7, p. 359, with mu_e o mu_(1/e) = 1_(R^n)); supporting lemma
    for (1) of Federer 4.2.9, p. 406, after the reduction to eps = 1. *)
Lemma deformation_dilation_cancel (e : R) (he : 0 < e) (he' : 0 < e^-1) p
    (T : C p) :
  current_dilation he (current_dilation he' T) = T.
Proof.
have he'' : 0 < e^-1^-1 by rewrite invrK.
rewrite (deformation_dilation_congr he he'' _ (esym (invrK e))).
exact: current_dilation_inverse.
Qed.

(** Source for [deformation_dilation_mass_inverse]: M(mu_(1/e)# T) =
    M(T)/e^m (Federer 4.2.8, p. 405); supporting lemma for the estimates
    (2), (3) of 4.2.9, p. 406, after the reduction to eps = 1. *)
Lemma deformation_dilation_mass_inverse (e : R) (he' : 0 < e^-1) p
    (T : C p) :
  rep p T -> M p (current_dilation he' T) = (M p T * ((e ^+ p)^-1)%:E)%E.
Proof.
by move=> hT; rewrite deformation_dilation_mass // exprVn muleC.
Qed.
End DeformationTheoremDilationInverse.
