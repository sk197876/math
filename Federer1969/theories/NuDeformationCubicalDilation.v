(** Federer (1969), 4.2.26, p. 431, (4.2.10)^nu.
    Reduce the actual deformed mesh 2 eps to mesh 2 as in the
    ordinary argument, and transport a literal multiple of nu back. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct CurrentSpaces CurrentBoundary CurrentSupportGeometry
  CurrentDilation FlatCurrentsUP IntegralCurrentClassesUP
  IntegralCurrentUnionInclusions CurrentLocallyFlatBoundary FlatBoxRigidityBox
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentFlatLipschitzPushforwardBoundary CubicalSkeleton
  IntegralIsoperimetricDilation FlatChainsModNuPushforward.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CubicalDilation.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation m := k.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C d := (@current_space R h2 n Full hFull d).
Local Notation spt d := (@current_support R h2 n Full hFull d).
Local Notation bd := (@current_boundary R h2 n k Full hFull).
Local Notation Flat d := (@is_flat_current R h2 n d Full hFull).
Local Notation integral := (@is_integral_current R h2 n Full hFull m).
Local Notation D a := (@current_dilation_map R n a).
Local Notation hI := (fun (_ : X) (_ : True) => Logic.I).
Local Notation hL a := (@flat_box_affine_local R n n (D a)
  (@isoperimetric_dilation_affine R n a)).
Local Notation push d a := (@CurrentFlatLipschitzPushforward.value R h2
  n n d Full Full hFull hFull (D a) hI (hL a)).

(** Source for [nu_deformation_undilate_skeleton]: the actual inverse
    dilation preserves integrality and carries the deformed m-skeleton
    and its lower boundary skeleton to the unit ones. This is the
    rescaling used in 4.2.10, p. 408, and 4.2.26, p. 431. *)
Lemma nu_deformation_undilate_skeleton (e : R) (P : C m) (hF : Flat m P) :
  0 < e -> integral P ->
  spt m P `<=` [set e *: x | x in cubical_skeleton n m] ->
  spt k (bd P) `<=` [set e *: x | x in cubical_skeleton n k] ->
  [/\ integral (push m e^-1 P hF),
    spt m (push m e^-1 P hF) `<=` cubical_skeleton n m &
    spt k (bd (push m e^-1 P hF)) `<=` cubical_skeleton n k].
Proof.
move=> he hP hS hB.
have hBack d x : [set e *: y | y in cubical_skeleton n d] x ->
    cubical_skeleton n d (D e^-1 x).
  case=> y hy <-; rewrite current_dilation_mapE scalerA mulVf ?scale1r //.
  by rewrite gt_eqF.
split.
- exact: (@isoperimetric_dilation_integral R h2 k n e^-1 P hF hP).
- move=> y /current_flat_lipschitz_pushforward_support [x hx <-].
  exact: (hBack m x (hS x hx)).
have hFB : Flat k (bd P) := flat_current_boundary hF.
rewrite (@current_flat_lipschitz_pushforward_boundary R h2 n n k Full Full
  hFull hFull (D e^-1) hI (hL e^-1) P hF hFB).
move=> y /current_flat_lipschitz_pushforward_support [x hx <-].
exact: (hBack k x (hB x hx)).
Qed.

(** Source for [nu_deformation_dilate_integral_multiple]: a literal
    integral multiple found on rescaling the cubical skeleton remains
    a multiple after the original dilation. Federer 4.2.26, p. 431,
    using the composition and linearity of 4.1.14, p. 371. *)
Lemma nu_deformation_dilate_integral_multiple nu (e : R)
    (P : C m) (hF : Flat m P) (Q : C m) :
 0 < e -> integral Q -> push m e^-1 P hF = Q *+ nu ->
 exists S : C m, integral S /\ P = S *+ nu.
Proof.
move=> he hQ hMultiple.
have hQF : Flat m Q :=
  (normal_current_is_flat_finite_mass (integral_current_is_normal hQ)).1.
have hNF : Flat m (Q *+ nu) := @nu_flat_flat_natmul R h2 n Full hFull
  m Q nu hQF.
pose P' := push m e^-1 P hF.
pose hPF := (@CurrentFlatLipschitzPushforward.laws R h2 n n m
  Full Full hFull hFull (D e^-1) hI (hL e^-1) P hF).1.
pose S := push m e Q hQF.
exists S; split.
- exact: (@isoperimetric_dilation_integral R h2 k n e Q hQF hQ).
have eP := @isoperimetric_dilation_inverse R h2 n m e P hF he.
have ePush := @current_flat_lipschitz_pushforward_congruence R h2 n n m
  Full Full hFull hFull (D e) hI (hL e) P' (Q *+ nu) hPF hNF hMultiple.
rewrite -eP ePush.
exact: (@nu_flat_push_natmul R h2 n n Full Full hFull hFull
  (D e) hI (hL e) m Q hQF nu hNF).
Qed.
End CubicalDilation.
