(** Federer (1969), 4.2.26, p. 430. Apply the mass bounds
    under a Lipschitz map and its Lipschitz inverse to compare
    the modulo-nu masses of the original and the image currents. *)
From mathcomp Require Import all_boot all_order all_algebra
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  LipschitzUP SmoothCompactSet CurrentSpaces CurrentSupportGeometry
  FlatCurrentsUP FlatCurrentFinite CurrentLipschitzCompactImage
  CurrentFlatLipschitzPushforwardSealed CurrentFlatSupportSectionRecovery
  IntegralCurrentClassesUP FlatChainsModNuMass FlatChainsModNuPushforward
  NuMassPushBound.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope ring_scope.

Section NuMassPushInverse.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n p : nat.
Local Notation X := (R_n R n).
Local Notation Y := (R_n R p).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R p)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hNY :=
  (inner_norm_real_norm (@euclidean_inner_productP R p)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation YT := (real_norm_metric_space hNY).
Variables (U : set X) (V : set Y).
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Hypothesis hV : forall y, V y -> norm_domain_interior NY V y.
Variables (f : X -> Y) (g : Y -> X).
Hypothesis hFImage : forall x, U x -> V (f x).
Hypothesis hGImage : forall y, V y -> U (g y).
Hypothesis hFLocal : @is_locally_metric_lipschitz R XT YT U f.
Hypothesis hGLocal : @is_locally_metric_lipschitz R YT XT V g.
Variables nu m : nat.
Local Notation pushF := (@CurrentFlatLipschitzPushforward.value R h2 n p m
  U V hU hV f hFImage hFLocal).
Local Notation pushG := (@CurrentFlatLipschitzPushforward.value R h2 p n m
  V U hV hU g hGImage hGLocal).
Local Notation MXnu := (@nu_mass R h2 n U hU nu m).
Local Notation MYnu := (@nu_mass R h2 p V hV nu m).

(** Source for [federer_4_2_26_mass_pushforward_comparison]:
    the two estimates for the approximating diffeomorphism and
    its inverse used in Federer 4.2.26, p. 430. The inverse law
    on U suffices by the original pushforward composition law. *)
Theorem federer_4_2_26_mass_pushforward_comparison
    (T : @current_space R h2 n U hU m)
    (hT : @is_flat_current R h2 n m U hU T) Lf Lg :
  @is_integral_flat_current R h2 n U hU m T ->
  (forall x, U x -> g (f x) = x) ->
  @is_metric_lipschitz_bound R XT YT U f Lf ->
  @is_metric_lipschitz_bound R YT XT V g Lg ->
  (MYnu (pushF T hT) <= (Lf ^+ m)%:E * MXnu T)%E /\
  (MXnu T <= (Lg ^+ m)%:E * MYnu (pushF T hT))%E.
Proof.
move=> hTF hInverse hLf hLg; split.
  exact: (@federer_4_2_26_mass_pushforward_bound R h2 n p U V hU hV
    f hFImage hFLocal nu m T hT Lf hTF hLf).
pose S := pushF T hT.
pose hS := (@CurrentFlatLipschitzPushforward.laws R h2 n p m
  U V hU hV f hFImage hFLocal T hT).1.
have hSF : @is_integral_flat_current R h2 p V hV m S.
  have [K hK] := hTF.
  exists (@current_lipschitz_compact_image R n p U V hU
    f hFImage hFLocal K).
  exact: (@nu_flat_push_integral_flat R h2 n p U V hU hV
    f hFImage hFLocal K m T hT hK).
have hBack := @federer_4_2_26_mass_pushforward_bound R h2 p n V U hV hU
  g hGImage hGLocal nu m S hS Lg hSF hLg.
have hOnSupport x : @current_support R h2 n U hU m T x -> g (f x) = x.
  move=> hx; apply: hInverse.
  have [K hK] := hT.
  exact: (smooth_compact_in_domain K x
    (@flat_current_supported_support R h2 n m U hU K T hK x hx)).
have hReturn : pushG S hS = T :=
  @current_flat_support_section_recovery R h2 n p m U V hU hV
    f g hFImage hGImage hFLocal hGLocal T hT hOnSupport.
by rewrite -{1}hReturn.
Qed.
End NuMassPushInverse.
