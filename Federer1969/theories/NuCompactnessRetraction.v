(** Federer (1969), 4.2.17, p. 415, and 4.2.26, pp. 424 and
    432. Comparisons in a larger compact factor give uniform
    comparisons in the factor of a Lipschitz neighbourhood
    retract. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  HilbertFormCompactness SmoothCompactSet VectorSetSum
  CurrentSpaces CurrentSupportGeometry FlatCurrentsUP IntegralCurrentClassesUP
  IntegralCurrentMonotone CurrentLipschitzCompactImage
  CurrentLipschitzFlatCoefficient
  LipschitzUP LipschitzBasic LipschitzConstantSealed
  LipschitzNeighbourhoodRetractUP EuclideanClosedSupportTube
  DeformationTheoremSupport FlatCompactnessRetraction
  FlatChainsModNuSize FlatChainsModNuCongruence
  FlatChainsModNuInterior FlatChainsModNuLocalisation
  FlatChainsModNuPushforward.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuCompactnessRetraction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (@setT X).
Local Notation hFull :=
  (fun (x : X) (_ : True) => norm_full_domain_interior NX x).
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation car := smooth_compact_carrier.
Local Notation Int := (norm_domain_interior NX).
Local Notation Retract K :=
  (@is_metric_lipschitz_neighbourhood_retract R XT Full (car K)).
Local Notation tube := (@euclidean_closed_support_tube R n).
Variables nu m : nat.
Local Notation CT := (@current_space R h2 n Full hFull m).
Local Notation Fnu J := (@nu_flat_size R h2 n Full hFull J nu m).
Local Notation IF J :=
  (@is_integral_flat_current_supported_in R h2 n Full hFull m J).
Local Notation spt := (@current_support R h2 n Full hFull m).
Variable K : Index.

(** Source for [nu_compactness_retraction_comparison]:
    take the Lipschitz retraction of Federer 4.2.17, p. 415,
    on a fixed collar. The localisation bound and the
    Lipschitz flat bound of 4.2.26, p. 424, control the fixed
    factor metric in the compactness assertion on p. 432. *)
Lemma nu_compactness_retraction_comparison :
  Retract K -> exists c : R, 0 < c /\
    forall (J : Index) (D : CT), IF K D -> IF J D ->
      (Fnu K D <= c%:E * Fnu J D)%E.
Proof.
move=> hRet.
have [g [ell [d [hell hd hLip hFixed hRange]]]] :=
  @flat_compactness_retraction_exists R n K hRet.
have hCompact := @deformation_tube_compact R n (car K) d
  (smooth_compact_is_compact K).
pose H := @Build_smooth_compact_set R X NX hNX Full
  (tube (car K) d) (fun _ _ => Logic.I) hCompact.
have hKH : car K `<=` car H := euclidean_closed_support_tube_includes (ltW hd).
have hKI x : car K x -> Int (car H) x.
  move=> hx; apply: (@nu_flat_tube_interior R n (car K) 0 d x hd).
  exact: (@euclidean_closed_support_tube_includes R n (car K) 0
    (lexx _) x hx).
have hDistance x y : Full x -> ~ car H x -> car K y -> d <= NX (x - y).
  move=> _ hx hy; rewrite leNgt; apply/negP=> hlt; apply: hx.
  change (tube (car K) d x).
  apply/vector_set_sum_membership.
  exists y, (x - y); split=> //; split; first exact: ltW hlt.
  by rewrite addrC subrK.
pose gLocal := metric_lipschitz_is_local (metric_lipschitz_of_bound hLip).
pose gImage (x : X) (_ : Full x) := (Logic.I : Full (g x)).
pose image := @current_lipschitz_compact_image R n n Full Full
  hFull g gImage gLocal H.
have hHK : car image `<=` car K.
  rewrite current_lipschitz_compact_image_carrier.
  by move=> y [x hx <-]; exact: hRange.
have hLipH : @is_metric_lipschitz R XT XT (car H) g.
  exists ell; split=> //.
  split; first exact hLip.1.
  move=> x y _ _; exact: hLip.2 x y Logic.I Logic.I.
pose ellH := LipschitzConstant.value hLipH.
have hEll := LipschitzConstant.laws hLipH.
pose coef := current_lipschitz_flat_coefficient m ellH.
have h0 := current_lipschitz_flat_coefficient_nonnegative m
  (least_metric_lipschitz_bound hEll).1.
have hCoef : 0 < 1 + coef by rewrite addrC; exact: ltr_wpDl h0 ltr01.
have hInv : 0 <= d^-1 by rewrite invr_ge0 ltW.
have hDist0 : 0 < 1 + d^-1 by rewrite addrC; exact: ltr_wpDl hInv ltr01.
exists ((1 + coef) * (1 + d^-1)); split; first exact: mulr_gt0 hCoef hDist0.
move=> J D hDK hDJ.
have hDs := nu_flat_support_in hDK.
have hDH : IF H D :=
  @integral_flat_current_compact_monotone R h2 n Full hFull K H hKH m D hDK.
have hFlat := nu_flat_if_flat hDK.
have eD := @flat_compactness_push_fixed R h2 n g gLocal m D hFlat
  (fun x hx => hFixed x (hDs x hx)).
rewrite (@flat_compactness_push_value R h2 n g gLocal m D hFlat) in eD.
have hF := @federer_4_2_26_pushforward_bound R h2 n n Full Full
  hFull hFull g gImage gLocal H nu m D hFlat ellH hDH hEll.
rewrite eD in hF.
have hLocal := @federer_4_2_26_localisation_bound R h2 n Full hFull nu
  K H J m D d hDJ hDs hKI hd hDistance.
apply: le_trans (@nu_flat_size_mono R h2 n Full hFull nu image K m D
  hHK) _.
apply: le_trans hF _.
have hW : (coef%:E <= (1 + coef)%:E)%E by rewrite lee_fin addrC lerDl.
have hFin : (0 <= Fnu H D)%E := @nu_flat_size_nonnegative
  R h2 n Full hFull H nu m D.
apply: le_trans (lee_wpmul2r hFin hW) _.
have hNonNeg : (0 <= (1 + coef)%:E)%E by rewrite lee_fin; exact: ltW hCoef.
have hBound := lee_wpmul2l hNonNeg hLocal.
by rewrite muleA -EFinM in hBound.
Qed.
End NuCompactnessRetraction.
