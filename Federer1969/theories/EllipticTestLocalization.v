(** Federer (1969), 5.2.3, p. 535: multiplication by the
    translated cutoff gives an actual compact test. Both
    gradient factors vanish away from the intersection of
    the original test and cutoff supports. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric GrassmannAbbreviations
  EuclideanInnerProduct EuclideanHomInnerCharts InnerNorm InnerMetric HilbertFormCompactness
  EuclideanDistributionMeasureContext NormRegularity NormRegularityBilinear
  NormClassOneUP NormClassOneDirectionalField NormHigherCurveDerivativeUP
  NormDifferentialUP CurrentMapDifferential SmoothCompactSet CompactSupportFunctionUP
  EllipticSystemForms EllipticCutoffDifferential EllipticTestGradient.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section TestLocalization.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GR := (@scalar_absolute_value_norm R).
Local Notation NR := (fun q : R^o => `|q|).
Local Notation T := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Variable theta : X -> Y.

(** Source for [elliptic_test_actual_support]: the support in
    the oscillation condition of Federer 5.2.3, p. 535, is
    the closure of the nonzero locus of the original test. *)
Lemma elliptic_test_actual_support (U : set X) :
  is_elliptic_system_test U theta ->
  let K := @real_function_support R NT (fun x => NY (theta x)) in
  @compact NT K /\ K `<=` U /\ forall x, ~ K x -> theta x = 0.
Proof.
move=> [_ [C [hC [hCU hOff]]]] K.
have hCN := continuous_compact
  (continuous_subspaceT (@euclidean_distribution_inner_to_norm R m)) hC.
change (@compact NT ((fun x : X => x) @` C)) in hCN.
rewrite image_id in hCN.
have hCClose : @closed NT C := compact_closed (@metric_hausdorff R NT) hCN.
have hNormOff (x : NT) : ~ C x -> NY (theta x) = 0.
  by move=> hx; rewrite (hOff x hx) inner_norm0.
have hKC : K `<=` C := real_function_support_in_closed_set hCClose hNormOff.
split.
- exact: real_function_compact_support_in_closed_set hCN hCClose hNormOff.
split; first exact: subset_trans hKC hCU.
move=> x hx.
have hZero := @real_function_zero_off_support R NT (fun y => NY (theta y)) x hx.
exact: ((inner_norm_real_norm hY).2 _ hZero).
Qed.

Variable phi : X -> R^o.
Hypothesis hPhi : norm_class_all_orders GX GR setT phi.
Hypothesis hTheta : is_elliptic_system_test setT theta.
Local Notation Dtheta := (@current_map_differential R m k setT theta).
Local Notation Kt := (@real_function_support R NT (fun x => NY (theta x))).
Local Notation Kp := (@real_function_support R NT phi).

(** Source for [elliptic_localized_test_and_gradient]: the
    smooth localized test and its differential in Federer
    5.2.3, p. 535, with the rank-one term (D phi)theta. *)
Theorem elliptic_localized_test_and_gradient (L : R) :
  @compact NT Kp -> 0 <= L ->
  (forall x (D : Hom X R^o), has_norm_differential NX NR setT phi x D ->
      forall v, `|D v| <= L * NX v) ->
  let f := (fun x => phi x *: theta x) in
  is_elliptic_system_test setT f /\
  exists P : X -> H,
    (forall x, @current_map_differential R m k setT f x =
      P x + phi x *: Dtheta x) /\
    (forall x, NH (P x) <= L * NY (theta x)) /\
    forall x, ~ (Kt `&` Kp) x -> P x = 0.
Proof.
move=> hKp hL hSlope f.
have [hKt [_ hTOff]] :=
  @elliptic_test_actual_support setT hTheta.
have hTClass := hTheta.1.
have hFClass j : norm_class GX GY setT f j :=
  norm_class_scalar_product (hPhi j) (hTClass j).
have hKpClosed : @closed NT Kp := @real_function_support_closed R NT phi.
have hKtClosed : @closed NT Kt := @real_function_support_closed R NT (fun x => NY (theta x)).
have hBoth : @compact NT (Kt `&` Kp).
  apply: (@subclosed_compact NT (Kt `&` Kp) Kt (closedI hKtClosed hKpClosed) hKt).
  by move=> x [hx _].
have hKI := continuous_compact
  (continuous_subspaceT (@euclidean_distribution_norm_to_inner R m)) hBoth.
change (@compact T ((fun x : X => x) @` (Kt `&` Kp))) in hKI.
rewrite image_id in hKI.
have hOff (x : X) : ~ Kp x -> phi x = 0 := @real_function_zero_off_support R NT phi x.
have hFOff x : ~ (Kt `&` Kp) x -> f x = 0.
  move=> hx; case: (pselect (Kt x))=> hxT.
  - have hxP : ~ Kp x by move=> h; exact: hx (conj hxT h).
    by rewrite /f (hOff x hxP) scale0r.
  - by rewrite /f (hTOff x hxT) scaler0.
split.
- split; first exact: hFClass.
  exists (Kt `&` Kp); split; first exact: hKI.
  split; first by [].
  exact: hFOff.
have [Q hQ] := (@norm_class_firstP R X R^o NX NR GX GR setT phi).1 (hPhi 1%N).
have hDQ x := @norm_class_one_differential R X R^o NX NR setT phi Q hQ x Logic.I.
pose C := @Build_smooth_compact_set R X NX GX setT Kp (fun _ _=>Logic.I) hKp.
pose P x := hom_comp (scalar_coefficient_linear_map (theta x)) (Q x).
exists P; split.
- move=> x.
  exact: (@elliptic_two_cutoff_differentials R m k setT phi theta x (Q x) (Dtheta x)
    (hDQ x) (@current_map_differential_actual R m k setT theta hTClass x Logic.I)).1.
split.
- move=> x.
  exact: (@elliptic_cutoff_rank_one_bound R m k (Q x) (theta x) L hL
    (hSlope x (Q x) (hDQ x))).
move=> x hx.
case: (pselect (Kt x))=> hxT.
- have hxP : ~ Kp x by move=> h; exact: hx (conj hxT h).
  have hQ0 := @norm_differential_zero_off_compact R X R^o NX NR GX GR
    C phi Q hOff hDQ x hxP.
  apply: hom_ext=> v; rewrite /P hQ0 hom_compE !hom_zeroE.
  change (0 *: theta x = 0); exact: scale0r.
apply: hom_ext=> v; rewrite /P hom_compE hom_zeroE.
change (Q x v *: theta x = 0).
by rewrite (hTOff x hxT) scaler0.
Qed.
End TestLocalization.
