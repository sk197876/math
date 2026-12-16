(** MK2, Remark 6.3, p. 17. Restriction to a common open domain. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP NormDifferentialLocal NormDifferentialLocalAgreement
  NormOpenTopology NormBoundedLinearTopology NormDifferentialLinear
  NormDifferentialDirectional
  NormDifferentialFiniteCalculus CurrentMapDifferential
  EuclideanLebesgueDimensions Distributions SmoothCompactSet
  SmoothFunctionSupport TestZeroExtensionSealed TestZeroExtensionLaws
  MeasureSubsetIntegral RealSubsetIntegralGraph SummableRealFunctionUP
  SymmetricForms EllipticSystemForms Bilinear TensorUP.
From MK2 Require Import EllipticOperators.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section EllipticRestriction.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation T := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation D := (@current_map_differential R m k).

Variables U V : set X.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hV : forall x, V x -> norm_domain_interior NX V x)
  (hUV : forall x, U x -> V x).
Local Notation E W hW := (@distribution_smooth_space R X Y NX NY GX GY W hW).
Local Notation ev W hW := (@distribution_smooth_value R X Y NX NY GX GY W hW).
Local Notation hE W hW := (@distribution_smooth_laws R X Y NX NY GX GY W hW).
Local Notation dE W hW := (@distribution_smooth_derivatives R X Y NX NY GX GY W hW).
Local Notation hdE W hW := (@distribution_smooth_derivative_laws R X Y NX NY GX GY W hW).
Local Notation DD W hW := (@distribution_space R X Y NX NY GX GY W hW).
Local Notation dt W hW := (@distribution_test_value R X Y NX NY GX GY W hW).
Local Notation val W hW := (@distribution_value R X Y NX NY GX GY W hW).
Local Notation ext := (@TestZeroExtension.operator R X Y NX NY GX GY
  U V hV hUV (E U hU) (E V hV) (ev U hU) (ev V hV) (hE U hU) (hE V hV)).
Local Notation hext := (@TestZeroExtension.laws R X Y NX NY GX GY
  U V hV hUV (E U hU) (E V hV) (ev U hU) (ev V hV) (hE U hU) (hE V hV)).

(** Source for [mk2_6_3_restriction]: Remark 6.3, p. 17.
    Use the restriction of distributions induced by test zero extension. *)
Definition mk2_6_3_restriction : Hom (DD V hV) (DD U hU) :=
  @distribution_open_restriction R X Y NX NY GX GY U V hU hV hUV
    (E U hU) (E V hV) (ev U hU) (ev V hV) (hE U hU) (hE V hV)
    (dE U hU) (dE V hV) (hdE U hU) (hdE V hV).

Local Lemma restriction_evaluation S theta :
  val U hU (mk2_6_3_restriction S) theta = val V hV S (ext theta).
Proof. exact: distribution_open_restriction_evaluation. Qed.

Local Lemma extended_gradient theta x :
  (U x -> D V (dt V hV (ext theta)) x = D U (dt U hU theta) x) /\
  (V x -> ~ U x -> D V (dt V hV (ext theta)) x = 0).
Proof.
have hEq y : dt V hV (ext theta) y = dt U hU theta y.
  exact: (test_zero_extension_value hext).
have hActual hv := current_map_differential_actual
  (smooth_test_value_smooth (hE V hV) (ext theta)) (x := x) hv.
split.
  move=> hx; symmetry; apply: current_map_differential_unique.
  have hD := norm_differential_restrict hUV (@hU x hx) (hActual (@hUV x hx)).
  exact: (norm_differential_domain_agreement GX (fun y _ => hEq y) hD).
move=> hv hx.
have [K hK] := smooth_test_support_bound (hE U hU) theta.
have hOff y : ~ smooth_compact_carrier K y -> dt V hV (ext theta) y = 0.
  move=> hy; rewrite hEq.
  exact: ((smooth_function_compact_support_iff (hE U hU) K _).1 hK y hy).
have hClosed : @closed NT (smooth_compact_carrier K).
  exact: compact_closed (@metric_hausdorff R NT) (smooth_compact_is_compact K).
have hNear : norm_domain_interior NX (~` smooth_compact_carrier K) x.
  apply: (norm_domain_interior_neighbourhood GX _ x).2.
  apply: open_nbhs_nbhs; split; first exact: closed_openC.
  by move=> hk; exact: hx (smooth_compact_in_domain K x hk).
have [r [hr hBall]] := hNear.
have hConst := @norm_differential_constant R X Y NX NY GX GY V x 0 (@hV x hv).
have hLocal := @norm_differential_local_agreement R X Y NX NY GX V V
  (fun _ => 0) (dt V hV (ext theta)) x 0 r hr (fun _ _ => iff_refl _)
  (fun y hy _ => esym (hOff _ (hBall y hy))) hConst.
exact: (norm_differential_unique GX GY (hActual hv) hLocal).
Qed.

Local Lemma restrict_integral (B : set X) (F G : X -> R) z :
  (forall x, (B `&` U) x -> G x = F x) ->
  (forall x, (B `&` V) x -> ~ U x -> G x = 0) ->
  is_measure_subset_integral Leb (B `&` V)
    (real_total_integrand (fun x : T => G x)) z ->
  is_measure_subset_integral Leb (B `&` U)
    (real_total_integrand (fun x : T => F x)) z.
Proof.
move=> hOn hOff hI.
pose G0 (x : T) := if pselect ((B `&` V) x) then G x else 0.
have hLarge := @real_subset_integral_total R T Leb (B `&` V)
  (fun x => G x) G0 z.
have hSmall := @real_subset_integral_total R T Leb (B `&` U)
  (fun x => F x) G0 z.
have hLargeOn x : (B `&` V) x -> G0 x = G x.
  by move=> hx; rewrite /G0; case: pselect.
have hLargeOff x : ~ (B `&` V) x -> G0 x = 0.
  by move=> hx; rewrite /G0; case: pselect.
apply: (hSmall _ _).2 ((hLarge hLargeOn hLargeOff).1 hI).
- move=> x hx; rewrite hLargeOn; first exact: hOn.
  exact: (conj hx.1 (@hUV x hx.2)).
- move=> x hx; rewrite /G0; case: pselect=> // hxV.
  exact: (hOff x hxV (fun hxU => hx (conj hxV.1 hxU))).
Qed.

(** Source for [mk2_6_3_L_restrict]: Remark 6.3, p. 17.
    The Euler–Lagrange distribution restricts to the action on U. *)
Theorem mk2_6_3_L_restrict B dF Du (S : DD V hV) :
  @mk2_6_2_L_action R m k V hV B dF Du S ->
  @mk2_6_2_L_action R m k U hU B dF Du (mk2_6_3_restriction S).
Proof.
move=> hS theta; rewrite restriction_evaluation.
apply: (restrict_integral _ _ (hS (ext theta))).
  by move=> x hx; rewrite ((extended_gradient theta x).1 hx.2).
by move=> x hx hNot; rewrite ((extended_gradient theta x).2 hx.2 hNot)
  (lin0 (hom_linear (dF (Du x)))).
Qed.

(** Source for [mk2_6_3_T_restrict]: Remark 6.3, p. 17.
    The linear distribution restricts to the action on U. *)
Theorem mk2_6_3_T_restrict B A Du (S : DD V hV) :
  @mk2_6_2_T_action R m k V hV B A Du S ->
  @mk2_6_2_T_action R m k U hU B A Du (mk2_6_3_restriction S).
Proof.
move=> hS theta; rewrite /is_elliptic_energy restriction_evaluation.
have hLarge := hS (ext theta); rewrite /is_elliptic_energy in hLarge.
apply: (restrict_integral _ _ hLarge).
  by move=> x hx; rewrite ((extended_gradient theta x).1 hx.2).
by move=> x hx hNot; rewrite ((extended_gradient theta x).2 hx.2 hNot)
  (bil0l (elliptic_form_symmetric_bilinear (A x)).1).
Qed.

End EllipticRestriction.
