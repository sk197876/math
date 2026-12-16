(** MK2, Remark 6.4, p. 16. The classical coordinate divergence
    represents the signed distribution action on the actual tests. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanRankOneInner FiniteCoordinates InnerNorm InnerMetric
  HilbertFormCompactness RealNormUP NormMetric NormClassOneUP NormDifferentialUP
  Distributions SmoothCompactSet SmoothTestSpaces SmoothFunctionSupport
  EuclideanDistributionMeasureContext CurrentMapDifferential EuclideanLebesgueDimensions
  MeasureIntegralUP MeasureIntegralUniqueness MeasureSubsetIntegral SummableRealFunctionUP
  EllipticSystemForms EllipticTestExtension SymmetricForms Bilinear.
From MK2 Require Import EllipticOperators EllipticDivergenceIntegral.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DivergenceAction.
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
Local Notation NS := (fun z : R^o => `|z|).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation ex := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation r1 i j := (@euclidean_rank_one_hom R m k (ex i) (ey j)).
Variable U : set X.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation DT := (@distribution_test_space R X Y NX NY GX GY U hU).
Local Notation DD := (@distribution_space R X Y NX NY GX GY U hU).
Local Notation tv := (@distribution_test_value R X Y NX NY GX GY U hU).
Local Notation dv := (@distribution_value R X Y NX NY GX GY U hU).
Local Notation hSmooth := (@distribution_smooth_laws R X Y NX NY GX GY U hU).
Local Notation grad theta := (@current_map_differential R m k U (tv theta)).
Local Notation Int f a := (is_measure_subset_integral Leb (U : set T) (real_total_integrand f) a%:E).
Variable S : DD.
Variable DF : 'I_m -> 'I_k -> X -> Hom X R^o.
Local Notation divF theta x := (\sum_(j < k) ((\sum_(i < m) DF i j x (ex i)) * tv theta x j)).

Theorem mk2_6_4_divergence_action (F : X -> Hom H R^o) :
  (forall i j, is_norm_class_one_field NX NS U (fun x => F x (r1 i j)) (DF i j)) ->
  (forall theta, Int (fun x : T => F x (grad theta x)) (- dv S theta)) ->
  forall theta, Int (fun x : T => divF theta x) (dv S theta).
Proof.
move=> hF hAction theta.
have [K hSupp] := smooth_test_support_bound hSmooth theta.
pose C := smooth_compact_carrier K.
have hC := smooth_compact_in_domain K.
have hOff : forall x, ~ C x -> tv theta x = 0.
  exact: (smooth_function_compact_support_iff hSmooth K
    (smooth_test_inclusion hSmooth theta)).1 hSupp.
have hCompact := continuous_compact
  (continuous_subspaceT (@euclidean_distribution_norm_to_inner R m)) (smooth_compact_is_compact K).
change (@compact T ((fun x : X => x) @` C)) in hCompact.
rewrite image_id in hCompact.
have hTest : is_elliptic_system_test U (tv theta).
  split.
    by move=> i; exact: smooth_test_value_smooth hSmooth theta i.
  by exists C; split=> //; split.
have hWhole := (@elliptic_test_whole_extension R m k U (tv theta) hTest).1.
have [a [hA hDiv]] := @mk2_6_4_covector_divergence_integral R m k U C hU hCompact hC
  (tv theta) F DF (hWhole 1%N) hOff hF.
have hSigned := EFin_inj (measure_integral_unique hA (hAction theta)).
have hEq : a = dv S theta := oppr_inj hSigned.
by rewrite -hEq.
Qed.

Corollary mk2_6_4_L_divergence_action (dF : H -> Hom H R^o) (Dw : X -> H) :
  (forall i j, is_norm_class_one_field NX NS U (fun x => dF (Dw x) (r1 i j)) (DF i j)) ->
  @mk2_6_2_L_action R m k U hU U dF Dw S ->
  forall theta, Int (fun x : T => divF theta x) (dv S theta).
Proof.
move=> hF hL.
apply: (@mk2_6_4_divergence_action (fun x => dF (Dw x)) hF)=> theta.
have h := hL theta.
by rewrite setIid in h.
Qed.

Corollary mk2_6_4_T_divergence_action (A : X -> S_m H R^o 2) (Du : X -> H) :
  (forall i j, is_norm_class_one_field NX NS U
    (fun x => elliptic_form_value (A x) (r1 i j) (Du x)) (DF i j)) ->
  @mk2_6_2_T_action R m k U hU U A Du S ->
  forall theta, Int (fun x : T => divF theta x) (dv S theta).
Proof.
move=> hF hT.
pose field x (t : H) := (elliptic_form_value (A x) t (Du x) : R^o).
have hLinear x : linear (field x).
  by move=> a s t; rewrite /field (bilDl (elliptic_form_symmetric_bilinear (A x)).1)
    (bilZl (elliptic_form_symmetric_bilinear (A x)).1).
pose F x := @HomMap R H R^o (field x) (introT (asboolP _) (hLinear x)).
apply: (@mk2_6_4_divergence_action F hF)=> theta.
have h := hT theta.
by rewrite setIid in h.
Qed.
End DivergenceAction.
