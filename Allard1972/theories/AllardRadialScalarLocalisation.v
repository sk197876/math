(** Allard (1972), proof of 5.2(2)(b), p. 447.
    A compact set of radii inside the positive open
    interval has a smooth cutoff supported within the
    interval. Apply the one-dimensional instance of
    the compact smooth localisation used in 5.1(1). *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  functions reals topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness NormMetric RealNormUP NormRegularity
  EuclideanOneCoordinate EuclideanScalarCurveEmbedding EuclideanDistributionMeasureContext
  RealMetricBackground NormMetricScaleContinuity CompactSupportFunctionUP.
From Allard Require Import AllardRadialSmoothLocalisation AllardRadialScalarCoordinate.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialScalarLocalisation.
Variable R : realType.
Local Notation IP := (@euclidean_inner_productP R 1).
Local Notation X := (inner_metric_space IP).
Local Notation XN := (real_norm_metric_space (inner_norm_real_norm IP)).
Local Notation S := (real_line_metric R).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation e := (@euclidean_one_embed R).
Local Notation p := (@euclidean_one_project R).

Theorem allard_radial_scalar_localisation (O K : set S) :
  open O -> compact K -> K `<=` O ->
  exists chi : S -> R,
    [ /\ compactly_supported_continuous_functions chi,
      norm_class_all_orders hAbs hAbs setT chi,
      real_function_support chi `<=` O,
      (forall t, 0 <= chi t <= 1) & forall t, K t -> chi t = 1 ].
Proof.
move=> open_O compact_K K_O.
have continuous_e : continuous (e : S -> X).
  apply: (@metric_fixed_lipschitz_continuous R S X _ 1 ler01)=> u v.
  by rewrite euclidean_one_scalar_isometry mul1r.
have continuous_p : continuous (p : X -> S).
  apply: (@metric_fixed_lipschitz_continuous R X S _ 1 ler01)=> u v.
  by rewrite -euclidean_one_scalar_isometry !euclidean_one_projectK mul1r.
pose O' := (p : X -> S) @^-1` O.
pose K' := (e : S -> X) @` K.
have open_O' : open O' := (continuousP _).1 continuous_p O open_O.
have compact_K' : compact K' := continuous_compact (continuous_subspaceT continuous_e) compact_K.
have K'_O' : K' `<=` O'.
  move=> x [t Kt <-]; change (O (p (e t))); by rewrite euclidean_one_embedK; exact: K_O.
have [f [Df [H [C [M [[open_H [K'_H on_H]] [compact_C [C_O' off_C]]
    [continuous_f range_f] [smooth_f differential_f] _]]]]]] :=
  @allard_radial_smooth_localisation R 1 O' K' open_O' compact_K' K'_O'.
have compact_CN : @compact XN C.
  have h := continuous_compact (continuous_subspaceT (@euclidean_distribution_inner_to_norm R 1)) compact_C.
  by rewrite image_id in h.
have [smooth_chi compact_chi _ _] := @allard_radial_scalar_coordinate R C f Df compact_CN smooth_f
  (fun x outside => (off_C x outside).1) differential_f.
exists (fun t => f (e t)); split=> //.
- have compact_image := continuous_compact (continuous_subspaceT continuous_p) compact_C.
  apply: subset_trans (real_function_support_in_closed_set
    (compact_closed (@metric_hausdorff R S) compact_image) _) _.
  + move=> t outside.
    have outside_C : ~ C (e t).
      move=> inside; apply: outside.
      by exists (e t); rewrite // euclidean_one_embedK.
    exact: (off_C (e t) outside_C).1.
  + by move=> t [x Cx <-]; exact: C_O' x Cx.
- move=> t Kt; apply: on_H; apply: K'_H; by exists t.
Qed.

End RadialScalarLocalisation.
