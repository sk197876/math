(** Allard (1972), 4.6(2), p. 438, for a linear zero
    set. Multiply the linear defining equation by a
    smooth compact cutoff and apply 4.6(1). On the
    plateau the derivative is the original equation. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  cardinality reals ereal topology normedtype subtype_topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness Hom MetricSubsetBackground RealNormUP NormOpenDomainLaws NormOpenTopology
  NormRegularity NormRegularityOperations NormRegularityBilinear NormDifferentialUP NormDifferentialLocal
  NormDifferentialLinear NormDifferentialScalarProduct MeasureUP MeasureBasic MeasurePushforward
  MeasureSupport MeasureAlmostUP MeasureAlmostBasic.
From Allard Require Import AllardGrassmann AllardVarifolds AllardLocalVarifolds
  AllardLocalFirstVariation AllardLocalVarifoldOpenRestriction AllardBesicovitchMeasures
  AllardZeroSetTangencyOpen AllardRadialSmoothLocalisation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LinearSupportTangency.
Variables (R : realType) (n k : nat).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation E := (R_n R n).
Local Notation X := (inner_metric_space IP).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variable U : set X.
Local Notation L := (@metric_subset R GB (pi @^-1` U)).
Local Notation inc := (set_val : L -> GB).
Variable V : set L -> \bar R.
Local Notation ambient := (@allard_local_to_ambient R n k U V).
Local Notation mu := (varifold_weight ambient).
Local Notation eta := (@allard_local_total_first_variation R n k U V).
Variable lin : Hom E R^o.
Local Notation tangency := [set z : L | forall w : E,
  lin ((set_val (inc z).2 : Hom E E) w) = 0].

Theorem allard_4_6_2_linear_support_tangency :
  open U -> allard_local_varifold V ->
  (forall C : set X, compact C -> C `<=` U -> (eta C < +oo)%E) ->
  norm_bounded_linear N abs lin ->
  (forall x, measure_support mu x -> lin x = 0) ->
  measure_almost_everywhere V tangency.
Proof.
move=> open_U is_V finite_V bounded_lin linear_zero.
have measure_V := is_V.1.
have measure_mu := measure_pushforward_is_measure pi (measure_pushforward_is_measure inc measure_V).
have support_ae : measure_almost_everywhere V [set z : L | measure_support mu (inc z).1].
  exact: (allard_support_complement_null measure_mu).
have [K [O [compact_K open_O _ covers]]] := @open_set_compact_exhaustion R n U open_U.
have local j : measure_almost_everywhere_on V (inc @^-1` (pi @^-1` O j)) tangency.
  have [chi [Dchi [H [C [M [[open_H [K_H plateau]] [compact_C [C_U off_C]]
      [continuous_chi range_chi] [smooth_chi diff_chi] _]]]]]] :=
    @allard_radial_smooth_localisation R n U (K j) open_U (compact_K j).1 (compact_K j).2.
  pose f (x : E) := (chi x * lin x : R^o).
  pose Df (x : E) := scalar_vector_product_linear_term (chi x) (lin x) (Dchi x) lin.
  have class_lin p : norm_class hN hAbs setT lin p.
    exact: (@norm_class_linear R E R^o N abs hN hAbs setT lin p
      (fun x _ => norm_full_domain_interior N x) bounded_lin).
  have class_f p : norm_class hN hAbs setT f p.
    exact: (@norm_class_scalar_product R E R^o N abs hN hAbs setT chi lin p (smooth_chi p) (class_lin p)).
  have diff_f x : has_norm_differential N abs setT f x (Df x).
    have diff_lin := @norm_differential_linear R E R^o N abs hN hAbs setT x lin
      (norm_full_domain_interior N x) bounded_lin.
    exact: (@norm_differential_scalar_product R E R^o N abs hN hAbs setT chi lin x
      (Dchi x) lin (diff_chi x) diff_lin).
  have support_sub : closure [set x : X | f x != 0] `<=` C.
    have closed_C := compact_closed (@metric_hausdorff R X) compact_C.
    rewrite ((closure_id C).1 closed_C); apply: closureS=> x nonzero.
    apply: contrapT=> outside.
    change (is_true (f x != 0)) in nonzero.
    by rewrite /f (off_C x outside).1 mul0r eqxx in nonzero.
  have compact_f := subclosed_compact (@closed_closure X _) compact_C support_sub.
  have class_on p : norm_class hN hAbs U f p.
    exact: (norm_class_open_restriction (fun _ _ => Logic.I)
      (fun x hx => open_norm_domain_interior open_U hx) (class_f p)).
  have diff_on x : U x -> has_norm_differential N abs U f x (Df x).
    by move=> hx; exact: (norm_differential_restrict (fun _ _ => Logic.I)
      (open_norm_domain_interior open_U hx) (diff_f x)).
  have support_zero x : U x -> measure_support mu x -> f x = 0.
    by move=> _ sx; rewrite /f (linear_zero x sx) mulr0.
  have null := @allard_4_6_1_open R n k U V f Df open_U is_V finite_V class_on diff_on
    compact_f (subset_trans support_sub C_U) support_zero.
  apply/measure_almost_everywhere_on_implication.
  apply: (measure_almost_everywhere_mono measure_V _ (measure_almost_everywhere_and measure_V support_ae null)).
  move=> z [support_z vanishes] Oj w.
  have base_zero : lin (inc z).1 = 0 := linear_zero (inc z).1 support_z.
  have plate : chi (inc z).1 = 1 := plateau _ (K_H _ ((open_O j).2 _ Oj)).
  have zero := vanishes w.
  rewrite /Df /scalar_vector_product_linear_term hom_addE hom_compE hom_scaleE
    base_zero plate in zero.
  change (Dchi (inc z).1 ((set_val (inc z).2 : Hom E E) w) * 0 +
    1 * lin ((set_val (inc z).2 : Hom E E) w) = 0) in zero.
  by rewrite mulr0 mul1r add0r in zero.
apply: (measure_null_subset measure_V _ (@measure_null_countable_union R L nat V measure_V setT
  (fun j => (inc @^-1` (pi @^-1` O j)) `\` tangency) (countableP _) (fun j _ => local j))).
move=> z bad; have [j _ Oj] := covers _ (set_valP z).
by exists j; [exact: Logic.I | split].
Qed.

End LinearSupportTangency.
