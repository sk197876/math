(** Allard (1972), 4.2 and 5.1(1), pp. 435 and 445.
    A smooth compact cutoff in an open set of finite variation
    gives a globally finite, Radon first variation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology normedtype lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerProductUP InnerNormInequalities
  HilbertFormCompactness Hom FiniteCoordinates RealNormUP NormRegularity NormDifferentialUP
  NormDifferentialScalarProduct RealMetricBackground
  MeasureUP MeasureBasic RadonMeasureUP ProperMapUP SummableRealFunctionUP ExtendedRealOrderTopology
  MeasureDensity StructureEuclideanFiniteRadon.
From Allard Require Import AllardGrassmann AllardVarifolds AllardWeakTopology AllardOrthogonalProjectors
  AllardFirstVariationFunctional AllardWeightedFirstVariation AllardRadialCompactError.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeightedVariationFinite.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space IP).
Local Notation S := (real_line_metric R).
Local Notation N := (inner_norm IP).
Local Notation GB := (grassmann_bundle R n k).
Local Notation point := (@grassmann_bundle_point R n k).
Variables (V : set GB -> \bar R) (chi : X -> R^o) (Dchi : X -> Hom E R^o).
Local Notation WV := (measure_with_density V (real_total_integrand (fun z : GB => chi z.1))).

Theorem allard_weighted_variation_finite (G K : set X) (C : R) :
  is_varifold V -> open G -> (total_first_variation V G < +oo)%E ->
  compact K -> K `<=` G -> 0 <= C ->
  continuous (chi : X -> S) -> (forall x, 0 <= chi x <= 1) ->
  norm_class_all_orders (inner_norm_real_norm IP) (@scalar_absolute_value_norm R) setT chi ->
  (forall x, has_norm_differential N (fun t : R^o => `|t|) setT chi x (Dchi x)) ->
  (forall x, ~ K x -> chi x = 0 /\ Dchi x = 0) ->
  (forall x v, N v <= 1 -> `|Dchi x v| <= C) ->
  (total_first_variation WV setT < +oo)%E /\ is_radon_measure (total_first_variation WV).
Proof.
move=> is_V open_G finite_G compact_K K_G C0 continuous_chi range_chi smooth_chi diff_chi off_K bound_Dchi.
have positive_chi x : 0 <= chi x := (andP (range_chi x)).1.
have is_W := allard_weighted_varifold is_V continuous_chi positive_chi.
have [measure_V radon_V] := is_V.
have projector_bound (T : projection_grassmann R n k) (v : E) :
    N ((set_val T : Hom E E) v) <= N v.
  pose L := (set_val T : Hom E E).
  have pair := allard_2_3_2 (projection_grassmannP T) v.
  case: (eqVneq (L v) 0)=> [zero | nonzero].
  - rewrite -/L zero inner_norm0; exact: inner_norm_nonnegative.
  - have pos : 0 < N (L v) by rewrite inner_norm_gt0.
    have comparison : N (L v)^+2 <= N (L v) * N v.
      rewrite pair; exact: inner_cauchy_upper IP (L v) v.
    by rewrite expr2 (ler_pM2l pos) in comparison.
have finite_variation : (total_first_variation WV setT < +oo)%E.
  pose budget := (total_first_variation V G + (C*fine (V (point @^-1` K)))%:E)%E.
  apply: (@le_lt_trans _ _ budget _); last first.
    by rewrite /budget; move: finite_G; case: (total_first_variation V G)=> // v _; rewrite -EFinD ltry.
  rewrite (@total_first_variation_open R n k WV setT openT) /first_variation_open_mass.
  apply: ge_ereal_sup.
  move=> _ [g [Dg [[test_g _ g_bound] ->]]].
  pose h x := chi x *: g x.
  pose Dh x := scalar_vector_product_linear_term (chi x) (g x) (Dchi x) (Dg x).
  have test_h := test_field_product smooth_chi diff_chi test_g.
  have support_h : closure [set x : X | h x <> (0 : E)] `<=` G.
    apply: subset_trans _ K_G.
    have closed_K := compact_closed (@metric_hausdorff R X) compact_K.
    rewrite ((closure_id K).1 closed_K).
    apply: closureS=> x hx.
    case: (pselect (K x))=> // outside.
    exfalso; apply: hx.
    by rewrite /h (off_K x outside).1 scale0r.
  have bound_h x : N (h x) <= 1.
    rewrite /h inner_normZ (ger0_norm (positive_chi x)) -[1]mul1r.
    exact: ler_pM (positive_chi x) (inner_norm_nonnegative IP _) (andP (range_chi x)).2 (g_bound x).
  have variation_bound := @first_variation_bound R n k V G h Dh 1 is_V test_h support_h ltr01 bound_h.
  rewrite mul1e -total_first_variation_open // in variation_bound.
  have normal_bound : ((first_variation V Dh)%:E <= total_first_variation V G)%E.
    have abs_bound : ((first_variation V Dh)%:E <= (`|first_variation V Dh|)%:E)%E by rewrite lee_fin ler_norm.
    exact: le_trans abs_bound variation_bound.
  pose error (z : GB) := Dchi z.1 ((set_val z.2 : Hom E E) (g z.1)).
  have [compact_error formula] := @allard_weighted_first_variation R n k V chi Dchi g Dg
    is_V continuous_chi positive_chi smooth_chi diff_chi test_g.
  have error_bound := @allard_radon_compact_value_bound R GB V (point @^-1` K) error C measure_V radon_V
    (@grassmann_bundle_point_proper R n k K compact_K) compact_error C0
    (fun z => bound_Dchi z.1 _ (le_trans (projector_bound z.2 (g z.1)) (g_bound z.1))) _.
  have off_error z : ~ (point @^-1` K) z -> error z = 0.
    by move=> outside; rewrite /error (off_K z.1 outside).2 hom_zeroE.
  have lower_error : - radon_value V error <= C*fine (V (point @^-1` K)).
    apply: le_trans _ (error_bound off_error).
    by rewrite -normrN; exact: ler_norm.
  have error_ereal : ((- radon_value V error)%:E <= (C*fine (V (point @^-1` K)))%:E)%E.
    by rewrite lee_fin.
  have summed := leeD normal_bound error_ereal.
  rewrite -EFinD in summed.
  rewrite formula.
  exact: summed.
split; first exact: finite_variation.
exact: (@structure_euclidean_finite_borel_radon R n _ (total_first_variation_is_measure is_W)
  (total_first_variation_borel_regular is_W) finite_variation).
Qed.

End WeightedVariationFinite.
