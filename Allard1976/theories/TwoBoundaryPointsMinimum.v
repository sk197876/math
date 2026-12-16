(** Allard and Almgren (1976), Lemma 3(1)(a), p. 88, in
    Euclidean space. For support at most one boundary point,
    the compactly cut-off displacement field vanishes there
    and has tangential divergence one on the weight support. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions reals ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerProductUP
  Bilinear Hom TensorUP HilbertFormCompactness NormDifferentialUP NormDifferentialDirectional NormDifferentialLocalAgreement
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic RadonMeasureUP RadonSupport
  SummableRealFunctionUP MeasureIntegralUP MeasureIntegralUniqueness MeasureConullZeroIntegral MeasureNonnegativeZero
  PartialExtendedOrderLoci PartialFunctionUP PartialFunctionBasic MeasureSupport.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariation AllardFirstVariationFunctional
  AllardFirstVariationRepresentation.
From Allard1976 Require Import TwoBoundaryPointsCoercivity TwoBoundaryPointsDifferential
  TwoBoundaryPointsDivergence TwoBoundaryPointsRadialTest.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TwoBoundaryPointsMinimum.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation dot := (@euclidean_inner_product R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation X := (inner_metric_space IP).
Local Notation GB := (grassmann_bundle R n 1).
Local Notation Id := (hom_of_linear (linear_id E)).

Theorem allard_almgren_3_1_no_single_boundary_point (V : set GB -> \bar R) (b : X) :
  is_varifold V -> is_radon_measure (total_first_variation V) ->
  compact (measure_support (varifold_weight V)) ->
  measure_support (total_first_variation V) `<=` [set b] -> V setT = 0%E.
Proof.
move=> is_V radon_var compact_support boundary.
have measure_V := varifold_measure is_V.
have [g [Dg [test_g [vanishes agreement]]]] := @allard_almgren_3_1_compact_radial_test R n Id 0 b
  (measure_support (varifold_weight V)) compact_support.
have zero_g x : measure_support (total_first_variation V) x -> g x = 0.
  move=> supported; have -> := boundary x supported.
  by apply: vanishes; rewrite subrr hom_of_linearE.
have measure_var := total_first_variation_is_measure is_V.
have [eta [_ _ _ repr]] := allard_4_3_2 is_V radon_var.
have integral_zero : is_measure_integral (total_first_variation V)
    (real_total_integrand (fun x : X => dot (g x) (eta x))) 0%E.
  apply: (measure_almost_zero_integral measure_var).
  apply: (measure_almost_everywhere_mono measure_var _ (radon_support_complement_null measure_var radon_var)).
  by move=> x supported; apply/real_total_integrand_graph; rewrite zero_g // (bil0l (inner_bilinear IP)).
have var_zero := EFin_inj (measure_integral_unique (repr g Dg test_g) integral_zero).
have [F [differentiate formula]] := @allard_almgren_3_1_radial_field_differential R n Id 0 b.
have differential x : has_norm_differential N N setT (allard_almgren_3_1_radial_field Id 0 b) x Id.
  have same : F x = Id by apply: hom_ext=> y; rewrite formula mulr0 !mul0r !scale0r !addr0.
  by move: (differentiate x); rewrite same.
have at_support x : measure_support (varifold_weight V) x -> Dg x = Id.
  move=> supported; have [rho [rho0 same]] := agreement x supported.
  have local := @norm_differential_local_agreement R E E N N hN setT setT
    (allard_almgren_3_1_radial_field Id 0 b) g x Id rho rho0 (fun _ _ => iff_refl _)
    (fun h near _ => esym (same h near)) (differential x).
  exact: (@norm_differential_unique R E E N N hN hN setT g x (Dg x) Id (test_field_differential test_g x) local).
pose I := @simplified_first_variation_integrand R n 1 Dg.
have weight_support : measure_almost_everywhere V [set z : GB | measure_support (varifold_weight V) z.1].
  have [weight_measure weight_radon] := allard_3_1 is_V.
  exact: (radon_support_complement_null weight_measure weight_radon).
have divergence z : measure_support (varifold_weight V) z.1 -> I z = 1.
  move=> supported; rewrite /I /simplified_first_variation_integrand (at_support _ supported).
  have [e [unit [_ trace]]] := allard_almgren_3_1_line_divergence Id z.2.
  have square := inner_norm_sqr IP e.
  by move: square; rewrite unit expr1n=> square; rewrite trace hom_of_linearE -square.
have nonnegative_ae : measure_almost_everywhere V (partial_extended_nonnegative_locus (real_total_integrand I)).
  apply: (measure_almost_everywhere_mono measure_V _ weight_support)=> z supported.
  exists (1:R)%:E; split; first by rewrite real_total_integrand_graph divergence.
  by rewrite lee_fin ler01.
have integral_I : is_measure_integral V (real_total_integrand I) 0%E.
  by move: (first_variation_integral is_V test_g); rewrite var_zero.
have I_zero := nonnegative_integral_zero_almost_equal measure_V integral_I nonnegative_ae.
have impossible : measure_almost_everywhere V set0.
  apply: (measure_almost_everywhere_mono measure_V _ (measure_almost_everywhere_and measure_V weight_support I_zero)).
  move=> z [supported [value [graph_I graph_zero]]].
  move/real_total_integrand_graph: graph_I; rewrite divergence //.
  change (0%E = value) in graph_zero.
  rewrite -graph_zero=> equal.
  have positive : (0 < (1:R)%:E)%E by rewrite lte_fin ltr01.
  by move: positive; rewrite equal ltxx.
by move: impossible; rewrite /measure_almost_everywhere setC0.
Qed.

End TwoBoundaryPointsMinimum.
