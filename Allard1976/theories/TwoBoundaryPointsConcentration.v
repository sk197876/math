(** Allard and Almgren (1976), proof of 3(1), p. 89, in
    Euclidean space. For the compactly supported test that agrees
    with the radial field near the weight support, the polar
    representation makes its first variation zero. The nonnegative
    tangential divergence then forces both transverse terms to vanish. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets functions
  reals ereal topology lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  InnerProductUP Bilinear Hom HilbertFormCompactness NormDifferentialLocalAgreement
  NormDifferentialDirectional MeasureUP MeasureBasic MeasureSupport MeasureAlmostUP MeasureAlmostBasic
  RadonMeasureUP RadonSupport SummableRealFunctionUP MeasureIntegralUP MeasureIntegralUniqueness
  MeasureConullZeroIntegral MeasureNonnegativeZero
  PartialExtendedOrderLoci PartialFunctionUP PartialFunctionBasic.
From Allard Require Import AllardGrassmann AllardVarifolds AllardOrthogonalComplement
  AllardFirstVariation AllardFirstVariationFunctional AllardFirstVariationRepresentation.
From Allard1976 Require Import TwoBoundaryPointsCoercivity TwoBoundaryPointsDivergence.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section TwoBoundaryPointsConcentration.
Variables (R : realType) (n : nat).
Local Notation E := (R_n R n).
Local Notation dot := (@euclidean_inner_product R n).
Local Notation IP := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm IP).
Local Notation hN := (inner_norm_real_norm IP).
Local Notation X := (inner_metric_space IP).
Local Notation GB := (grassmann_bundle R n 1).
Local Notation pi := (@grassmann_bundle_point R n 1).
Local Notation G := (projection_grassmann R n 1).

Theorem allard_almgren_3_1_radial_test_concentration (T : G) (D r : R) (a : X)
    (V : set GB -> \bar R) (g : E -> E) (Dg : E -> Hom E E) :
  0 < D -> 0 <= r -> 4*D*r^+2 <= 1/4 -> is_varifold V ->
  is_radon_measure (total_first_variation V) -> @is_first_variation_test_field R n setT g Dg ->
  (forall x, measure_support (total_first_variation V) x -> g x = 0) ->
  let Q := orthogonal_projector_perp (set_val T : Hom E E) in
  (forall x, measure_support (varifold_weight V) x ->
    N (x-a) <= r /\ exists rho : R, 0 < rho /\ forall h, N h < rho ->
      g (x+h) = allard_almgren_3_1_radial_field Q D a (x+h)) ->
  measure_almost_everywhere V [set z : GB | Q (z.1-a) = 0 /\
    exists e : E, N e = 1 /\ (set_val z.2 : Hom E E) e = e /\ Q e = 0].
Proof.
move=> D0 r0 small is_V radon_var test_g zero_g Q agreement.
have measure_V := varifold_measure is_V.
have measure_var := total_first_variation_is_measure is_V.
have [eta [_ _ _ repr]] := allard_4_3_2 is_V radon_var.
have var_zero : first_variation V Dg = 0.
  have zero_integral : is_measure_integral (total_first_variation V)
      (real_total_integrand (fun x : X => dot (g x) (eta x))) 0%E.
    apply: (measure_almost_zero_integral measure_var).
    apply: (measure_almost_everywhere_mono measure_var _ (radon_support_complement_null measure_var radon_var)).
    by move=> x in_support; apply/real_total_integrand_graph; rewrite zero_g // (bil0l (inner_bilinear IP)).
  have same := measure_integral_unique (repr g Dg test_g) zero_integral.
  exact: (EFin_inj same).
have [F [differentiate coercive]] := @allard_almgren_3_1_radial_field_divergence R n T D r a
  (ltW D0) r0 small.
have at_support x : measure_support (varifold_weight V) x -> Dg x = F x.
  move=> supported.
  have [_ [rho [rho0 same]]] := agreement x supported.
  have local := @norm_differential_local_agreement R E E N N hN setT setT
    (allard_almgren_3_1_radial_field Q D a) g x (F x) rho rho0 (fun _ _ => iff_refl _)
    (fun h near _ => esym (same h near)) (differentiate x).
  exact: (@norm_differential_unique R E E N N hN hN setT g x (Dg x) (F x) (test_field_differential test_g x) local).
pose I := @simplified_first_variation_integrand R n 1 Dg.
have bound z : measure_support (varifold_weight V) (pi z) ->
    exists e : E, N e = 1 /\ (set_val z.2 : Hom E E) e = e /\
      1/2*N (Q e)^+2 + D/4*N (Q (z.1-a))^+2 <= I z.
  move=> supported.
  rewrite /I /simplified_first_variation_integrand (at_support _ supported).
  exact: (coercive z.1 z.2 (agreement _ supported).1).
have weight_support : measure_almost_everywhere V [set z | measure_support (varifold_weight V) (pi z)].
  have [weight_measure weight_radon] := allard_3_1 is_V.
  change (measure_almost_everywhere (varifold_weight V) (measure_support (varifold_weight V))).
  exact: (radon_support_complement_null weight_measure weight_radon).
have nonnegative z : measure_support (varifold_weight V) (pi z) -> 0 <= I z.
  move=> supported; have [e [_ [_ lower]]] := bound z supported.
  exact: le_trans (addr_ge0 (mulr_ge0 (divr_ge0 ler01 (ler0n R 2)) (sqr_ge0 _))
    (mulr_ge0 (divr_ge0 (ltW D0) (ler0n R 4)) (sqr_ge0 _))) lower.
have nonnegative_ae : measure_almost_everywhere V (partial_extended_nonnegative_locus (real_total_integrand I)).
  apply: (measure_almost_everywhere_mono measure_V _ weight_support)=> z supported.
  exists ((I z)%:E); split; first by apply/real_total_integrand_graph.
  by rewrite lee_fin; exact: nonnegative.
have integral_I : is_measure_integral V (real_total_integrand I) 0%E.
  by move: (first_variation_integral is_V test_g); rewrite var_zero.
have I_zero := nonnegative_integral_zero_almost_equal measure_V integral_I nonnegative_ae.
apply: (measure_almost_everywhere_mono measure_V _ (measure_almost_everywhere_and measure_V weight_support I_zero)).
move=> z [supported [value [graph_I graph_zero]]].
have zero_I : I z = 0.
  move/real_total_integrand_graph: graph_I=> equal_I.
  change (0%E = value) in graph_zero.
  exact: (EFin_inj (etrans equal_I (esym graph_zero))).
have [e [unit [tangent lower]]] := bound z supported.
rewrite zero_I in lower.
have dist0 := inner_norm_nonnegative IP (Q (z.1-a)).
have transverse0 := inner_norm_nonnegative IP (Q e).
have c0 : 0 < D/4 by rewrite divr_gt0 ?ltr0n.
have half0 : 0 < (1/2:R) by rewrite divr_gt0 ?ltr0n.
have position_term0 := mulr_ge0 (ltW c0) (sqr_ge0 (N (Q (z.1-a)))).
have tangent_term0 := mulr_ge0 (ltW half0) (sqr_ge0 (N (Q e))).
have dist_zero : N (Q (z.1-a)) = 0.
  apply/eqP; rewrite eq_le dist0 andbT leNgt; apply/negP=> positive.
  have position_positive := mulr_gt0 c0 (exprn_gt0 2 positive).
  by move: (lt_le_trans (ltr_wpDl tangent_term0 position_positive) lower); rewrite ltxx.
have transverse_zero : N (Q e) = 0.
  apply/eqP; rewrite eq_le transverse0 andbT leNgt; apply/negP=> positive.
  have tangent_positive := mulr_gt0 half0 (exprn_gt0 2 positive).
  by move: (lt_le_trans (ltr_wpDr position_term0 tangent_positive) lower); rewrite ltxx.
split.
- by apply/eqP; rewrite -(inner_norm_eq0 IP) dist_zero.
- exists e; split=> //; split=> //.
  by apply/eqP; rewrite -(inner_norm_eq0 IP) transverse_zero.
Qed.

End TwoBoundaryPointsConcentration.
