(** Allard (1972), proof of 4.6(3), p. 438, applied in 5.3.
    Test the first variation by a scalar function times a
    fixed tangential vector. Allard 2.3(4) identifies its
    tangential divergence with the corresponding derivative. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  InnerMetric InnerNorm HilbertFormCompactness Hom
  RealNormUP NormDifferentialUP NormDifferentialLinear
  NormRegularity NormRegularityOperations NormRegularityBilinear NormDifferentialScalarProduct
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureIntegralUP MeasureIntegralAlmostEquality
  SummableRealFunctionUP.
From Allard Require Import AllardGrassmann AllardVarifolds AllardHomInnerProduct
  AllardOrthogonalProjectors AllardFirstVariation AllardFirstVariationFunctional.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AllardStationaryPlaneTests.
Variables (R : realType) (k n : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation hN := (inner_norm_real_norm P).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation GB := (grassmann_bundle R n k).
Local Notation pi := (@grassmann_bundle_point R n k).
Variables (V : set GB -> \bar R) (T : projection_grassmann R n k).
Local Notation L := (set_val T : Hom E E).

Theorem allard_stationary_plane_directional_integral (G K : set X) v
    (phi : E -> R^o) (Dphi : E -> Hom E R^o) :
  is_varifold V -> open G -> is_stationary_in V G ->
  measure_almost_everywhere_on V (pi @^-1` G) [set z | z.2 = T] ->
  L v = v -> compact K -> K `<=` G ->
  norm_class_all_orders hN hAbs setT phi ->
  (forall x, has_norm_differential N abs setT phi x (Dphi x)) ->
  (forall x, ~ K x -> phi x = 0) ->
  (forall x, ~ G x -> Dphi x = 0) ->
  is_measure_integral V (real_total_integrand (fun z : GB => Dphi z.1 v)) 0%E.
Proof.
move=> is_V open_G stationary plane_ae fixed_v compact_K K_G
  smooth_phi derivative_phi phi_off derivative_off.
pose g : E -> E := fun x => (phi x : R) *: v.
pose Dg x := rank_one_map (Dphi x) v.
have full_interior x : norm_domain_interior N setT x.
  by exists 1; split; first exact: ltr01.
have smooth_g : norm_class_all_orders hN hN setT g.
  move=> j; apply: (@norm_class_scalar_product R E E N N hN hN setT phi
    (fun _ => v) j (smooth_phi j)).
  by apply: norm_class_constant=> x _; exact: full_interior.
have differential_g x : has_norm_differential N N setT g x (Dg x).
  have const_v := @norm_differential_constant R E E N N hN hN setT x v (full_interior x).
  have product := @norm_differential_scalar_product R E E N N hN hN setT phi (fun _ => v)
    x (Dphi x) 0 (derivative_phi x) const_v.
  have eq_D : scalar_vector_product_linear_term (phi x) v (Dphi x) 0 = Dg x.
    rewrite /scalar_vector_product_linear_term scaler0 addr0.
    by apply: hom_ext=> h; rewrite hom_compE /Dg rank_one_mapE.
  by rewrite eq_D in product.
have zero_g x : ~ K x -> g x = 0.
  by move=> hx; rewrite /g (phi_off x hx) scale0r.
have test_g := @test_field_intro R n g Dg K smooth_g differential_g compact_K zero_g.
have support_G : closure [set x : X | g x <> 0] `<=` G.
  have closed_K := compact_closed (@metric_hausdorff R X) compact_K.
  apply: subset_trans _ K_G.
  rewrite ((closure_id K).1 closed_K); apply: closureS=> x hx.
  by case: (pselect (K x))=> // outside; exfalso; exact: hx (zero_g x outside).
have [M [positive_M bound_g]] := test_field_bounded test_g.
have first_bound := first_variation_bound is_V test_g support_G positive_M bound_g.
have zero_mass : first_variation_open_mass V G = 0%E.
  exact: (eq_trans (esym (total_first_variation_open V open_G)) stationary).
have first_zero : first_variation V Dg = 0.
  by move: first_bound; rewrite zero_mass mule0 lee_fin normr_le0=> /eqP.
have integral := first_variation_integral is_V test_g.
rewrite first_zero in integral.
apply: (@measure_integral_almost_equal R GB V (varifold_measure is_V)
  (real_total_integrand (simplified_first_variation_integrand Dg)) _ 0%:E integral).
have plane_implication := (measure_almost_everywhere_on_implication _ _ _).1 plane_ae.
apply: (measure_almost_everywhere_mono (varifold_measure is_V) _ plane_implication)=> z hz.
exists (Dphi z.1 v)%:E; split; last by rewrite real_total_integrand_graph.
rewrite real_total_integrand_graph; congr (_%:E).
rewrite /simplified_first_variation_integrand /Dg.
rewrite (allard_2_3_4 (projection_grassmannP z.2)).
case: (pselect (G z.1))=> hzG.
- by rewrite (hz hzG) fixed_v.
- by rewrite (derivative_off z.1 hzG) !hom_zeroE.
Qed.

End AllardStationaryPlaneTests.
