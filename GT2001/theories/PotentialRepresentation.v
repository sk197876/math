(** Gilbarg and Trudinger (2001), Lemma 7.14, p. 161.
    Fubini and the polar formula for the order-one potential of a
    smooth compact test with a common truncation radius. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric NormClassOneUP EuclideanLebesgueDimensions EuclideanBallVolume
  LebesgueScalarMeasure HausdorffMeasure HausdorffUnitSphereMass
  MeasureUP MeasureBasic MeasureRestriction RestrictedAlmostEverywhere
  MeasureAlmostUP MeasureAlmostBasic MeasureSubsetIntegral MeasureIntegralUP
  MeasureIntegralUniqueness MeasureIntegralGraphEquivalence
  RestrictedIntegralIdentity PartialSubsetIntegralComparison SubsetIntegralNullReplacement
  PartialFunctionUP PartialZeroExtension ExtendedRealOrderTopology PartialProductSections
  CountablyMeasurableUP ProductMeasure ProductFunctionFubini
  ParameterizedIntegral ParameterizedIntegralUP ParameterizedIntegralLaws
  PolarUnitSphereFormula RadialHolderExtensionPolar
  FiniteMeasureBoundedNorm RealSubsetFiniteScale SummableRealFunctionUP.
From GT2001 Require Import PotentialRay.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PotentialRepresentation.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation S := ([set w : T | N w = 1]).
Local Notation H := (@hausdorff_measure R T (n-1)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation L1 := (@lebesgue_scalar_measure R).

Variables (u : X -> R) (Du : X -> Hom X R^o) (x : X) (L : R).
Local Notation I := ([set t : R | (0 < t <= L)%R]).
Local Notation P := ([set t : R | 0 < t]).
Local Notation hL1 := (@lebesgue_scalar_is_measure R).
Local Notation hH := (@hausdorff_measure_is_measure R T (n-1)).
Local Notation mu := (measure_restrict L1 I).
Local Notation sigma := (measure_restrict H S).
Local Notation hm := (measure_restrict_is_measure hL1 I).
Local Notation hs := (measure_restrict_is_measure hH S).
Local Notation radial t w := (Du (x+t*:w) (-w)).
Local Notation join := (real_total_integrand (fun t : R * T => radial t.1 t.2)).
Local Notation g y := (Du (x+y) (-y) / (N y)^+n).
Local Notation kernel := (fun y : T => g y).

(** Formula (7.36) for the smooth test, in coordinates relative to
    x. The integrability conditions concern the original kernels.
    The ray identity, Fubini and radial cancellation give the value. *)
Theorem gt_7_14_smooth_potential_formula :
  (0 < n)%N -> 0 < L ->
  is_norm_class_one_field N (fun z : R^o => `|z|) setT u Du ->
  (forall w, S w -> u (x+L*:w) = 0) ->
  (forall y, L < N y -> Du (x+y) = 0) ->
  measure_measurable H S -> measure_measurable L1 I ->
  is_measure_integrable Leb (real_total_integrand kernel) ->
  (forall t, I t -> exists a : R, is_measure_subset_integral H S
    (real_total_integrand (fun w : T => radial t w)) a%:E) ->
  (exists a, is_measure_integral (product_measure hm hs) join a) ->
  is_countably_measure_measurable_function (product_measure hm hs) (0 : extended_real_line R) join ->
  is_measure_integral Leb (real_total_integrand kernel)
    ((n%:R * euclidean_unit_ball_volume R n) * u x)%R%:E.
Proof.
move=> hn hL hu hEnd hOff hS hI hg hAngular [a hA] hCount.
have [hPolarOrder hRayOrder] := @product_function_fubini R R T mu sigma hm hs join a hA hCount.
have [b [hKernel hB]] := @polar_unit_sphere_integral_formula R n kernel hn hg.
pose V := parameterized_integral sigma (partial_product_vertical_section join).
pose W := parameterized_integral mu (partial_product_horizontal_section join).
pose aS := n%:R * euclidean_unit_ball_volume R n.
have hMass : sigma setT = aS%:E.
  rewrite /measure_restrict setIT; exact: (@hausdorff_unit_sphere_mass R n hn).
have hRadius t c : I t ->
    partial_function_graph V t c <->
    is_measure_subset_integral H S (real_total_integrand (fun w : T => radial t w)) c.
  move=> ht.
  rewrite /V parameterized_integral_specification
    (@restricted_integral_zero_extension_iff R T H hH S _ c hS).
  split; apply: measure_integral_graph_equivalent=> w z;
    rewrite !partial_function_zero_extension_graph; split=> //.
have hPolarRadius t c : I t ->
    partial_function_graph (radial_polar_integrand kernel) t c <->
    partial_function_graph V t c.
  move=> ht.
  have /andP [ht0 htL] : (0 < t <= L) := ht.
  have [d hd] := hAngular t ht.
  have hD : partial_function_graph V t d%:E := (hRadius t d%:E ht).2 hd.
  pose s := t^+n.-1.
  have hs0 : 0 < s by rewrite /s exprn_gt0.
  have he w : S w -> kernel (t*:w) = s^-1 * radial t w.
    move=> hw.
    have h := @gt_7_14_polar_weight R n (Du (x+t*:w)) w t hn ht0 hw.
    change (s * kernel (t*:w) = -Du (x+t*:w) w) in h.
    have eW : radial t w = - Du (x+t*:w) w by rewrite linearN.
    by rewrite eW -h mulrA (mulVf (lt0r_neq0 hs0)) mul1r.
  have hNe : s^-1 != 0 by rewrite invr_eq0 (lt0r_neq0 hs0).
  have hG := @real_subset_integral_multiply_finite_scale R T H hH S
    (fun w : T => kernel (t*:w)) (fun w : T => radial t w) d s^-1
    hNe he hd.
  have hGD := @radial_polar_integrand_positive R n kernel t (s^-1*d) ht0 hG.
  rewrite subn1 -/s mulrAC mulVf ?mul1r ?gt_eqF in hGD => //.
  split=> h.
  - by rewrite (partial_function_single_valued h hGD); exact: hD.
  - by rewrite (partial_function_single_valued h hD); exact: hGD.
have hZeroBeyond t : L < t ->
    partial_function_graph (radial_polar_integrand kernel) t 0%E.
  move=> ht.
  have ht0 := lt_trans hL ht.
  have hz w : S w -> kernel (t*:w) = 0.
    move=> hw.
    have hr : N (t*:w) = t by rewrite inner_normZ (ger0_norm (ltW ht0)) hw mulr1.
    by rewrite (hOff (t*:w)) ?hr // hom_zeroE mul0r.
  have h := @radial_polar_integrand_positive R n kernel t 0 ht0
    (@sphere_integral_zero R n (fun w : T => kernel (t*:w)) hz).
  by rewrite mul0r in h.
have hPolarEq : is_measure_integral L1
    (partial_function_zero_extension (0 : extended_real_line R) I V) b.
  apply: (measure_integral_graph_equivalent _ hB)=> t z.
  change (partial_function_graph (radial_polar_integrand kernel) t z <->
    partial_function_graph (partial_function_zero_extension (0 : extended_real_line R) I V) t z).
  case: (pselect (I t))=> ht.
    rewrite partial_function_zero_extension_on //.
    exact: (hPolarRadius t z ht).
  rewrite partial_function_zero_extension_off //.
  have hz : partial_function_graph (radial_polar_integrand kernel) t 0%E.
    case: (leP t 0)=> [ht0|ht0].
      exact: (@radial_polar_integrand_nonpositive R n kernel t ht0).
    apply: hZeroBeyond; rewrite ltNge; apply/negP=> hLe.
    apply: ht; exact/andP.
  split=> [h | -> //].
  exact: partial_function_single_valued h hz.
have hBE := (@restricted_integral_zero_extension_iff R R L1 hL1 I V b hI).2 hPolarEq.
have eab : a = b := measure_integral_unique hPolarOrder hBE.
have hRay w : S w -> is_measure_integral mu
    (partial_product_horizontal_section join w) (u x)%:E.
  move=> hw.
  have h := @gt_7_14_ray_integral R n u Du x w L hu (ltW hL) (hEnd w hw).
  have hConst : (-1 : R) != 0 by rewrite oppr_eq0 oner_neq0.
  have hLinear t : radial t w = -1 * Du (x+t*:w) w.
    by rewrite linearN mulN1r.
  have hN := @real_subset_integral_multiply_finite_scale R R L1 hL1 `[0,L]
    (fun t => radial t w) (fun t => Du (x+t*:w) w) (-u x) (-1) hConst (fun t _ => hLinear t) h.
  rewrite mulN1r opprK in hN.
  have hOuter : is_measure_subset_integral L1 I
      (real_total_integrand (fun t => radial t w)) (u x)%:E.
    apply: (@subset_integral_null_replacement R R L1 (real_total_integrand (fun t => radial t w))
      `[0,L] I [set (0:R)] (u x)%:E hL1 (@lebesgue_scalar_singleton R 0) _ hN).
    move=> t ht.
    have ht0 : t != 0 by apply/eqP=> he; apply: ht; exact: he.
    rewrite /mkset !in_itv /= (lt_neqAle 0 t) eq_sym ht0 /=.
    by [].
  have hR := (@restricted_integral_zero_extension_iff R R L1 hL1 I _ _ hI).2 hOuter.
  apply: (measure_integral_graph_equivalent _ hR)=> t z.
  by [].
have hConstant := @finite_measure_constant_integral R T sigma hs aS (u x) hMass.
have hAlmost : measure_almost_everywhere sigma [set w |
    is_measure_integral mu (partial_product_horizontal_section join w) (u x)%:E].
  apply/(restricted_almost_everywhere_iff H S).
  apply: (measure_almost_everywhere_mono hH _ (measure_almost_everywhere_true hH)).
  by move=> w _ hw; exact: hRay.
have hInner := @parameterized_integral_total_outer_transfer R T R sigma mu hs
  (partial_product_horizontal_section join) (fun _ => (u x)%:E) _ hAlmost hConstant.
have e := measure_integral_unique hRayOrder hInner.
change (is_measure_integral Leb (real_total_integrand kernel) (aS*u x)%:E).
by rewrite mulrC -e eab.
Qed.
End PotentialRepresentation.
