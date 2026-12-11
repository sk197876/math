(** Gilbarg and Trudinger (2001), Lemma 7.14, p. 161.
    Average the ray integrals over the unit sphere with the
    normalization in the proof of (7.36). *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric NormClassOneUP EuclideanLebesgueDimensions
  LebesgueScalarMeasure MeasureSubsetIntegral MeasureIntegralUP
  MeasureIntegralGraphEquivalence SummableRealFunctionUP
  PartialFunctionUP PartialZeroExtension ExtendedRealOrderTopology
  ParameterizedIntegral ParameterizedIntegralUP HausdorffMeasure
  HausdorffUnitSphereMass SphereConstantIntegral RealSubsetFiniteScale EuclideanBallVolume.
From GT2001 Require Import PotentialRay.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SphericalRays.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation S := ([set w : T | N w = 1]).
Local Notation H := (@hausdorff_measure R T (n-1)).
Local Notation Leb := (@lebesgue_scalar_measure R).

(** The second display in the proof of Lemma 7.14. A single
    truncation radius works in every unit direction, as it does for
    a smooth function of compact support. The outer integrand is the
    actual inner integral from Federer's Fubini theorem. *)
Theorem gt_7_14_average_rays (u : X -> R) (Du : X -> Hom X R^o) (x : X) (L : R) :
  (0 < n)%N ->
  is_norm_class_one_field N (fun s : R^o => `|s|) setT u Du ->
  0 <= L -> (forall w, S w -> u (x+L*:w) = 0) ->
  is_measure_subset_integral H S
    (parameterized_integral Leb (fun w : T =>
      partial_function_zero_extension (0 : extended_real_line R) `[0,L]
        (real_total_integrand (fun t => Du (x+t*:w) w))))
    (-(n%:R * euclidean_unit_ball_volume R n) * u x)%R%:E.
Proof.
move=> hn hu hL hEnd.
pose a := n%:R * euclidean_unit_ball_volume R n.
pose F := fun _ : T => - u x.
have hMass : H S = a%:E := @hausdorff_unit_sphere_mass R n hn.
have hConst : is_measure_subset_integral H S (real_total_integrand F) (-a * u x)%:E.
  case: (eqVneq (-u x) 0)=> [h0|hNe].
    have ha : -a*u x = 0 by rewrite mulNr -mulrN h0 mulr0.
    have hi := @sphere_constant_subset_integral R n (n-1) 1 0 F (lexx 0)
      (fun w _ => h0).
    rewrite ha.
    by rewrite mul0e in hi.
  have hi := @sphere_constant_subset_integral R n (n-1) 1 1 (fun _ => 1) ler01
    (fun _ _ => erefl).
  rewrite hMass mul1e in hi.
  rewrite mulNr -mulrN mulrC.
  exact: (@real_subset_integral_multiply_finite_scale R T H
    (@hausdorff_measure_is_measure R T (n-1)) S F (fun _ => 1) a (-u x) hNe
    (fun w _ => esym (mulr1 (F w))) hi).
pose section w := partial_function_zero_extension (0 : extended_real_line R) `[0,L]
  (real_total_integrand (fun t => Du (x+t*:w) w)).
pose inner := parameterized_integral Leb section.
have hRay w : S w -> partial_function_graph inner w (-u x)%:E.
  move=> hw; apply/(parameterized_integral_specification Leb section).
  exact: gt_7_14_ray_integral hu hL (hEnd w hw).
apply: (measure_integral_graph_equivalent _ hConst)=> w y.
rewrite !partial_function_zero_extension_graph real_total_integrand_graph.
case: (pselect (S w))=> hw.
  rewrite /F; split=> [[[hS <-]|[hOff _]]|[[hS hy]|[hOff _]]].
  - by left; split; [exact: hS | exact: hRay].
  - by case: (hOff hw).
  - left; split=> //.
    exact: (partial_function_single_valued (hRay w hw) hy).
  - by case: (hOff hw).
by split=> [[[/hw]|h]|[[/hw]|h]]; right.
Qed.
End SphericalRays.
