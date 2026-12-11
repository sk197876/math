(** Allard (1972), 5.1, pp. 443–445.
    The logarithmic rate is the first variation
    evaluated on the printed bounded Borel radial
    field kappa, using the polar integral in 4.3(2). *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerProductUP Bilinear
  NormMetricScaleContinuity TopologicalBorel BorelFunctionUP BorelFunctionBasic BorelFamilyBasic
  MetricClosedBalls MeasureUP MeasurableFunctionUP MeasureIntegralUP MeasureIntegralGraphEquivalence
  RadonMeasureUP MeasureSubsetIntegral PartialFunctionUP PartialZeroExtension
  SummableRealFunctionUP SummableRealArithmetic.
From Allard Require Import AllardGrassmann AllardVarifolds AllardFirstVariationFunctional
  AllardRadialVariationCumulative.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section RadialKappa.
Variables (R : realType) (n k : nat).
Local Notation E := (R_n R n).
Local Notation P := (@euclidean_inner_productP R n).
Local Notation X := (inner_metric_space P).
Local Notation N := (inner_norm P).
Local Notation GB := (grassmann_bundle R n k).
Local Notation cb r := (@metric_closed_ball R X 0 r).
Local Notation inner := (@euclidean_inner_product R n).
Variables (V : set GB -> \bar R).
Local Notation mass t := (fine (varifold_weight V (cb t))).
Local Notation variation := (total_first_variation V).

Definition allard_radial_kappa (t : R) (x : X) : E :=
  if mdist (0 : X) x <= t then (t*mass t)^-1 *: x else 0.

Lemma allard_radial_kappa_bound (t : R) :
  0 < t -> 0 < mass t -> forall x, N (allard_radial_kappa t x) <= (mass t)^-1.
Proof.
move=> t0 mass0 x.
have inv_positive : 0 < (t*mass t)^-1 by rewrite invr_gt0 mulr_gt0.
rewrite /allard_radial_kappa; case: ifP=> hx.
- have x_bound : N x <= t by move: hx; rewrite inner_metric_distanceE sub0r inner_normN.
  rewrite inner_normZ (gtr0_norm inv_positive).
  have compare := ler_wpM2l (ltW inv_positive) x_bound.
  have identity : (t*mass t)^-1*t = (mass t)^-1.
    by rewrite invfM mulrAC mulVf ?gt_eqF // mul1r.
  by rewrite identity in compare.
- by rewrite inner_norm0 invr_ge0 ltW.
Qed.

Lemma allard_radial_kappa_borel (t : R) : is_borel_function (allard_radial_kappa t : X -> X).
Proof.
pose a := (t*mass t)^-1.
pose F (x : X) := (a *: x : X).
have continuous_F : continuous F.
  apply: (@metric_fixed_lipschitz_continuous R X X F `|a| (normr_ge0 a))=> x y.
  by rewrite /F !inner_metric_distanceE -scalerBr inner_normZ.
have ball_borel : borel_set (cb t) := closed_borel_set (@metric_closed_ball_closed R X 0 t).
have F_borel := continuous_borel_function continuous_F.
move=> s s_open.
have same : (allard_radial_kappa t : X -> X) @^-1` s =
    ((cb t) `&` (F @^-1` s)) `|` ((~` cb t) `&` [set x : X | s 0]).
  apply/seteqP; split=> x.
  - rewrite /allard_radial_kappa /metric_closed_ball /=; case: ifP=> inside hs.
    + by left; split.
    + by right; split.
  - move=> [[inside hs]|[outside hs]]; change (s (allard_radial_kappa t x)); rewrite /allard_radial_kappa.
    + by change (is_true (mdist (0 : X) x <= t)) in inside; rewrite inside.
    + have h : (mdist (0 : X) x <= t) = false by apply/negP.
      by rewrite h.
rewrite same; apply: (@borel_family_binary_union X setT _ (borel_sets_family X)).
- exact: (@borel_family_binary_intersection X setT _ (borel_sets_family X) _ _ ball_borel (F_borel s s_open)).
- apply: (@borel_family_binary_intersection X setT _ (borel_sets_family X) _ _ (borel_set_complement ball_borel)).
  case: (pselect (s (0 : X)))=> at_zero.
  + have -> : [set _ : X | s 0] = setT by apply/seteqP; split.
    exact: open_borel_set openT.
  + have -> : [set _ : X | s 0] = set0 by apply/seteqP; split=> x //; exact: at_zero.
    exact: open_borel_set open0.
Qed.

Theorem allard_radial_kappa_integral (eta : E -> E) (t : R) :
  is_varifold V -> is_radon_measure variation ->
  (forall x, N (eta x) <= 1) ->
  (forall v, is_measure_measurable_function variation (real_total_integrand (fun x : X => inner v (eta x)))) ->
  0 < t -> 0 < mass t ->
  is_measure_integral variation (real_total_integrand (fun x : X => inner (allard_radial_kappa t x) (eta x)))
    (allard_radial_variation_cumulative eta variation t/(t*mass t))%:E.
Proof.
move=> is_V radon_variation bounded_eta measurable_eta t0 mass0.
have measure_variation := total_first_variation_is_measure is_V.
have base := allard_radial_variation_cumulativeE measure_variation radon_variation bounded_eta measurable_eta t.
pose moment x := inner x (eta x).
pose cut x := if mdist (0 : X) x <= t then moment x else 0.
have integral_cut : is_measure_integral variation (real_total_integrand cut)
    (allard_radial_variation_cumulative eta variation t)%:E.
  apply: (measure_integral_graph_equivalent _ base)=> x u.
  rewrite partial_function_zero_extension_graph !real_total_integrand_graph /cut.
  change (((cb t x /\ (moment x)%:E = u) \/ (~ cb t x /\ u = 0%E)) <->
    (if mdist (0:X) x <= t then moment x else 0)%:E = u).
  case: ifP=> hx.
  - by split; [move=> [[_ he]|[outside _]]; [exact: he | exfalso; apply: outside] | move=> he; left; split].
  - split.
    + move=> [[inside _]|[_ ->]]; last reflexivity.
      by move: inside; rewrite /metric_closed_ball /= hx.
    + move=> <-; right; split; last reflexivity.
      by rewrite /metric_closed_ball /= hx.
have scaled := @real_total_integral_scale R X variation measure_variation cut _
  (t*mass t)^-1 integral_cut.
have integrands : (fun x : X => (t*mass t)^-1 * cut x) =
    (fun x : X => inner (allard_radial_kappa t x) (eta x)).
  apply: funext=> x; rewrite /cut /allard_radial_kappa; case: ifP=> _.
  - by rewrite (bilZl (inner_bilinear P)).
  - by rewrite mulr0 (bil0l (inner_bilinear P)).
by rewrite integrands mulrC in scaled.
Qed.

End RadialKappa.
