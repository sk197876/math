(** Giusti (2003), Theorems 2.12 and 2.13, pp. 64–66.
    Reverse the order of level and space integration for a weighted
    input piece, using its pointwise scalar power integral. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import MeasureUP MeasureBasic MeasureFiniteClosure
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralScaleLaw
  MeasureIntegralBounds MeasureDensityNullSets MeasureUpperIntegralScale MeasureIntegralUniqueness
  PartialFunctionUP PartialFunctionBasic MeasurableFunctionUP MeasurableTotalBasic
  ProductMeasure CountablyMeasurableUP CountablyMeasurableProduct TotalNonnegativeProductIntegral
  LebesgueScalarMeasure RealMetricBackground RealPower SummableRealFunctionUP
  SummableRealArithmetic ExtendedRealOrderTopology ScalarRemainderMeasurability.
From Giusti2003 Require Import MarcinkiewiczMeasurableCuts MarcinkiewiczDistributionMeasurable.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section PieceFubini.
Variable R : realType.
Local Notation Leb := (@lebesgue_scalar_measure R).
Local Notation hLeb := (@lebesgue_scalar_is_measure R).
Local Notation Meas m f := (is_measure_measurable_function m (partial_function_total f)).
Variable X : choiceType.
Variable mu : set X -> \bar R.
Hypothesis hMu : is_measure mu.
Variable u : X -> real_line_metric R.
Hypotheses (hU : Meas mu u) (hu : forall x, 0 <= u x).
Local Notation prod := (product_measure hLeb hMu).
Local Notation hProd := (product_measure_is_measure hLeb hMu).

Definition giusti_marcinkiewicz_positive_level_power (k t : R) :=
  if 0 < t then real_power t k else 0.

Definition giusti_marcinkiewicz_piece_value (cut : R -> R -> bool) (q t : R) (x : X) :=
  if cut t (u x) then real_power (u x) q else 0.

Definition giusti_marcinkiewicz_piece_moment (cut : R -> R -> bool) (q t : R) :=
  measure_lower_integral mu
    (partial_function_total (fun x => (giusti_marcinkiewicz_piece_value cut q t x)%:E)).

Lemma giusti_marcinkiewicz_piece_moment_integral (cut : R -> R -> bool) (q t : R) :
  measure_measurable mu [set x | cut t (u x)] ->
  is_measure_integral mu
    (partial_function_total (fun x => (giusti_marcinkiewicz_piece_value cut q t x)%:E))
    (giusti_marcinkiewicz_piece_moment cut q t).
Proof.
move=> hCut.
have hPower := giusti_marcinkiewicz_abs_real_power hMu q hU.
have e : (fun x => (real_power `|u x| q : real_line_metric R)) =
    (fun x => (real_power (u x) q : real_line_metric R)).
  by apply: funext=> x; rewrite ger0_norm.
rewrite e in hPower.
have hMeas := giusti_marcinkiewicz_extended_cut hMu hPower hCut
  (fun x => iff_refl (is_true (cut t (u x)))).
apply: (total_nonnegative_integral_specification hMu _ hMeas)=> x.
rewrite lee_fin /giusti_marcinkiewicz_piece_value.
by case: ifP=> // _; exact: real_power_nonnegative.
Qed.

Theorem giusti_marcinkiewicz_piece_fubini (cut : R -> R -> bool) (p q k c b : R) :
  measure_countably_measurable mu setT ->
  measure_measurable prod [set z : R*X | cut z.1 (u z.2)] ->
  (forall t, measure_measurable mu [set x | cut t (u x)]) ->
  (forall a, 0 <= a ->
    is_measure_integral Leb (real_total_integrand (fun t =>
      if (0<t) && cut t a then real_power a q * real_power t k else 0))
      (c * real_power a p)%:E) ->
  is_measure_integral mu (real_total_integrand (fun x => real_power (u x) p)) b%:E ->
  is_measure_integral Leb (partial_function_total (fun t =>
    ((giusti_marcinkiewicz_positive_level_power k t)%:E *
      giusti_marcinkiewicz_piece_moment cut q t)%E)) (c*b)%:E.
Proof.
move=> hCount hJoint hSec hScalar hi.
pose F (z : R*X) : extended_real_line R := (if (0<z.1) && cut z.1 (u z.2)
  then real_power (u z.2) q * real_power z.1 k else 0)%:E.
have hId := @giusti_marcinkiewicz_level_identity R.
have hT := @giusti_marcinkiewicz_first_coordinate R R X Leb mu hLeb hMu _ hId.
have hA := @giusti_marcinkiewicz_second_coordinate R R X Leb mu hLeb hMu _ hU.
have hPos z : (0 <= F z)%E.
  rewrite /F lee_fin.
  by case: ifP=> // _; exact: mulr_ge0 (real_power_nonnegative _ _) (real_power_nonnegative _ _).
have hF : Meas prod F.
  pose B := [set z : R*X | (0<z.1) && cut z.1 (u z.2)].
  have eB : B = [set z : R*X | 0<z.1] `&` [set z : R*X | cut z.1 (u z.2)].
    apply/seteqP; split=> z; by move/andP.
  have hB : measure_measurable prod B.
    rewrite eB; apply: (measure_measurable_intersection hProd _ hJoint).
    apply: (measurable_total_real_strict_comparison hProd _ hT).
    exact: (@measurable_total_constant R (R*X)%type (real_line_metric R) prod hProd 0).
  have hMul := measurable_total_real_multiply hProd
    (giusti_marcinkiewicz_abs_real_power hProd q hA)
    (giusti_marcinkiewicz_abs_real_power hProd k hT).
  have hCut := giusti_marcinkiewicz_extended_cut hProd hMul hB (fun z => iff_refl (B z)).
  have <- : (fun z : R*X => ((if (0<z.1) && cut z.1 (u z.2)
       then real_power `|u z.2| q * real_power `|z.1| k else 0)%:E : extended_real_line R)) = F.
    apply: funext=> z; rewrite /F; case: ifP=> // /andP [ht _].
    by rewrite !ger0_norm ?hu ?ltW.
  exact hCut.
have hHorizontal x : is_measure_integral Leb
    (partial_function_total (fun t : R => F (t,x))) (c * real_power (u x) p)%:E.
  apply: (measure_integral_graph_equivalent _ (hScalar (u x) (hu x)))=> t v.
  by rewrite real_total_integrand_graph.
have hVertical t : is_measure_integral mu
    (partial_function_total (fun x : X => F (t,x)))
    ((giusti_marcinkiewicz_positive_level_power k t)%:E *
      giusti_marcinkiewicz_piece_moment cut q t)%E.
  pose d := giusti_marcinkiewicz_positive_level_power k t.
  have e x : F (t,x) = (d * giusti_marcinkiewicz_piece_value cut q t x)%:E.
    rewrite /F /d /giusti_marcinkiewicz_positive_level_power /giusti_marcinkiewicz_piece_value /=.
    case: (0<t); last by rewrite /= mul0r.
    case: (cut t (u x)); [by rewrite mulrC | by rewrite mulr0].
  change (is_measure_integral mu (partial_function_total (fun x : X => F (t,x)))
    (d%:E * giusti_marcinkiewicz_piece_moment cut q t)%E).
  case: (eqVneq d 0)=> hd.
  - rewrite hd /= mul0e.
    apply: (measure_integral_graph_equivalent _ (measure_extended_zero_integral hMu))=> x v.
    change (0%E = v <-> F (t,x) = v).
    by rewrite e hd mul0r.
  have h := @measure_integral_nonzero_scale R X mu hMu d _ _ hd
    (giusti_marcinkiewicz_piece_moment_integral q (hSec t)).
  apply: (measure_integral_graph_equivalent _ h)=> x v.
  change ((exists w : extended_real_line R,
      (giusti_marcinkiewicz_piece_value cut q t x)%:E = w /\ (d%:E*w)%E = v)
    <-> F (t,x) = v).
  rewrite e EFinM.
  split; first by move=> [w [<- hw]].
  by move=> hv; exists (giusti_marcinkiewicz_piece_value cut q t x)%:E.
have hP := @product_whole_countably_measurable R R X Leb mu hLeb hMu
  (lebesgue_scalar_countably_measurable R) hCount.
have hIter := @total_nonnegative_product_sections R R X Leb mu hLeb hMu F _
  hP hPos hF hHorizontal.
have hV := @total_nonnegative_product_vertical_sections R R X Leb mu hLeb hMu F _
  hP hPos hF hVertical.
have hi' : is_measure_integral mu (partial_function_total
    (fun x => (c * real_power (u x) p)%:E)) (c*b)%:E.
  apply: (measure_integral_graph_equivalent _ (@real_total_integral_scale R X mu hMu _ _ c hi)).
  by move=> x v; rewrite real_total_integrand_graph.
by rewrite (measure_integral_unique hIter hi') in hV.
Qed.
End PieceFubini.
