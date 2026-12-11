(** Giusti (2003), Definition 2.4 and Remark 2.2, pp. 48–49.
    The square oscillation about the mean on one finite neighborhood. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import MeasureUP MeasureIntegralUP MeasureIntegralUniqueness
  MeasureIntegralGraphEquivalence FiniteMeasureBoundedNorm
  RealTotalCharacteristicBounds MeasureNonnegativeIntegral
  SummableRealFunctionUP SummableRealArithmetic.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CampanatoMean.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variables (m a b : R) (u : X -> R).
Hypothesis hm0 : 0 < m.
Hypothesis hMass : mu setT = m%:E.
Local Notation Int f v := (is_measure_integral mu (real_total_integrand f) v%:E).
Hypothesis hu : Int u a.
Hypothesis hu2 : Int (fun x => (u x)^+2) b.
Local Notation mean := (a/m).

Lemma giusti_2_4_square_oscillation_integral (c : R) :
  Int (fun x => (u x-c)^+2) (b - 2 * c * a + c^+2 * m).
Proof.
have hC := @finite_measure_constant_integral R X mu hm m (c^+2) hMass.
have hc : Int (fun _ : X => c^+2) (c^+2 * m).
  apply: (measure_integral_graph_equivalent _ hC)=> x z.
  by rewrite real_total_integrand_graph.
have hLin := @real_total_integral_scale R X mu hm u a (2 * c) hu.
have hSub := @real_total_integral_subtract R X mu hm _ _ b (2 * c * a) hu2 hLin.
have hS := @real_total_integral_add R X mu hm _ _ _ _ hSub hc.
have he : (fun x => (u x)^+2 - 2 * c * u x + c^+2) = (fun x => (u x-c)^+2).
  by apply: funext=> x; ring.
by rewrite he in hS.
Qed.

Theorem giusti_2_4_square_mean_comparison (c : R) :
  exists d e : R,
    Int (fun x => (u x-mean)^+2) d /\
    Int (fun x => (u x-c)^+2) e /\
    e = d + m * (mean-c)^+2.
Proof.
exists (b-2 * mean * a+mean^+2 * m), (b-2 * c * a+c^+2 * m).
split; first exact: giusti_2_4_square_oscillation_integral.
split; first exact: giusti_2_4_square_oscillation_integral.
have hMean : mean * m = a by rewrite divfK ?gt_eqF.
have he : b - 2 * mean * a+mean^+2 * m + m * (mean-c)^+2 =
    b - 2 * c * a+c^+2 * m + (2 * mean-2 * c) * (mean * m-a) by ring.
by rewrite he hMean subrr mulr0 addr0.
Qed.

Corollary giusti_2_4_mean_minimises_square (c : R) (d e : R) :
  Int (fun x => (u x-mean)^+2) d ->
  Int (fun x => (u x-c)^+2) e ->
  0 <= d <= e.
Proof.
move=> hd he.
have [d' [e' [hd' [he' hh]]]] := giusti_2_4_square_mean_comparison c.
rewrite -(EFin_inj (measure_integral_unique hd hd'))
  -(EFin_inj (measure_integral_unique he he')) in hh.
apply/andP; split.
- have hPos := @real_total_nonnegative_almost R X mu hm (fun x => (u x-mean)^+2)
    (fun _ => sqr_ge0 _).
  have [hI hI0] := @nonnegative_measurable_function_integral R X mu hm _ hd.1 hPos.
  by rewrite (measure_integral_unique hI hd) lee_fin in hI0.
by rewrite hh lerDl mulr_ge0 ?sqr_ge0 ?ltW.
Qed.
End CampanatoMean.
