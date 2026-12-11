(** Federer (1969), 5.2.6, p. 541. A nonnegative
    smoothing kernel of mass one contracts square
    norms. The pointwise step is the scalar square
    inequality for a weighted mean. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ring.
From Federer Require Import MeasureUP MeasureAlmostUP MeasureAlmostBasic
  MeasureIntegralUP MeasureIntegralUniqueness MeasureNonnegativeIntegral
  PartialExtendedOrderLoci SummableRealFunctionUP SummableRealArithmetic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [elliptic_smoothing_square_weighted_mean]:
    the inequality comparing the square of Phi_e*w
    with Phi_e*|w|² in Federer 5.2.6, p. 541.
    Integrate the nonnegative squared deviation from
    the weighted mean using the original mass-one law. *)
Lemma elliptic_smoothing_square_weighted_mean (R : realType) (X : choiceType)
    (mu : set X -> \bar R) (hm : is_measure mu)
    (w k : X -> R) (v a : R) :
  (forall x, 0 <= k x) ->
  is_measure_integral mu (real_total_integrand k) (1 : R)%:E ->
  is_measure_integral mu (real_total_integrand (fun x => k x*w x)) v%:E ->
  is_measure_integral mu (real_total_integrand (fun x => k x*(w x)^+2)) a%:E ->
  v^+2 <= a.
Proof.
move=> hk hMass hMean hSquare.
pose f x := k x*(w x)^+2.
pose g x := (-2*v)*(k x*w x).
pose u x := v^+2*k x.
have hg := @real_total_integral_scale R X mu hm (fun x => k x*w x) v (-2*v) hMean.
have hu := @real_total_integral_scale R X mu hm k 1 (v^+2) hMass.
rewrite mulr1 in hu.
have hFG := @real_total_integral_add R X mu hm f g a ((-2*v)*v) hSquare hg.
have hFGu := @real_total_integral_add R X mu hm (fun x => f x+g x) u
  (a+(-2*v)*v) (v^+2) hFG hu.
have hIntegrand : (fun x => f x+g x+u x) = (fun x => k x*(w x-v)^+2).
  apply: funext=> x; rewrite /f /g /u; ring.
have hValue : a+(-2*v)*v+v^+2 = a-v^+2 by ring.
rewrite hIntegrand hValue in hFGu.
have hPos : measure_almost_everywhere mu
    (partial_extended_nonnegative_locus (real_total_integrand (fun x => k x*(w x-v)^+2))).
  apply: (@measure_almost_everywhere_mono R X mu hm setT _ _
    (measure_almost_everywhere_true hm))=> x _.
  exists (k x*(w x-v)^+2)%:E; split; first exact/real_total_integrand_graph.
  rewrite lee_fin; exact: (mulr_ge0 (hk x) (sqr_ge0 _)).
have [hB hNonneg] := @nonnegative_measurable_function_integral R X mu hm _ hFGu.1 hPos.
have hEqual := measure_integral_unique hFGu hB.
by move: hNonneg; rewrite -hEqual lee_fin subr_ge0.
Qed.
