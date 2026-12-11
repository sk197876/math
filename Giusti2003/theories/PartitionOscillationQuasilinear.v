(** Giusti (2003), Theorem 2.14, p. 67.
    The mean oscillation of a sum is bounded by the sum of the mean
    oscillations. This is the quasilinear inequality with Q = 1. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import RealNormUP NormMetric MeasureUP MeasureVectorIntegralUP
  TotalVectorIntegralArithmetic PartialFunctionUP PartialFunctionBasic
  MeasureIntegralUP SummableRealFunctionUP SummableRealArithmetic
  SeparableVectorLone MeasurableNormedBasic VectorDaniellPairingMeasurability.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CellOscillation.
Variables (R : realType) (X : choiceType) (W : lmodType R).
Variable N : W -> R.
Hypothesis hN : is_real_norm N.
Variable mu : set X -> \bar R.
Hypothesis hMu : is_measure mu.
Local Notation T := (real_norm_metric_space hN).
Local Notation VecInt u y := (is_measure_vector_integral mu (partial_function_total (u : X -> T)) y).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Theorem giusti_2_14_cell_quasilinear (u v : X -> W) (m du dv : R) (y z : W) :
  VecInt u y -> VecInt v z ->
  Int (fun x => N (u x-m^-1*:y)) du -> Int (fun x => N (v x-m^-1*:z)) dv ->
  exists d : R, Int (fun x => N (u x+v x-m^-1*:(y+z))) d /\ d <= du+dv.
Proof.
move=> hu hv hU hV.
pose w := fun x => u x+v x.
pose a := m^-1*:(y+z).
have hW := @total_vector_integral_add R X W N hN mu hMu u v y z hu hv.
have hA := @measurable_normed_total_constant R X W N hN mu hMu a.
have hOsc := (@total_vector_lone_distance_integral R X W N hN mu hMu
  w (fun _:X => a) hW.1.2.1 hA).1.
have hAdd := @real_total_integral_add R X mu hMu
  (fun x => N (u x-m^-1*:y)) (fun x => N (v x-m^-1*:z)) du dv hU hV.
have hDom x : `|N (w x-a)| <= N (u x-m^-1*:y)+N (v x-m^-1*:z).
  rewrite (ger0_norm (real_seminorm_nonnegative hN.1 _)).
  have e : w x-a = (u x-m^-1*:y)+(v x-m^-1*:z).
    by rewrite /w /a scalerDr opprD addrACA.
  rewrite e; exact: (real_seminorm_triangle hN.1 (u x-m^-1*:y) (v x-m^-1*:z)).
have [d [hd hb]] := @real_total_dominated_integral R X mu hMu _ _ _ hOsc hAdd hDom.
exists d; split=> //.
exact: le_trans (ler_norm _) hb.
Qed.

Corollary giusti_2_14_cell_quasilinear_average (u v : X -> W)
    (m du dv : R) (y z : W) :
  0 < m -> VecInt u y -> VecInt v z ->
  Int (fun x => N (u x-m^-1*:y)) du -> Int (fun x => N (v x-m^-1*:z)) dv ->
  exists d : R, Int (fun x => N (u x+v x-m^-1*:(y+z))) d /\ d/m <= du/m+dv/m.
Proof.
move=> hm hu hv hU hV.
have [d [hd hBound]] := giusti_2_14_cell_quasilinear hu hv hU hV.
exists d; split=> //.
by rewrite -mulrDl ler_pM2r ?invr_gt0.
Qed.
End CellOscillation.
