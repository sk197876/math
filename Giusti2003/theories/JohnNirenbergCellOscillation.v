(** Giusti (2003), Lemma 2.3, (2.32) and (2.35), pp. 59–60.
    Integrating the triangle inequality bounds the oscillation after
    centering by twice the integral before centering. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import RealNormUP NormMetric VectorDaniellHypotheses
  MeasureUP MeasureVectorIntegralUP MeasureVectorIntegralBound MeasureIntegralUP
  MeasureIntegralUniqueness MeasureLpNorm PartialFunctionUP PartialFunctionBasic
  MeasurableFunctionUP SummableRealFunctionUP SummableRealArithmetic SeparableVectorLone
  TotalVectorIntegralDomination VectorDaniellPairingMeasurability ExtendedRealOrderTopology.
From Giusti2003 Require Import CalderonZygmundCellMeans CalderonZygmundMeanError.
From Giusti2003 Require Import JohnNirenbergCellMeans.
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
Local Notation T := (real_norm_metric_space hN).
Variable mu : set X -> \bar R.
Hypothesis hMu : is_measure mu.
Hypothesis hSeparable : is_separable_normed_space hN.
Local Notation VectorInt u y := (is_measure_vector_integral mu (partial_function_total (u : X -> T)) y).
Local Notation RealInt f b := (is_measure_integral mu (real_total_integrand f) b%:E).
Local Notation cut := (@giusti_jn_vector_cutoff R X W).
Local Notation J g A := (giusti_calderon_zygmund_integral mu g A).

Lemma giusti_2_3_cell_mean_bound (A : set X) (m : R) (u : X -> W) (y : W) :
  0 < m -> mu A = m%:E -> measure_measurable mu A ->
  is_measure_summable mu (real_total_integrand (fun x => N (u x))) ->
  VectorInt (cut A u) y -> N (m^-1*:y) <= giusti_calderon_zygmund_mean mu (fun x => N (u x)) A.
Proof.
move=> hm hM hA hU hY.
have hI := @giusti_2_10_cutoff_integral R X mu hMu (fun x => N (u x)) hU A hA.
have hI' : RealInt (fun x => N (cut A u x)) (J (fun x => N (u x)) A).
  by rewrite (@giusti_jn_vector_cutoff_norm R X W N hN A u).
have hNorm := @total_vector_lone_norm_value R X W N hN mu hMu _ _ hY.1.2.1.1 hI'.
have hBound := @measure_vector_integral_norm_bound R X W N hN mu hMu _ y hY.
rewrite hNorm lee_fin in hBound.
have hInv : 0 < m^-1 by rewrite invr_gt0.
rewrite /giusti_calderon_zygmund_mean hM /= (real_seminorm_scale hN.1)
  (ger0_norm (ltW hInv)) [m^-1 * N y]mulrC.
exact: (@ler_wpM2r R m^-1 (ltW hInv) _ _ hBound).
Qed.

Theorem giusti_2_3_cell_shifted_norm (A : set X) (m : R) (u : X -> W) (y c : W) :
  measure_measurable mu A -> mu A = m%:E ->
  is_measure_summable mu (real_total_integrand (fun x => N (u x))) ->
  VectorInt (cut A u) y ->
  exists b : R, RealInt (fun x => N (cut A (fun x => u x-c) x)) b /\
    b <= J (fun x => N (u x)) A + N c * m.
Proof.
move=> hA hM hU hY.
have hC := @giusti_2_3_vector_constant_cell_integral R X W N hN mu hMu hSeparable A m c hA hM.
have hNorm := @total_vector_lone_distance_integral R X W N hN mu hMu _ _ hY.1.2.1 hC.1.2.1.
have hIU : RealInt (fun x => N (cut A u x)) (J (fun x => N (u x)) A).
  rewrite (@giusti_jn_vector_cutoff_norm R X W N hN A u).
  exact: (@giusti_2_10_cutoff_integral R X mu hMu (fun x => N (u x)) hU A hA).
have hIC : RealInt (fun x => N (cut A (fun _ => c) x)) (N c * m).
  rewrite (@giusti_jn_vector_cutoff_norm R X W N hN A (fun _ => c)).
  exact: (@giusti_2_10_cutoff_constant_integral R X mu hMu A m (N c) hA hM
    (real_seminorm_nonnegative hN.1 c)).
have hAdd := @real_total_integral_add R X mu hMu _ _ _ _ hIU hIC.
have hDom x : `|N (cut A u x - cut A (fun _ => c) x)| <= N (cut A u x)+N (cut A (fun _ => c) x).
  rewrite (ger0_norm (real_seminorm_nonnegative hN.1 _)).
  have h := real_seminorm_triangle hN.1 (cut A u x) (-cut A (fun _ => c) x).
  by rewrite (real_seminorm_negate hN.1) in h.
have [b [hb hBound]] := @real_total_dominated_integral R X mu hMu _ _ _ hNorm.1 hAdd hDom.
have e : (fun x => N (cut A u x - cut A (fun _ => c) x)) =
    (fun x => N (cut A (fun x => u x-c) x)).
  apply: funext=> x; rewrite /giusti_jn_vector_cutoff.
  case: (pselect (A x))=> hx; rewrite ?subrr //.
rewrite e in hb.
exists b; split=> //.
exact: le_trans (ler_norm _) hBound.
Qed.

Theorem giusti_2_3_cell_centered_norm (A : set X) (m : R) (u : X -> W) (y : W) :
  0 < m -> mu A = m%:E -> measure_measurable mu A ->
  is_measure_summable mu (real_total_integrand (fun x => N (u x))) ->
  VectorInt (cut A u) y ->
  exists b : R, RealInt (fun x => N (cut A (fun x => u x-m^-1*:y) x)) b /\
    b <= 2*J (fun x => N (u x)) A.
Proof.
move=> hm hM hA hU hY.
have hBound := giusti_2_3_cell_mean_bound hm hM hA hU hY.
have [b [hb hB]] := giusti_2_3_cell_shifted_norm (m^-1*:y) hA hM hU hY.
exists b; split=> //.
rewrite /giusti_calderon_zygmund_mean hM /= in hBound.
have hB' := ler_wpM2r (ltW hm) hBound.
rewrite -mulrA mulVf ?mulr1 ?lt0r_neq0 // in hB'.
apply: le_trans hB _.
have -> : 2 * J (fun x => N (u x)) A =
    J (fun x => N (u x)) A + J (fun x => N (u x)) A by ring.
by rewrite lerD2l.
Qed.
End CellOscillation.
