(** Menne (2013), Lemma 3.6, p. 725. Use the actual second
    derivative in the averaged coefficient of the difference equation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal ring.
From Federer Require Import Hom RealNormUP NormDifferentialUP NormDifferentialAffineLine
  ContinuousMultilinearUP ContinuousMultilinearSealed ContinuousMultilinearOne
  MultilinearSuccessorArguments NormHigherDifferentialUP NormHigherCurveDerivativeUP
  NormedCurveDerivativeUP NormDifferentialScalar RealAbsoluteContinuityUP
  LipschitzRealAbsoluteContinuity RealCurveDerivativeUP RealCurveDerivativeIntegrands
  RealDerivativeRepresentative LebesgueScalarMeasure MeasureSubsetIntegral MeasureIntegralUP
  MeasureIntegralGraphEquivalence PartialFunctionUP PartialZeroExtension SummableRealFunctionUP.
From Menne2013 Require Import HessianSlotDifferential.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HessianSegmentIntegral.
Variables (R : realType) (H : lmodType R).
Variable N : H -> R.
Hypothesis hN : is_real_norm N.
Local Notation NS := (fun z : R^o => `|z|).
Local Notation hNS := (scalar_absolute_value_norm R).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j H R^o N NS hN hNS).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j H R^o N NS hN hNS).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j H R^o N NS hN hNS).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j H R^o N NS hN hNS).
Local Notation DN f j x z := (has_norm_higher_differential N ev ZN setT f j x z).
Variables (G : H -> R^o) (D : forall j, H -> Z j).
Hypothesis hD : forall j x, DN G j x (D j x).
Local Notation DG z := (continuous_multilinear_one_operator (hZ 1%N) (D 1%N z)).
Local Notation slot w v := (multilinear_successor_arguments [ffun _ : 'I_1 => w] v).
Local Notation coefficient := (@NormHigherCurveDerivativeUP.scalar_coefficient_linear_map R R^o).

Theorem menne_3_6_segment_hessian_action (M : R) x v w :
  0 <= M -> (forall z, ZN 2%N (D 2%N z) <= M) ->
  is_measure_subset_integral (@lebesgue_scalar_measure R) `[0,1]
    (real_total_integrand (fun t => ev 2%N (slot w v) (D 2%N (x+t*:v))))
    (DG (x+v) w-DG x w)%:E.
Proof.
move=> hM hBound.
pose f t := DG (x+t*:v) w.
pose g t := ev 2%N (slot w v) (D 2%N (x+t*:v)).
have hDifferential t : has_norm_differential NS NS setT f t (coefficient (g t)).
  have [L [hL hEq]] := @menne_3_6_hessian_slot_differential R H N hN G D hD w (x+t*:v).
  have h := @norm_differential_along_affine_line R H R^o N NS hN hNS
    setT (fun z => DG z w) x v t L hL.
  have e : hom_comp L (@NormHigherCurveDerivativeUP.scalar_coefficient_linear_map R H v) = coefficient (g t).
    apply: hom_ext=> a; rewrite hom_compE.
    change (L (a*:v) = a*:g t).
    rewrite linearZ; by change (a*L v=a*g t); rewrite hEq.
  by rewrite -e.
pose C := M*N w*N v.
have hC : 0 <= C := mulr_ge0 (mulr_ge0 hM (real_seminorm_nonnegative hN.1 w))
  (real_seminorm_nonnegative hN.1 v).
have hLip s t : `|f s-f t| <= C*`|s-t|.
  have h := @menne_3_6_hessian_slot_lipschitz R H N hN G D hD M hM hBound w
    (x+s*:v) (x+t*:v).
  have e : x+s*:v-(x+t*:v) = (s-t)*:v by rewrite scalerBl opprD addrACA addrN add0r.
  rewrite e (real_seminorm_scale hN.1) in h.
  have eC : (M*N w)*(`|s-t|*N v) = C*`|s-t| by rewrite /C; ring.
  by rewrite eC in h.
have h := @lipschitz_real_derivative_integral_increment R f C 0 1 hC hLip ltr01 1 ler01 (lexx _).
have hReal t : has_real_curve_derivative f t (g t).
  apply: (scalar_normed_curve_derivative f t (g t)).1.
  have h' := (@norm_differential_real_source R R^o NS hNS setT f t
    (coefficient (g t))).1 (hDifferential t).
  have hDer := h'.2.
  change (has_normed_curve_derivative NS f t (1*g t)) in hDer.
  by rewrite mul1r in hDer.
have ef : f 1-f 0=DG (x+v) w-DG x w by rewrite /f scale1r scale0r addr0.
rewrite ef in h.
apply: (measure_integral_graph_equivalent _ h)=> t b.
rewrite !partial_function_zero_extension_graph.
have eg : partial_function_graph (real_curve_derivative_integrand f) t b <->
    partial_function_graph (real_total_integrand g) t b.
  rewrite real_curve_derivative_integrand_graph real_total_integrand_graph.
  split.
  - move=> [a [ha <-]]; congr _%:E.
    exact: (etrans (esym (real_derivative_representative_value (hReal t)))
      (real_derivative_representative_value ha)).
  by move=> hb; exists (g t); split=> //; exact: hReal.
by rewrite eg.
Qed.
End HessianSegmentIntegral.
