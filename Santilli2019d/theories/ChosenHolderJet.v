(** Santilli (2019), proof of Theorem 2.12, p. 1022.
    The chosen polynomial for the positive Hölder exponent
    has the same coordinate coefficients as the integer-order
    jet. Its remainder has the bound in Isakov's Theorem 2. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm InnerNormInequalities
  EuclideanLebesgueDimensions MeasureUP MeasureBasic MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  MeasurableFunctionUP PartialFunctionUP PartialFunctionBasic MetricDensities MetricDensityZero MetricDensityZeroUnions
  RealPower RealPowerContinuity RealPowerSuccessor RealPowerNaturalHausdorff
  SymmetricMultiIndices PolynomialFunctions.
From Isakov1987 Require Import ApproximateJet HolderApproximateJet.
From Santilli2019d Require Import ApproximateFunctionDifferentiability ChosenIntegerJet CoordinateTaylorJet.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ChosenHolderJet.
Variables (R : realType) (m l k : nat).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation E := (R_n R m).
Local Notation Y := (R_n R l).
Local Notation X := (inner_metric_space (IP m)).
Local Notation XY := (inner_metric_space (IP l)).
Local Notation N d := (inner_norm (IP d)).
Local Notation L := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation M := (symmetric_multi_index m).
Local Notation zero := (symmetric_multi_zero m).
Variables (A : set X) (f : X -> XY) (alpha : R).
Local Notation candidate x p Q := (@santilli_2_3_polynomial_candidate R m l A f x k p Q).
Local Notation approx x p := (@santilli_2_3_approximately_differentiable R m l A f x k p).

Lemma santilli_2_12_holder_candidate_to_integer x Q :
  0 < alpha -> candidate x alpha Q -> candidate x 0 Q.
Proof.
move=> alpha0 [degree_Q [value_Q [_ remainder]]].
split; first exact degree_Q.
split; first exact value_Q.
split; last by rewrite ltxx.
move=> _ epsilon epsilon0.
have [b sparse] := remainder alpha0.
pose c := Num.max 1 b.
have c0 : 0 < c by rewrite /c lt_max ltr01.
have bc : b <= c by rewrite /c le_max lexx orbT.
have [d d0 power_small] := @real_power_local_bound R 0 alpha (epsilon/c) (lexx _) alpha0
  (divr_gt0 epsilon0 c0).
apply: (@metric_restricted_density_zero_local_mono R X m L _ _ x LM _ sparse).
exists d; split; first exact d0.
move=> y close [[Ay different] above]; split; first by split.
pose dist := N m (y-x).
have dist0 : 0 < dist by rewrite /dist inner_norm_gt0 subr_eq0; exact/eqP.
have size : `|0-dist|<d.
  rewrite sub0r normrN (ger0_norm (ltW dist0)).
  by move: close; rewrite metric_sym inner_metric_distanceE.
have small := power_small dist (ltW dist0) size.
rewrite real_power_zero_base ?gt_eqF // sub0r normrN (ger0_norm (real_power_nonnegative _ _)) in small.
have times := @ler_wpM2r R c (ltW c0) _ _ (ltW small).
rewrite divfK ?gt_eqF // mulrC in times.
have hpow := exprn_gt0 k dist0.
have rpow := real_power_strictly_positive (k%:R+alpha) dist0.
rewrite /mkset (ltr_pdivlMr _ _ rpow) (real_power_add_exponents_positive _ _ dist0)
  (real_power_natural_exponent _ (ltW dist0)).
move: above; rewrite /mkset (ltr_pdivlMr _ _ hpow)=> above.
apply: le_lt_trans _ above.
have cap := le_trans (ler_wpM2r (real_power_nonnegative dist alpha) bc) times.
have arrange : b*(dist^+k*real_power dist alpha) = (b*real_power dist alpha)*dist^+k by ring.
rewrite arrange; exact (@ler_wpM2r R (dist^+k) (ltW hpow) _ _ cap).
Qed.

Theorem santilli_2_12_chosen_holder_jet (Q : X -> PolynomialFunction E Y) :
  (0 < m)%N -> (0 < l)%N -> 0 < alpha <= 1 ->
  is_measure_measurable_function (measure_restrict L A) (partial_function_total f) ->
  (forall x, A x -> @santilli_2_3_density_zero R m (~` A) x) ->
  (forall x, A x -> candidate x alpha (Q x)) ->
  @isakov_1987_approximate_holder_remainder_jet R m l k A
    (fun b x => santilli_taylor_coordinate (Q x) x b) alpha.
Proof.
move=> m0 l0 /andP[alpha0 alpha1] measurable_f dense model.
pose jet b x := santilli_taylor_coordinate (Q x) x b.
have integer x : A x -> candidate x 0 (Q x) by move=> Ax; exact: santilli_2_12_holder_candidate_to_integer alpha0 (model x Ax).
have at_integer x : A x -> approx x 0.
  move=> Ax; split; first exact m0.
  split; first exact l0.
  split; first by rewrite lexx ler01.
  by split; [exact: dense | exists (Q x); exact: integer].
have [measurable_jet _] := @santilli_2_12_chosen_integer_jet R m l A f Q k
  m0 l0 measurable_f at_integer integer.
split; first exact measurable_jet.
have value y : A y -> jet zero y=f y.
  by move=> Ay; rewrite /jet santilli_taylor_value_coordinate (model y Ay).2.1.
apply/(@measure_almost_everywhere_on_implication R X L A _).
apply: (@measure_almost_everywhere_mono R X L LM _ _ _ (measure_almost_everywhere_true LM)).
move=> x _ Ax.
have [degree_Q [_ [_ remainder]]] := model x Ax.
have [b sparse] := remainder alpha0.
pose c := Num.max 1 b.
have c0 : 0 < c by rewrite /c lt_max ltr01.
have bc : b <= c by rewrite /c le_max lexx orbT.
exists c; split; first exact c0.
apply: (@metric_restricted_density_zero_subset R X m L _ _ x LM _ sparse).
move=> y [[Ay different] above]; split; first by split.
pose dist := N m (y-x).
have dist0 : 0 < dist by rewrite /dist inner_norm_gt0 subr_eq0; exact/eqP.
have p0 := real_power_strictly_positive (k%:R+alpha) dist0.
have Taylor := @santilli_2_11_coordinate_taylor_polynomial R m l (Q x) x y k jet degree_Q (fun _ _ => erefl _).
rewrite /mkset (ltr_pdivlMr _ _ p0) (real_power_add_exponents_positive _ _ dist0)
  (real_power_natural_exponent _ (ltW dist0)).
have above_jet : c*(dist^+k*real_power dist alpha) <
    N l (jet zero y-@isakov_1_taylor_polynomial R m l k jet zero x y) := above.
move: above_jet; rewrite (value y Ay) Taylor=> large.
apply: le_lt_trans _ large.
exact (@ler_wpM2r R (dist^+k*real_power dist alpha)
  (mulr_ge0 (exprn_ge0 k (ltW dist0)) (real_power_nonnegative _ _)) b c bc).
Qed.

End ChosenHolderJet.
