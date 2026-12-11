(** Gilbarg and Trudinger (2001), (7.44), p. 164.
    Pass the smooth Poincaré inequality to the zero-trace space
    through (7.22), using the actual first derivative family. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerNorm
  InnerNormInequalities InnerMetric EuclideanLebesgueDimensions EuclideanLebesgueHaar
  EuclideanBallVolume HilbertFormCompactness RealNormUP NormMetric LocalUniquenessExample
  NormClassOneUP NormClassOneRestriction NormDifferentialUP EuclideanCoordinateMetric Hom FiniteCoordinates RealMetricBackground Distributions
  MeasureUP MeasureRestriction MeasureAlmostUP BorelRegularMeasureUP
  BorelRegularRestriction TopologicalBorel BorelFunctionUP BorelFunctionBasic TopologicalProductMaps
  TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarLpAlmostEquality RealPower.
From GT2001 Require Import SobolevSpaces SobolevOrderZero SobolevClassicalGradient
  SobolevTraceGradientApproximation SobolevTracePoincare PoincareNorm.
From GT2001 Require Import SobolevClassicalDerivative PotentialCompactDerivative
  PotentialDifferentialBorel PotentialGradientLength PotentialBoundedMoments PotentialSmoothPoincare.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SobolevZeroTracePoincare.
Variables (R : realType) (n : nat).
Hypothesis hn : (0 < n)%N.
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation X := (R_n R n).
Local Notation T := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation M := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation ex := (@coordinate_basis R n).
Variable U : set XT.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hBorel : @borel_set T (U : set T)).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hm := (measure_restrict_is_measure hLeb (U : set T)).
Variables (v p : R).
Hypotheses (hv : 0 < v) (hp : 1 < p) (hV : Leb U = v%:E).
Local Notation rho := (real_power (v/(@euclidean_unit_ball_volume R n)) (n%:R)^-1).
Local Notation L := (total_scalar_lp mu p%:E).
Local Notation N := (finite_total_scalar_lp_norm mu p%:E).
Local Notation D1 := (@sobolev_derivatives R n 1%N).
Local Notation family u D := (@is_sobolev_derivative_family R n U hU 1%N p u D).
Local Notation value D := (D ord0 (@gt_zero_coordinate_multiindex n)).
Local Notation length D := (fun x : X => NX (gt_first_order_gradient D x)).

Local Lemma gt_7_44_order_zero_norm (u : X -> R) (D : D1) :
  family u D -> N (value D) = N u.
Proof.
move=> hD.
have hUM := borel_regular_borel_measurable hLeb (euclidean_lebesgue_borel_regular R n) hBorel.
have hMass : mu setT = v%:E by rewrite /measure_restrict setIT.
have [hW hL] := hD.2 ord0 (@gt_zero_coordinate_multiindex n).
have hEq := @gt_7_22_order_zero_lp R n U hU (@gt_zero_coordinate_multiindex n)
  u (value D) p v hUM hp (ltW hv) hMass hW hD.1 hL.
by rewrite /finite_total_scalar_lp_norm (total_scalar_lp_norm_almost_equal hm hL hD.1 hEq).
Qed.

Local Lemma gt_7_44_smooth_family_poincare (theta : DT) (D : D1) :
  family (tv theta) D -> N (value D) <= rho*N (length D).
Proof.
move=> hD.
have hUM := borel_regular_borel_measurable hLeb (euclidean_lebesgue_borel_regular R n) hBorel.
have hReg := @borel_regular_restrict_borel R T Leb hLeb (euclidean_lebesgue_borel_regular R n) U hBorel.
have hMass : mu setT = v%:E by rewrite /measure_restrict setIT.
have [C [P [hC [hOff hP]]]] := @gt_7_22_smooth_test_whole_extension R n U hU theta.
have hPU : is_norm_class_one_field NX NS U (tv theta) P.
  exact: (@norm_class_one_field_open_restriction R X R^o NX NS setT U
    (tv theta) P (fun _ _ => Logic.I) hU hP).
have [C0 [hC0 hBound]] := @gt_7_14_compact_derivative_bound R n C (tv theta) P hP hOff.
have hComp i : is_borel_function (fun x : T => (P x (ex i) : M)).
  refine (@borel_function_composition T [the topologicalType of (T*T)%type] M
    (fun x : T => (x,(ex i : T))) (fun y : T*T => (P y.1 y.2 : M)) _
    (@gt_7_14_differential_evaluation_borel R n (tv theta) P hP)).
  apply: continuous_borel_function.
  apply: (@topological_pair_continuous T T T id (fun _ => ex i)); last exact: cst_continuous.
  by move=> x; exact: cvg_id.
have hLp i : L (fun x => P x (ex i)).
  have hB x : `|P x (ex i)| <= C0.
    have hi := hBound x (ex i).
    by move: hi; rewrite euclidean_coordinate_unit_norm mulr1.
  have [a [_ h]] := @gt_7_44_borel_bounded_moment R T mu hm hReg v p hMass (ltW hp)
    _ C0 (hComp i) hB hC0.
  exact h.
pose f x := NX (@gt_classical_gradient R n P x).
have hF := @gt_7_14_gradient_length_borel R n P (tv theta) hP.
have hF0 x : `|f x| <= C0.
  have hNonneg : 0 <= f x := inner_norm_nonnegative hX _.
  rewrite (ger0_norm hNonneg).
  case: (eqVneq (f x) 0)=> [-> //|hf].
  have hf0 : 0 < f x by rewrite lt_neqAle eq_sym hf inner_norm_nonnegative.
  have h := hBound x (@gt_classical_gradient R n P x).
  have e : P x (@gt_classical_gradient R n P x) = (f x)^+2.
    by rewrite gt_7_14_differential_dot_gradient /f inner_norm_sqr.
  by move: h; rewrite e (ger0_norm (sqr_ge0 (f x))) -/f expr2 (ler_pM2r hf0).
have [a [ha hFa]] := @gt_7_44_borel_bounded_moment R T mu hm hReg v p hMass (ltW hp)
  f C0 hF hF0 hC0.
have [b [hb hUpper]] := @gt_7_37_smooth_compact_poincare R n U hBorel v p
  (tv theta) P C hP hC hOff a hn hv hp hV ha.
have hN := @gt_7_44_norm_of_power_bound R T mu hm p (ltW hp) rho (tv theta) f a b
  (real_power_nonnegative _ _) hD.1.2.1 hFa.2.1 ha hb (andP hUpper).2.
rewrite (@gt_7_44_order_zero_norm (tv theta) D hD).
rewrite (@gt_7_44_classical_gradient_norm R n U hU hUM p v hp (ltW hv) hMass
  (tv theta) P D hPU hD hLp).
exact: hN.2.2.
Qed.

Theorem gt_7_44_sobolev_zero_trace_poincare (u : X -> R) :
  @in_zero_trace_sobolev_space R n U hU 1%N p u ->
  exists D : D1, family u D /\ N u <= rho*N (length D).
Proof.
move=> [D [hD hApprox]].
exists D; split=> //.
rewrite -(@gt_7_44_order_zero_norm u D hD).
exact: (@gt_7_44_zero_trace_family_poincare R n U hU p (ltW hp) rho u D
  (real_power_nonnegative _ _) hD hApprox gt_7_44_smooth_family_poincare).
Qed.
End SobolevZeroTracePoincare.
