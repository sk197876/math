(** Gilbarg and Trudinger (2001), Lemma 7.12, p. 160.
    The pointwise Young estimate at input and output exponent two.
    Here the kernel-power exponent is one, and (7.11) is Schwarz. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import RealNormUP NormMetric PartialFunctionUP
  PartialNormPower RealPower RealPowerNaturalHausdorff MeasureExponentDomain
  MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasurableFunctionUP SummableRealFunctionUP MeasureLpNorm MeasureRealLpMembership
  ExtendedPositivePower SobolevSquareIntegral TotalScalarLpUP TotalScalarLpFiniteSeminorm
  TotalLpPairingBound ConjugateExponents LpConjugatePair.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section WeightedSchwarz.
Variables (R : realType) (X : choiceType).
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Local Notation two := ((2:R)%:E).
Local Notation absval := (fun z : R^o => `|z|).
Local Notation hAbs := (@scalar_absolute_value_norm R).
Local Notation L2 := (total_scalar_lp mu two).
Local Notation l2 := (finite_total_scalar_lp_norm mu two).

Local Lemma scalar_ltwo_of_squares (f : X -> R) (a : R) :
  0 <= a ->
  is_measure_measurable_function mu (total_scalar_function f) ->
  is_measure_integral mu (real_total_integrand (fun x => (f x)^+2)) a%:E ->
  L2 f /\ l2 f = Num.sqrt a.
Proof.
move=> ha hf hSquare.
have hPow : is_measure_integral mu (partial_norm_power absval 2 (total_scalar_function f)) a%:E.
  apply: (measure_integral_graph_equivalent _ hSquare)=> x z.
  rewrite real_total_integrand_graph /partial_norm_power /=.
  have he : real_power `|f x| 2 = (f x)^+2.
    by rewrite (@real_power_natural_exponent R `|f x| 2) ?normr_ge0 // -normrX ger0_norm ?sqr_ge0.
  split.
  - move=> hz; exists (f x); by rewrite he.
  - move=> [y [hy hz]]; change (f x = y) in hy.
    by move: hz; rewrite -hy he.
have h2 : (1 <= (2:R)) by rewrite ler1n.
have hNorm := @measure_lp_norm_of_integral R X R^o absval hAbs mu 2
  (total_scalar_function f) a%:E hm h2 hf hPow.
rewrite /extended_positive_power sobolev_square_root_power // in hNorm.
split.
- apply: (total_scalar_lp_finite_equivalence hm 2 f).2.
  exact: (@measurable_real_finite_norm_lp R X mu hm 2 (Num.sqrt a)
    (total_scalar_function f) h2 hf hNorm).
- by rewrite /finite_total_scalar_lp_norm /total_scalar_lp_norm /measure_exponent_norm hNorm.
Qed.

(** The two factors are sqrt of the kernel and sqrt of the kernel
    times the data. The square integrals are the kernel bound and
    the weighted p-power integral in the printed proof. *)
Theorem gt_7_12_order_one_ltwo_pointwise (K f : X -> R) (a b : R) :
  (forall x, 0 <= K x) -> 0 <= a -> 0 <= b ->
  is_measure_measurable_function mu (total_scalar_function (fun x => Num.sqrt (K x))) ->
  is_measure_measurable_function mu (total_scalar_function (fun x => Num.sqrt (K x) * f x)) ->
  is_measure_integral mu (real_total_integrand K) a%:E ->
  is_measure_integral mu (real_total_integrand (fun x => K x * (f x)^+2)) b%:E ->
  exists c : R, is_measure_integral mu (real_total_integrand (fun x => K x * f x)) c%:E /\
    c^+2 <= a*b.
Proof.
move=> hK ha hb hRoot hWeighted hIntegral hPower.
pose F x := Num.sqrt (K x).
pose G x := Num.sqrt (K x) * f x.
have hF : (fun x => (F x)^+2) = K by apply: funext=> x; rewrite /F sqr_sqrtr.
have hG : (fun x => (G x)^+2) = (fun x => K x * (f x)^+2).
  by apply: funext=> x; rewrite /G exprMn sqr_sqrtr.
have hFI : is_measure_integral mu (real_total_integrand (fun x => (F x)^+2)) a%:E.
  by rewrite hF.
have hGI : is_measure_integral mu (real_total_integrand (fun x => (G x)^+2)) b%:E.
  by rewrite hG.
have [hLpF hNormF] := @scalar_ltwo_of_squares F a ha hRoot hFI.
have [hLpG hNormG] := @scalar_ltwo_of_squares G b hb hWeighted hGI.
have hp : is_lp_conjugate_pair two two.
  left; exists (2:R).
  have he : (2:R)-1 = 1 by ring.
  by rewrite /finite_conjugate_exponent he divr1 ltr1n.
have [c [hc hBound]] := @total_lp_pairing_integral_bound R X mu hm two two F G hp hLpF hLpG.
have hEq : (fun x => F x * G x) = (fun x => K x * f x).
  by apply: funext=> x; rewrite /F /G mulrA -expr2 sqr_sqrtr.
exists c; split; first by rewrite -hEq.
rewrite hNormF hNormG in hBound.
have hSq : (`|c|)^+2 <= (Num.sqrt a * Num.sqrt b)^+2.
  by rewrite (ler_sqr (normr_ge0 c) (mulr_ge0 (sqrtr_ge0 a) (sqrtr_ge0 b))).
by move: hSq; rewrite -normrX ger0_norm ?sqr_ge0 // exprMn !sqr_sqrtr.
Qed.
End WeightedSchwarz.
