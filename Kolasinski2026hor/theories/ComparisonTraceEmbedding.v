(** MK2, Lemma 6.14, p. 20. On a domain of finite measure the
    compact test approximations in the zero-trace L2 Sobolev norm
    are also approximations in the zero-trace L1 Sobolev norm. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormTopologyAdapters InnerProductUP HilbertFormCompactness RealNormUP NormDifferentialUP
  Distributions CurrentMapDifferential MeasureUP MeasureRestriction MeasureIntegralUP
  MeasureIntegralGraphEquivalence SummableRealFunctionUP TotalLoneSummability
  FiniteLpLowerLimitFiniteness RealPower ExtendedPositivePower
  TotalScalarLpUP TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP.
From Giusti2003 Require Import StampacchiaFiniteMeasureInclusion.
From MK2 Require Import VectorSobolevTrace.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FiniteLoneFromSquareMoment.
Variables (R : realType) (E : choiceType) (mu : set E -> \bar R).
Hypothesis hm : is_measure mu.
Variable mass : R.
Hypotheses (hMass : 0 <= mass) (hVol : mu setT=mass%:E).
Local Notation L p f := (total_scalar_lp mu p%:E f).
Local Notation N p f := (finite_total_scalar_lp_norm mu p%:E f).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).

Lemma mk2_6_14_nonnegative_lone_from_ltwo (f : E -> R) :
  (forall x, 0 <= f x) -> L 2 f ->
  L 1 f /\ N 1 f <= real_power mass (1-1/2) * N 2 f.
Proof.
move=> hf0 hf.
have hPow : Int (fun x => real_power (f x) 2) (real_power (N 2 f) 2).
  have h := @nonnegative_total_lp_power_integral R E mu hm 2 f hf hf0.
  apply: (measure_integral_graph_equivalent _ h)=> x z.
  by rewrite real_total_integrand_graph /extended_positive_power.
have [c [_ [hInt hBound]]] := @giusti_2_14_lower_moment_bound R E mu hm f mass 1 2 _
  hMass hVol ltr01 (ltr1n R 2) hf0 hPow.
have eF : (fun x => real_power (f x) 1) = f.
  by apply: funext=> x; exact: real_power_one_exponent (hf0 x).
rewrite eF in hInt.
split; first exact: (@summable_real_total_lone R E mu hm f (ex_intro _ c hInt)).
have eAbs : (fun x => `|f x|) = f.
  by apply: funext=> x; rewrite ger0_norm.
have hNorm := @total_lone_norm_from_absolute_integral R E mu hm f c hf.2.1 ltac:(by rewrite eAbs).
have hN0 := @function_seminorm_nonnegative R E (total_scalar_lp mu 2%:E)
  (finite_total_scalar_lp_norm mu 2%:E) (@finite_total_scalar_lp_norm_laws R E mu hm 2%:E) f hf.
have hHalf : 0 < (1/2 : R) by rewrite divr_gt0 ?ltr01 ?ltr0n.
have eQ : (2*(1/2) : R) = 1 by rewrite mul1r mulfV ?pnatr_eq0.
rewrite (real_power_positive_iterate hN0 (ltr0n R 2) hHalf) eQ (real_power_one_exponent hN0) in hBound.
by rewrite /finite_total_scalar_lp_norm hNorm mulrC.
Qed.
End FiniteLoneFromSquareMoment.

Section VectorZeroTraceEmbedding.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable U : set E.
Hypothesis hU : forall x, U x -> norm_domain_interior NX U x.
Local Notation mu := (measure_restrict Leb U).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation L p f := (total_scalar_lp mu p%:E f).
Local Notation N p f := (finite_total_scalar_lp_norm mu p%:E f).
Local Notation ylen u := (fun x : E => NY (u x)).
Local Notation hlen F := (fun x : E => NH (F x)).
Local Notation Trace p u F := (@mk2_6_16_vector_w1p_zero_trace R m k U hU p u F).
Local Notation TestValue := (@distribution_test_value R X Y NX NY
  (inner_norm_real_norm hX) (inner_norm_real_norm hY) U hU).
Local Notation grad theta := (@current_map_differential R m k U (TestValue theta)).

Theorem mk2_6_14_zero_trace_ltwo_to_lone mass (u : X -> Y) (F : X -> H) :
  0 <= mass -> mu setT=mass%:E -> Trace 2 u F -> Trace 1 u F.
Proof.
move=> hMass hVol [[hu [hF [huL [hFL hw]]]] hApprox].
pose C := real_power mass (1-1/2).
have hC : 0 <= C := real_power_nonnegative _ _.
have hYEmb (v : X -> Y) := @mk2_6_14_nonnegative_lone_from_ltwo R E mu hm mass hMass hVol
  (ylen v) (fun x => inner_norm_nonnegative hY _).
have hHEmb (G : X -> H) := @mk2_6_14_nonnegative_lone_from_ltwo R E mu hm mass hMass hVol
  (hlen G) (fun x => inner_norm_nonnegative hH _).
split.
- exact: (conj hu (conj hF (conj (hYEmb _ huL).1 (conj (hHEmb _ hFL).1 hw)))).
move=> eps he.
have hDen : 0 < 1+C := ltr_wpDr hC ltr01.
have [theta [hV [hG [hVd [hGd hClose]]]]] := hApprox (eps/(1+C)) (divr_gt0 he hDen).
have [hV1 _] := hYEmb _ hV.
have [hG1 _] := hHEmb _ hG.
have [hVd1 hVB] := hYEmb _ hVd.
have [hGd1 hGB] := hHEmb _ hGd.
exists theta; split=> //; split=> //; split=> //; split=> //.
apply: le_lt_trans (lerD hVB hGB) _.
rewrite -mulrDr.
pose err := N 2 (ylen (fun x => TestValue theta x-u x)) + N 2 (hlen (fun x => grad theta x-F x)).
change (C*err < eps).
have hN0 := @function_seminorm_nonnegative R E (total_scalar_lp mu 2%:E)
  (finite_total_scalar_lp_norm mu 2%:E) (@finite_total_scalar_lp_norm_laws R E mu hm 2%:E).
have hErr : 0 <= err := addr_ge0 (hN0 _ hVd) (hN0 _ hGd).
have hLe : C <= 1+C by rewrite lerDr ler01.
apply: le_lt_trans (ler_wpM2r hErr hLe) _.
by rewrite mulrC -ltr_pdivlMr.
Qed.
End VectorZeroTraceEmbedding.
