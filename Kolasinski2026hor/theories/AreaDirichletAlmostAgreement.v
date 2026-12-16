(** MK2, Lemma 7.6. Pass the weak solution and zero trace to
    its classical representative through almost-everywhere agreement. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions Hom InnerNorm InnerMetric HilbertFormCompactness RealNormUP
  NormDifferentialUP MeasureUP MeasureSubsetIntegral MeasureRestriction MeasureIntegralUP
  PartialFunctionUP MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality
  MeasurableFunctionUP MeasurableAlmostModification RestrictedIntegralIdentity
  MeasureIntegralAlmostEquality SummableRealFunctionUP TotalScalarLpUP TotalScalarLpClosure
  TotalScalarLpAlmostEquality TotalScalarLpFiniteSeminorm MeasureLpAlmostEquality
  Distributions CurrentMapDifferential.
From MK2 Require Import VectorSobolevTrace EllipticOperators.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletAlmostAgreement.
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
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation T := (inner_metric_space hX).
Local Notation TY := (inner_metric_space hY).
Local Notation TH := (inner_metric_space hH).
Local Notation S := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variables (U : set X) (hU : forall x, U x -> norm_domain_interior NX U x).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hm := (measure_restrict_is_measure hLeb U).
Local Notation W p := (@mk2_6_2_vector_w1p R m k U hU p).
Local Notation Trace p := (@mk2_6_16_vector_w1p_zero_trace R m k U hU p).
Local Notation Len p := (finite_total_scalar_lp_norm mu p%:E).
Local Notation L p := (total_scalar_lp mu p%:E).
Local Notation AE f g := (measure_almost_everywhere mu [set x : T | f x=g x]).
Local Notation Act := (@mk2_6_2_L_action R m k U hU U).
Local Notation DD := (@distribution_space R X Y NX NY GX GY U hU).
Local Notation I f a := (is_measure_integral mu (real_total_integrand f) a).

Local Lemma scalar_lp_agreement (p : R) (f g : T -> R) : AE f g -> L p f ->
  L p g /\ Len p f=Len p g.
Proof.
move=> hAE hf.
have hEq : measure_almost_equal mu (total_scalar_function f) (total_scalar_function g).
  apply: (@measure_almost_equal_total R T R mu f g).2; exact hAE.
have hLf := (@total_scalar_lp_finite_equivalence R T mu hm p f).1 hf.
have hg := (@total_scalar_lp_finite_equivalence R T mu hm p g).2
  (@measure_lp_function_almost_equal R T R^o S GS mu hm p _ _ hLf hEq).
split; first exact hg.
by rewrite /finite_total_scalar_lp_norm (total_scalar_lp_norm_almost_equal hm hf hg hAE).
Qed.

Local Lemma scalar_integral_agreement (f g : T -> R) a : AE f g -> I f a -> I g a.
Proof.
move=> hAE hI.
apply: (@measure_integral_almost_equal R T mu hm _ _ _ hI).
apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hAE)=> x hx.
exists (f x)%:E; by rewrite !real_total_integrand_graph hx.
Qed.

Theorem mk2_7_6_sobolev_representative_agreement p (u v : X -> Y) (F G : X -> H) :
  AE u v -> AE F G -> W p u F -> W p v G.
Proof.
move=> huF hFG [hU0 [hF0 [hUL [hFL hWeak]]]].
split.
- apply: (@measurable_function_almost_equal R T TY mu hm _ _ hU0).
  exact: (@measure_almost_equal_total R T TY mu u v).2.
split.
- apply: (@measurable_function_almost_equal R T TH mu hm _ _ hF0).
  exact: (@measure_almost_equal_total R T TH mu F G).2.
split.
- have hEq : AE (fun x : T => NY (u x)) (fun x => NY (v x)).
    apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ huF)=> x hx; by move: hx=> /= ->.
  exact (scalar_lp_agreement hEq hUL).1.
split.
- have hEq : AE (fun x : T => NH (F x)) (fun x => NH (G x)).
    apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hFG)=> x hx; by move: hx=> /= ->.
  exact (scalar_lp_agreement hEq hFL).1.
move=> i theta.
have [a [hA hB]] := hWeak i theta.
exists a; split.
- apply: (scalar_integral_agreement _ hA).
  apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ huF)=> x hx; by move: hx=> /= ->.
apply: (scalar_integral_agreement _ hB).
apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hFG)=> x hx; by move: hx=> /= ->.
Qed.

Theorem mk2_7_6_trace_representative_agreement p (u v : X -> Y) (F G : X -> H) :
  AE u v -> AE F G -> Trace p u F -> Trace p v G.
Proof.
move=> huv hFG [hW hApprox]; split; first exact: mk2_7_6_sobolev_representative_agreement huv hFG hW.
move=> e he.
have [theta [hV [hD [hUL [hFL hB]]]]] := hApprox e he.
exists theta; split; first exact hV.
split; first exact hD.
have hVagree : AE (fun x : T => NY (@distribution_test_value R X Y NX NY GX GY U hU theta x-u x))
    (fun x => NY (@distribution_test_value R X Y NX NY GX GY U hU theta x-v x)).
  apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ huv)=> x hx; by move: hx=> /= ->.
pose d := @current_map_differential R m k U (@distribution_test_value R X Y NX NY GX GY U hU theta).
have hDagree : AE (fun x : T => NH (d x-F x)) (fun x => NH (d x-G x)).
  apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hFG)=> x hx; by move: hx=> /= ->.
have [hL heL] := scalar_lp_agreement hVagree hUL.
have [hK heK] := scalar_lp_agreement hDagree hFL.
by split=> //; split=> //; rewrite -heL -heK.
Qed.

Theorem mk2_7_6_stationary_representative_agreement (dG : H -> Hom H R^o)
    (F G : X -> H) (S0 : DD) :
  measure_measurable Leb U -> AE F G -> Act dG F S0 -> Act dG G S0.
Proof.
move=> hM hFG hA theta.
have h := hA theta.
rewrite setIid in h *.
apply/(@restricted_integral_zero_extension_iff R T Leb hLeb U _ _ hM).
apply: (scalar_integral_agreement _
  ((@restricted_integral_zero_extension_iff R T Leb hLeb U _ _ hM).2 h)).
apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hFG)=> x hx; by move: hx=> /= ->.
Qed.
End DirichletAlmostAgreement.
