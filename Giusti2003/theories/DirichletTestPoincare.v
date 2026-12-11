(** Giusti (2003), §10.4, equation (10.62), pp. 369–370.
    Apply the zero-trace Poincaré estimate of Gilbarg and Trudinger
    (7.37) to the smooth test coordinates and sum the squares. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct Hom
  FiniteCoordinates InnerMetric InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP NormMetric
  NormDifferentialUP NormDifferentialLocal NormClassOneUP Distributions DistributionIteratedDerivative
  SymmetricMonomialTuples SmoothCompactSet EuclideanLebesgueDimensions EuclideanBallVolume TopologicalBorel
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralUniqueness MeasureIntegralAlmostEquality
  MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality AdmissibleDeformationRectifiableRestriction
  SummableRealFunctionUP PartialFunctionBasic EllipticFiniteTestIntegrals
  RealPower RealPowerNaturalHausdorff ModuleQuotient SubspaceCarrier.
From GT2001 Require Import SobolevTraceGradientApproximation SobolevFirstOrderTest
  SobolevClassicalDerivative SobolevClassicalGradient PotentialSmoothPoincare.
From Giusti2003 Require Import SquareIntegrablePairing SquareIntegrableQuotient
  SquareIntegrableFields FiniteHilbertProduct.
From Giusti2003 Require Import DirichletTestGradientEmbedding DirichletVolumeFunctional.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletTestPoincare.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable U : set X.
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x) (hBorel : borel_set (U : set T)).
Local Notation mu := (measure_restrict Leb (U : set T)).
Local Notation hm := (measure_restrict_is_measure hLeb (U : set T)).
Local Notation DS := (@distribution_smooth_space R X R^o NX NS GX GS U hU).
Local Notation ev := (@distribution_smooth_value R X R^o NX NS GX GS U hU).
Local Notation hS := (@distribution_smooth_laws R X R^o NX NS GX GS U hU).
Local Notation DD := (@distribution_smooth_derivatives R X R^o NX NS GX GS U hU).
Local Notation hD := (@distribution_smooth_derivative_laws R X R^o NX NS GX GS U hU).
Local Notation DT := (@distribution_test_space R X R^o NX NS GX GS U hU).
Local Notation tv := (@distribution_test_value R X R^o NX NS GX GS U hU).
Local Notation derive := (@distribution_test_iterated_derivative R X R^o NX NS GX GS U hU DS ev hS DD hD).
Local Notation word i := (symmetric_monomial_tuple (@coordinate_basis R m) (gt_one_coordinate_multiindex i)).
Local Notation I := [the finType of ('I_m * 'I_k)%type].
Local Notation Tests := (GRing.Lmodule.clone R {ffun 'I_k -> DT} _).
Local Notation F := (GRing.Lmodule.clone R (T -> R^o) _).
Local Notation S := (@giusti_ltwo_subspace R T mu hm).
Local Notation V := (subspace_space S).
Local Notation valF := (@subspace_val R F S).
Local Notation Q := (@module_quotient R V (@giusti_ltwo_null_subspace R T mu hm)).
Local Notation Bq := (@giusti_ltwo_quotient_pairing R T mu hm).
Local Notation hq := (@giusti_ltwo_quotient_inner_product R T mu hm).
Local Notation hValue := (@giusti_product_inner_product R Q [the finType of 'I_k] Bq hq).
Local Notation hGrad := (@giusti_product_inner_product R Q I Bq hq).
Local Notation Value := (@giusti_ltwo_field_projection R T [the finType of 'I_k] mu hm).
Local Notation G := (@giusti_10_15_dirichlet_gradient_embedding R m k U hU).
Local Notation values := (@giusti_10_61_test_values R m k U hU).
Local Notation lifted := (@giusti_10_15_dirichlet_test_gradient_representative R m k U hU).
Local Notation It f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Variable v : R.
Hypotheses (hmPos : (0 < m)%N) (hv : 0 < v) (hvE : Leb U = v%:E).
Local Notation rho := (real_power (v/(@euclidean_unit_ball_volume R m)) (m%:R)^-1).

Theorem giusti_10_62_poincare_on_actual_tests (phi : Tests) :
  inner_norm hValue (Value (values phi)) <= rho * inner_norm hGrad (G phi).
Proof.
pose f (i : 'I_m) (j : 'I_k) x := tv (derive (word i) (phi j)) x.
pose row j : {ffun 'I_m -> V} := [ffun i => lifted phi (i,j)].
pose a j := (inner_norm (@giusti_product_inner_product R Q [the finType of 'I_m] Bq hq)
  (@giusti_ltwo_field_projection R T [the finType of 'I_m] mu hm (row j)))^+2.
have ha j : It (fun x => \sum_(i < m) (f i j x)^+2) (a j).
  have h := @giusti_ltwo_field_norm_integral R T [the finType of 'I_m] mu hm (row j).
  have e : (fun x => \sum_(i < m) (valF (row j i) x)^+2) =
      fun x => \sum_(i < m) (f i j x)^+2.
    apply: funext=> x; apply: eq_bigr=> i _.
    by rewrite /row ffunE giusti_10_15_dirichlet_test_gradient_representativeE.
  by rewrite e in h.
have hb j : exists b, It (fun x => (tv (phi j) x)^+2) b /\ 0 <= b <= rho^+2*a j.
  have [C [D [hC [hOff hClass]]]] := @gt_7_22_smooth_test_whole_extension R m U hU (phi j).
  have hEq : measure_almost_equal mu (real_total_integrand (fun x => \sum_(i < m) (f i j x)^+2))
      (real_total_integrand (fun x => (NX (@gt_classical_gradient R m D x))^+2)).
    apply: (@measure_almost_everywhere_mono R T mu hm _ _ _
      (@measure_restrict_almost_everywhere_set R T Leb hLeb U))=> x hx.
    exists ((NX (@gt_classical_gradient R m D x))^+2)%:E; rewrite !real_total_integrand_graph; split=> //.
    rewrite inner_norm_sqr /euclidean_inner_product.
    congr ((_ : R)%:E).
    apply: eq_bigr=> i _.
    rewrite /gt_classical_gradient ffunE -expr2 /f.
    have hD' := @norm_differential_restrict R X R^o NX NS setT U (tv (phi j)) x (D x)
      (fun _ _ => Logic.I) (@hU x hx)
      (@norm_class_one_differential R X R^o NX NS setT (tv (phi j)) D hClass x Logic.I).
    by rewrite (@gt_7_22_first_test_derivative R m U hU (phi j) i x (D x) hx hD').
  have hGa := @measure_integral_almost_equal R T mu hm _ _ _ (ha j) hEq.
  have eG : (fun x => real_power `|NX (@gt_classical_gradient R m D x)| 2) =
      fun x => (NX (@gt_classical_gradient R m D x))^+2.
    apply: funext=> x.
    by rewrite (ger0_norm (inner_norm_nonnegative hX _)) real_power_natural_exponent ?inner_norm_nonnegative.
  have hTwo : (1:R) < 2 by rewrite ltr1n.
  have [b [hB hBnd]] := @gt_7_37_smooth_compact_poincare R m U hBorel v 2 (tv (phi j)) D C
    hClass hC hOff (a j) hmPos hv hTwo hvE (eq_ind_r (fun q => It q (a j)) hGa eG).
  have eTest : (fun x => real_power `|tv (phi j) x| 2) = fun x => (tv (phi j) x)^+2.
    by apply: funext=> x; rewrite real_power_natural_exponent ?normr_ge0 // -normrX (ger0_norm (sqr_ge0 _)).
  have hR : 0 <= rho := real_power_nonnegative _ _.
  by exists b; rewrite -eTest -[rho^+2](@real_power_natural_exponent R rho 2).
have [b hB] := choice hb.
have hSumB := @elliptic_finite_test_integrals_sum R T mu hm [the finType of 'I_k]
  (fun j x => (tv (phi j) x)^+2) b (fun j => (hB j).1).
have hSumA := @elliptic_finite_test_integrals_sum R T mu hm [the finType of 'I_k]
  (fun j x => \sum_(i < m) (f i j x)^+2) a ha.
have hVal := @giusti_ltwo_field_norm_integral R T [the finType of 'I_k] mu hm (values phi).
have eVal : (fun x => \sum_(j < k) (valF (values phi j) x)^+2) =
    fun x => \sum_(j < k) (tv (phi j) x)^+2.
  by apply: funext=> x; apply: eq_bigr=> j _; rewrite giusti_10_61_test_valuesE.
rewrite eVal in hVal.
have hGI := @giusti_10_15_dirichlet_test_gradient_square R m k U hU phi.
have eGrad : (fun x => \sum_(j < k) \sum_(i < m) (f i j x)^+2) =
    fun x => \sum_(ij : I) (f ij.1 ij.2 x)^+2.
  by apply: funext=> x; rewrite exchange_big pair_bigA.
rewrite eGrad in hSumA.
have eA := EFin_inj (measure_integral_unique hGI hSumA).
have eB := EFin_inj (measure_integral_unique hVal hSumB).
have hR : 0 <= rho := real_power_nonnegative _ _.
rewrite -(ler_sqr (inner_norm_nonnegative hValue _) (mulr_ge0 hR (inner_norm_nonnegative hGrad _))).
rewrite exprMn eA eB mulr_sumr.
by apply: ler_sum=> j _; exact: (andP (hB j).2).2.
Qed.
End DirichletTestPoincare.
