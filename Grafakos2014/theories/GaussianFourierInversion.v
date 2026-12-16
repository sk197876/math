(** Grafakos (2014), Theorem 2.2.14(2), pp. 112–113.
    Let the Gaussian scale tend to zero in (2.2.15).
    This is the inversion step for a real continuous bounded
    input with summable input and transform components. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology
  num_normedtype normed_module realfun ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  EuclideanLebesgueDimensions EuclideanCoordinateTopology RealMetricBackground
  MeasureUP MeasureIntegralUP MeasureIntegralUniqueness MeasureAlmostUP MeasureAlmostBasic
  MeasurableFunctionUP SummableRealFunctionUP SummableRealArithmetic
  BorelRegularMeasureUP BorelFunctionUP BorelFunctionBasic BorelFiniteRealProduct
  BorelProductMaps SeparableMetricBaseSealed RealLineSeparability TopologicalProductMaps
  SobolevTaylorMeasurability VectorDaniellPairingMeasurability
  PartialFunctionUP PartialExtendedOrderLoci PartialAbsolutePartsGraph PartialDominatedConvergence
  MeasureBoundedConvergence ExtendedRealOrderLimit ExtendedIncreasingLimitSupremum
  ExtendedPositivePower ExtendedPositivePowerLimit RealPowerNaturalHausdorff
  RealScalarOrderLimits RealErrorOrderLimit GeometricUniformTail
  RealExponentialUP RealExponentialSealed RealExponentialLaws RealExponentialOrderLimit
  RealTrigonometryUP CircularTrigonometryUP CircularTrigonometrySealed.
From Grafakos2014 Require Import FourierPhase FourierDerivative FourierJointKernel GaussianNormalization.
From Grafakos2014 Require Import GaussianKernel GaussianApproximation GaussianExchange.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section FourierInversion.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation T := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation M := (real_line_metric R).
Local Notation TT := [the topologicalType of (T*T)%type].
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n).
Local Notation J := (@real_total_integrand R T).
Local Notation Int f a := (is_measure_integral Leb (J f) a%:E).
Local Notation Lim z a := (extended_order_limit (fun j => (z j)%:E) a%:E).
Local Notation G := (@grafakos_gaussian R n).
Local Notation pi := (@CircularTrigonometry.half_period R).
Local Notation hE := (@RealExponential.laws R).
Local Notation hTr := (circular_trig_basic (@CircularTrigonometry.laws R)).
Local Notation exp := (@RealExponential.exponential R).
Local Notation cos := (@grafakos_fourier_cos R n).
Local Notation sin := (@grafakos_fourier_sin R n).
Local Notation angle := (@grafakos_fourier_angle R n).
Local Notation TF := (@grafakos_fourier_real_function R n).

Local Lemma borel_real_add (f g : T -> M) :
  is_borel_function f -> is_borel_function g ->
  is_borel_function (fun x : T => (f x+g x : M)).
Proof.
move=> hf hg.
have [D [hCount hDense]] := @real_line_countable_dense R.
pose B := @SeparableMetricBase.value R [the metricType R of M] D hCount hDense.
have hB := @SeparableMetricBase.laws R [the metricType R of M] D hCount hDense.
have hPair := @borel_pair_function T M M f g B B hB hB hf hg.
apply: (@borel_function_composition T [the topologicalType of (M*M)%type] M
  (fun x => (f x,g x)) (fun p => (p.1+p.2 : M)) hPair).
apply: continuous_borel_function.
change (continuous (fun p : R^o*R^o => p.1+p.2)).
move=> p; apply: continuousD; [exact: first_projection_continuous|exact: second_projection_continuous].
Qed.

Local Lemma borel_real_negate (f : T -> M) :
  is_borel_function f -> is_borel_function (fun x : T => (-f x : M)).
Proof.
move=> hf; apply: (@borel_function_composition T M M f (fun x => (-x : M)) hf).
apply: continuous_borel_function.
have e : (fun x : M => (-x : M)) = (fun x : M => ((-1)*x : M)).
  by apply: funext=> x; rewrite mulN1r.
rewrite e=> x.
apply: (@continuousM R [the topologicalType of M] (fun _ => -1) id x);
  [exact: cst_continuous|exact: cvg_id].
Qed.

Local Lemma borel_gaussian_dilation (r : R) :
  is_borel_function (fun x : T => (G (r*:x) : M)).
Proof.
apply: continuous_borel_function.
have h : continuous (fun x : T => (r*:x : T)).
  apply: euclidean_map_continuous=> i.
  have e : (fun x : T => ((r*:x) i : M)) = (fun x : T => (r*x i : M)).
    by apply: funext=> x; rewrite ffunE.
  rewrite e=> x.
  apply: (@continuousM R [the topologicalType of T] (fun _ => r) _ x); first exact: cst_continuous.
  exact: (@euclidean_coordinate_continuous R n i x).
by move=> x; exact: (continuous_comp (@h x) (@grafakos_gaussian_continuous R n (r*:x))).
Qed.

Local Lemma gaussian_le_one x : G x <= 1.
Proof.
rewrite /grafakos_gaussian -(real_exponential_zero hE) real_exponential_order.
rewrite mulNr oppr_le0.
exact: mulr_ge0 (ltW (@grafakos_gaussian_half_period_positive R)) (sqr_ge0 _).
Qed.

Local Lemma gaussian_weight_convergence (r : nat -> R) x :
  (forall j, 0 < r j) -> Lim r 0 -> Lim (fun j => G (r j*:x)) 1.
Proof.
move=> hr hLim.
have hr0 j : (0 <= (r j)%:E)%E by rewrite lee_fin ltW.
have hp : (0:R) < 2 by rewrite ltr0n.
have hZero : (0 <= (0:R)%:E)%E by rewrite lee_fin.
have h := @extended_positive_power_order_limit R (fun j => (r j)%:E) 0 2 hr0 hZero hp hLim.
have hSq j : extended_positive_power ((r j)%:E) 2 = ((r j)^+2)%:E.
  by rewrite /extended_positive_power real_power_natural_exponent ?ltW.
have hSq0 : extended_positive_power (0 : \bar R) 2 = 0.
  change (extended_positive_power ((0:R)%:E) 2 = (0:R)%:E).
  by rewrite /extended_positive_power real_power_natural_exponent ?ler00 // expr0n.
have hP : Lim (fun j => (r j)^+2) 0.
  have e : (fun j => extended_positive_power ((r j)%:E) 2) = fun j => ((r j)^+2)%:E
    by apply: funext=> j; exact: hSq.
  by rewrite e hSq0 in h.
have hA := @real_scalar_order_limit R (fun j => (r j)^+2) 0 (-pi*(NX x)^+2) hP.
rewrite mulr0 in hA.
have hG := @real_exponential_order_limit R (fun j => -pi*(NX x)^+2*(r j)^+2) 0 hA.
rewrite (real_exponential_zero hE) in hG.
have eG : (fun j => (exp (-pi*(NX x)^+2*(r j)^+2))%:E) =
    (fun j => (G (r j*:x))%:E).
  apply: funext=> j; congr _%:E.
  rewrite /grafakos_gaussian inner_normZ (ger0_norm (ltW (hr j))) exprMn.
  congr (exp _); ring.
by rewrite eG in hG.
Qed.

Local Lemma gaussian_weighted_integral_limit (r : nat -> R) (u : T -> M) a (v : nat -> R) :
  (forall j, 0 < r j) -> Lim r 0 -> is_borel_function u -> Int u a ->
  (forall j, Int (fun x : T => G (r j*:x)*u x) (v j)) ->
  Lim v a.
Proof.
move=> hr hLim hB hu hv.
have hAbs := @summable_real_absolute R T Leb hLeb u (ex_intro (fun a : R => Int u a) a hu).
have hMeas j : is_measure_measurable_function Leb (J (fun x : T => G (r j*:x)*u x)).
  apply: (@sobolev_borel_scalar_integrand_measurable R T Leb hLeb
    (borel_regular_borel_measurable hLeb (@euclidean_lebesgue_borel_regular R n))).
  exact: (@borel_finite_real_product R T _ _ (@borel_gaussian_dilation (r j)) hB).
have hDom j : measure_almost_everywhere Leb
    (partial_extended_le_locus (partial_extended_function_absolute_value (J (fun x : T => G (r j*:x)*u x))) (J (fun x : T => `|u x|))).
  apply: (@measure_almost_everywhere_mono R T Leb hLeb _ _ _ (measure_almost_everywhere_true hLeb))=> x _.
  exists (`|G (r j*:x)*u x|)%:E,(`|u x|)%:E; split.
  - exists (G (r j*:x)*u x)%:E; split; first by rewrite real_total_integrand_graph.
    exact: abse_EFin.
  split; first by rewrite real_total_integrand_graph.
  rewrite lee_fin normrM (ger0_norm (ltW (@grafakos_gaussian_positive R n _))).
  have h := @ler_wpM2r R _ (normr_ge0 (u x)) _ _ (@gaussian_le_one (r j*:x)).
  by rewrite mul1r in h.
have hP : measure_almost_everywhere Leb
    (partial_extended_convergence_locus (fun j => J (fun x : T => G (r j*:x)*u x)) (J u)).
  apply: (@measure_almost_everywhere_mono R T Leb hLeb _ _ _ (measure_almost_everywhere_true hLeb))=> x _.
  exists (fun j => (G (r j*:x)*u x)%:E),(u x)%:E.
  split; first by move=> j; rewrite real_total_integrand_graph.
  split; first by rewrite real_total_integrand_graph.
  have h := @real_scalar_order_limit R (fun j => G (r j*:x)) 1 (u x)
    (@gaussian_weight_convergence r x hr hLim).
  have e : (fun j => (u x*G (r j*:x))%:E) = (fun j => (G (r j*:x)*u x)%:E)
    by apply: funext=> j; rewrite mulrC.
  by rewrite e mulr1 in h.
have [w [d [b [hw [hb [_ [_ hWB]]]]]]] := @measure_bounded_convergence R T Leb hLeb
  (fun j => J (fun x : T => G (r j*:x)*u x)) (J u) (J (fun x : T => `|u x|)) hAbs hMeas hu.1 hDom hP.
have eW : w = v by apply: funext=> j; exact: EFin_inj (measure_integral_unique (hw j) (hv j)).
have eB := EFin_inj (measure_integral_unique hb hu).
by rewrite eW eB in hWB.
Qed.

Theorem grafakos_2_2_14_real_inversion (f : T -> M) B (t : T) :
  continuous f -> (forall x, `|f x| <= B) ->
  summable_real_functions Leb f ->
  is_borel_function (fun x : T => ((TF f x).1 : M)) ->
  is_borel_function (fun x : T => ((TF f x).2 : M)) ->
  summable_real_functions Leb (fun x => (TF f x).1) ->
  summable_real_functions Leb (fun x => (TF f x).2) ->
  Int (fun x : T => (TF f x).1*cos t x-(TF f x).2*sin t x) (f t) /\
  Int (fun x : T => (TF f x).2*cos t x+(TF f x).1*sin t x) 0.
Proof.
move=> hf hB hF hRB hIB hR hI.
pose P x := ((TF f x).1*cos t x-(TF f x).2*sin t x : M).
pose Q x := ((TF f x).2*cos t x+(TF f x).1*sin t x : M).
have hSection : continuous (fun x : T => (x,t)).
  apply: (@topological_pair_continuous T T T id (fun _ => t)); last exact: cst_continuous.
  by move=> x; exact: cvg_id.
have hc := @borel_function_composition T TT M _ _
  (continuous_borel_function hSection) (@grafakos_fourier_joint_cos_borel R n).
have hs := @borel_function_composition T TT M _ _
  (continuous_borel_function hSection) (@grafakos_fourier_joint_sin_borel R n).
have hPB : @is_borel_function T M P :=
  @borel_real_add _ _ (@borel_finite_real_product R T _ _ hRB hc)
    (@borel_real_negate _ (@borel_finite_real_product R T _ _ hIB hs)).
have hQB : @is_borel_function T M Q :=
  @borel_real_add _ _ (@borel_finite_real_product R T _ _ hIB hc)
    (@borel_finite_real_product R T _ _ hRB hs).
have [p hp] := @summable_real_absolute R T Leb hLeb _ hR.
have [q hq] := @summable_real_absolute R T Leb hLeb _ hI.
have hM := @real_total_integral_add R T Leb hLeb _ _ _ _ hp hq.
have hProd (v w : R) : `|w| <= 1 -> `|v*w| <= `|v|.
  move=> hw; rewrite normrM.
  have h := @ler_wpM2l R _ (normr_ge0 v) _ _ hw.
  by rewrite mulr1 in h.
have hPC x : `|P x| <= `|(TF f x).1|+`|(TF f x).2|.
  rewrite /P; apply: le_trans (ler_normD _ _) _.
  rewrite normrN.
  exact: lerD (hProd _ _ (real_cosine_bound hTr _)) (hProd _ _ (real_sine_bound hTr _)).
have hQC x : `|Q x| <= `|(TF f x).1|+`|(TF f x).2|.
  rewrite /Q; apply: le_trans (ler_normD _ _) _.
  rewrite [`|(TF f x).1| + `|(TF f x).2|]addrC; apply: lerD.
  - exact: hProd _ _ (real_cosine_bound hTr _).
  exact: hProd _ _ (real_sine_bound hTr _).
have ht u := @sobolev_borel_scalar_integrand_measurable R T Leb hLeb
  (borel_regular_borel_measurable hLeb (@euclidean_lebesgue_borel_regular R n)) u.
have [A [hA _]] := @real_total_dominated_integral R T Leb hLeb _ _ _ (ht P hPB) hM hPC.
have [D [hD _]] := @real_total_dominated_integral R T Leb hLeb _ _ _ (ht Q hQB) hM hQC.
pose r (j : nat) := ((2:R)^-1)^+j.
have hr j : 0 < r j by rewrite /r exprn_gt0 ?invr_gt0 ?ltr0n.
have hLim : Lim r 0.
  apply: real_error_extended_order_limit=> e he.
  have hhalf : 0 < (2:R)^-1 < 1 by rewrite invr_gt0 ltr0n invf_lt1 ?ltr1n ?ltr0n.
  have [j hj] := @geometric_uniform_tail R (2:R)^-1 1 e hhalf ler01 he.
  exists j=> k hk; rewrite subr0 (ger0_norm (ltW (hr k))).
  by move: (hj k hk); rewrite mulr1.
have [b hb] := @summable_real_absolute R T Leb hLeb f hF.
have hReg j := @grafakos_2_2_15_gaussian_exchange R n (r j) t (hr j) f b
  (continuous_borel_function hf) hF hb.
have [v hv] := choice hReg.
have [w [hw hWL]] := @grafakos_1_2_19_gaussian_approximation R n f hf B hB t r hr hLim.
have e : v = w.
  by apply: funext=> j; exact: EFin_inj (measure_integral_unique (hv j).1 (hw j)).
have hV := @gaussian_weighted_integral_limit r P A v hr hLim hPB hA (fun j => (hv j).2.1).
have hZ := @gaussian_weighted_integral_limit r Q D (fun _ => 0) hr hLim hQB hD (fun j => (hv j).2.2).
rewrite e in hV.
have e1 := EFin_inj (extended_order_limit_unique hV hWL).
have e2 := EFin_inj (extended_order_limit_unique hZ (@real_constant_order_limit R 0)).
by rewrite e1 in hA; rewrite e2 in hD.
Qed.
End FourierInversion.
