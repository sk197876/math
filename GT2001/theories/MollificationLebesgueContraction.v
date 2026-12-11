(** Gilbarg and Trudinger (2001), Lemma 7.2, pp. 148–149.
    Specialise the kernel bound (7.15) to a translated Euclidean
    convolution and derive its product and section hypotheses. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct InnerMetric InnerNorm
  HilbertFormCompactness RealNormUP NormMetric NormMetricContinuity NormMetricSubtractContinuity NormMetricScaleContinuity
  RealMetricBackground ScalarNormExtendedEmbedding LocalUniquenessExample TopologicalProductMaps
  ConjugateExponents RealPower MeasureUP MeasureIntegralUP MeasureIntegralUniqueness
  MeasurableFunctionUP SummableRealNormed SummableRealFunctionUP SummableRealArithmetic
  BorelFunctionUP BorelFunctionBasic BorelFiniteRealProduct
  EuclideanLebesgueDimensions EuclideanAdditiveGroup EuclideanLebesgueTranslation EuclideanReflectionTranslation
  EuclideanDistributionMeasureContext EuclideanLebesgueHaar
  ProductMeasure ProductBorelRegularity InvariantRealIntegral
  TotalScalarLpUP TotalScalarLpFiniteSeminorm VectorDaniellPairingMeasurability.
From GT2001 Require Import PotentialPowerBorel PotentialRadialMeasurability.
From GT2001 Require Import MollificationKernelContraction.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section LebesgueContraction.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation E := (real_norm_metric_space GX).
Local Notation M := (real_line_metric R).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation S := (real_norm_metric_space GS).
Local Notation TT := [the topologicalType of (T*T)%type].
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Local Notation pi := (product_measure hm hm).
Local Notation Int f a := (is_measure_integral Leb (real_total_integrand f) a%:E).

Theorem gt_7_15_euclidean_convolution_contraction (p a C : R) (phi : E -> M) (f g : T -> M) :
  1 < p -> 0 <= a -> continuous phi -> (forall z, 0 <= phi z <= C) ->
  Int (fun z : T => phi z) 1 ->
  is_borel_function f -> is_borel_function g ->
  Int (fun y : T => real_power `|f y| p) a ->
  (forall x, Int (fun y : T => phi (x-y)*f y) (g x)) ->
  total_scalar_lp Leb p%:E g /\ total_scalar_lp Leb p%:E f /\
  finite_total_scalar_lp_norm Leb p%:E g <= finite_total_scalar_lp_norm Leb p%:E f.
Proof.
move=> hp ha hPhi hPhiB hPhiI hf hg hfI hConv.
pose K (x y : T) := phi (x-y).
pose F (y : T) := (real_power `|f y| p : M).
have hReg := @euclidean_lebesgue_borel_regular R n.
have hMeas (u : T -> M) : is_borel_function u ->
    is_measure_measurable_function Leb (real_total_integrand u).
  exact: (@gt_7_14_borel_integrand R T Leb hm hReg u).
have hM (u : T -> M) : is_borel_function u ->
    is_measure_measurable_function Leb (total_scalar_function u).
  by move=> hu; exact: (@real_integrand_measurable_scalar_norm R T Leb hm u (hMeas u hu)).
have hK0 x y : 0 <= K x y := (andP (hPhiB (x-y))).1.
have hPair : continuous (fun p : T*T => ((p.1 : E),(p.2 : E))).
  apply: topological_pair_continuous=> z.
  - exact: (continuous_comp (@first_projection_continuous T T z)
      (@euclidean_distribution_inner_to_norm R n z.1)).
  exact: (continuous_comp (@second_projection_continuous T T z)
    (@euclidean_distribution_inner_to_norm R n z.2)).
have hKer : is_borel_function (fun z : T*T => (K z.1 z.2 : M)).
  apply: continuous_borel_function=> z.
  exact: (continuous_comp (hPair z) (continuous_comp
    (@real_norm_metric_subtract_continuous R _ NX GX (z.1,z.2)) (hPhi (z.1-z.2)))).
have hSect x : is_borel_function (fun y : T => (K x y : M)).
  apply: (@borel_function_composition T TT M (fun y : T => ((x : T),y)) _ _ hKer).
  apply: continuous_borel_function.
  apply: (@topological_pair_continuous T T T (fun _ => x) id); first exact: cst_continuous.
  by move=> y; exact: cvg_id.
have hAbs : continuous (fun z : M => (`|z| : M)).
  apply: (@metric_fixed_lipschitz_continuous R M M _ 1 ler01)=> x y.
  rewrite !real_line_metric_distanceE mul1r.
  exact (@real_norm_change_bound R R^o (fun z : R^o => `|z|) GS x y).
have hF : is_borel_function F.
  apply: (@gt_7_12_power_borel R T (fun y => (`|f y| : M)) _ _ p).
  - exact: borel_function_composition hf (continuous_borel_function hAbs).
  by move=> y; exact: normr_ge0.
have [Open hOpen] := euclidean_countable_open_base R n.
have hPi := @product_measure_borel_regular R T T Leb Leb hm hm Open Open hOpen hOpen hReg hReg.
have hProduct : is_measure_measurable_function pi
    (real_total_integrand (fun z : T*T => K z.1 z.2*F z.2)).
  apply: (@gt_7_14_borel_integrand R TT pi (product_measure_is_measure hm hm) hPi).
  apply: borel_finite_real_product hKer _.
  exact: borel_function_composition (continuous_borel_function (@second_projection_continuous T T)) hF.
have hXmass y : Int (fun x : T => K x y) 1.
  have hInj : injective (@euclidean_translation R n (-y)).
    move=> x z h.
    have he := congr1 (fun t : T => y+t) h.
    by rewrite /euclidean_translation !addrA addrN !add0r in he.
  have hInv := @invariant_real_total_integral R T Leb hm
    (@euclidean_translation R n (-y)) (fun z : T => phi z) 1
    hInj (@euclidean_lebesgue_translation_pushforward R n (-y)) hPhiI.
  have e : (fun x : T => phi (euclidean_translation (-y) x)) = (fun x : T => K x y).
    by apply: funext=> x; rewrite /K /euclidean_translation addrC.
  by rewrite e in hInv.
have hYmass x : Int (K x) 1.
  exact: (@invariant_real_total_integral R T Leb hm
    (fun z : T => x-z) (fun z : T => phi z) 1
    (can_inj (@euclidean_reflection_translation_involutive R n x))
    (@euclidean_reflection_translation_measure R n x) hPhiI).
have hRoot x t : is_borel_function (fun y : T => (real_power (K x y) t : M)).
  exact: (@gt_7_12_power_borel R T _ (hSect x) (hK0 x) t).
have hMoment x : exists b, Int (fun y : T => K x y*F y) b.
  have hi := @real_total_integral_scale R T Leb hm F a C hfI.
  have hB := @borel_finite_real_product R T _ _ (hSect x) hF.
  have hDom y : `|K x y*F y| <= C*F y.
    have hF0 : 0 <= F y := real_power_nonnegative _ _.
    rewrite (ger0_norm (mulr_ge0 (hK0 x y) hF0)).
    have hb : K x y <= C := (andP (hPhiB (x-y))).2.
    exact (@ler_wpM2r R (F y) hF0 (K x y) C hb).
  have [b [hb _]] := @real_total_dominated_integral R T Leb hm _ _ _ (hMeas _ hB) hi hDom.
  by exists b.
have [b hb] := choice hMoment.
have hCt := @euclidean_lebesgue_countably_measurable R n.
apply: (@gt_7_15_probability_kernel_contraction R T T Leb Leb hm hm p K f g b a
  hp ha hCt hCt hK0 hProduct (hM f hf) (hM g hg) _ _ hXmass hYmass hb hConv hfI).
- by move=> x; exact: hM _ (hRoot x _).
by move=> x; exact: hM _ (borel_finite_real_product (hRoot x _) hf).
Qed.
End LebesgueContraction.
