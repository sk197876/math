(** Gilbarg and Trudinger (2001), Lemma 7.2, pp. 148–149, estimate
    (7.15) for the exponent p = 1. The book obtains (7.15) from
    the pointwise bound |u_h(x)| <= int rho(z) |u(x-hz)| dz and
    Fubini; for p = 1 this pointwise bound is the triangle inequality
    for the integral, and the Fubini identity of
    MollificationFubiniMoment.v gives the L1 contraction. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerMetric InnerNorm HilbertFormCompactness RealNormUP NormMetric
  NormMetricContinuity NormMetricSubtractContinuity NormMetricScaleContinuity
  RealMetricBackground ScalarNormExtendedEmbedding LocalUniquenessExample
  TopologicalProductMaps RealPower MeasureUP CountablyMeasurableUP
  MeasureAlmostUP MeasureAlmostBasic MeasureLpAlmostEquality
  MeasureIntegralUP MeasureIntegralUniqueness MeasureIntegralGraphEquivalence
  MeasureIntegralAlmostEquality MeasureNonnegativeIntegral
  MeasurableFunctionUP MeasurableGraphEquivalence MeasurableNormPower
  PartialFunctionUP PartialFunctionBasic PartialNormPower
  SummableRealNormed SummableRealFunctionUP SummableRealArithmetic
  VectorDaniellHypotheses BorelFunctionUP BorelFunctionBasic
  BorelFiniteRealProduct LusinBorelVersion
  EuclideanLebesgueDimensions EuclideanAdditiveGroup
  EuclideanLebesgueTranslation EuclideanReflectionTranslation
  EuclideanDistributionMeasureContext EuclideanLebesgueHaar
  ProductMeasure ProductBorelRegularity InvariantRealIntegral
  TotalScalarLpUP TotalScalarLpFiniteSeminorm TotalScalarLpAlmostEquality
  TotalScalarPairing RealTotalCharacteristicBounds
  VectorDaniellPairingMeasurability.
From GT2001 Require Import PotentialLpHolder PotentialPowerBorel
  PotentialRadialMeasurability MollificationFubiniMoment.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section KernelContractionLone.
Variables (R : realType) (X Y : choiceType).
Variables (mu : set X -> \bar R) (nu : set Y -> \bar R).
Hypotheses (hm : is_measure mu) (hn : is_measure nu).
Local Notation pi := (product_measure hm hn).
Local Notation Int v f a :=
  (is_measure_integral v (real_total_integrand f) a%:E).
Local Notation Meas v f :=
  (is_measure_measurable_function v (total_scalar_function f)).
Local Notation L v := (total_scalar_lp v 1%:E).
Local Notation N v := (finite_total_scalar_lp_norm v 1%:E).

(** Source for [nonnegative_integral_value]: the integral of a
    nonnegative function is nonnegative, used for the norms in (7.15). *)
Local Lemma nonnegative_integral_value (Z : choiceType)
    (rho : set Z -> \bar R) (hr : is_measure rho) (f : Z -> R) a :
  (forall z, 0 <= f z) -> Int rho f a -> 0 <= a.
Proof.
move=> hf ha.
have hPos := @real_total_nonnegative_almost R Z rho hr f hf.
have [hI hI0] := @nonnegative_measurable_function_integral R Z rho hr _
  ha.1 hPos.
by move: hI0; rewrite (measure_integral_unique hI ha) lee_fin.
Qed.

(** Source for [lone_norm_of_absolute_integral]: the L1 norm of
    Federer 2.4.12 is the integral of the absolute value, the
    case p = 1 of the norm in (7.15). *)
Local Lemma lone_norm_of_absolute_integral (Z : choiceType)
    (rho : set Z -> \bar R) (hr : is_measure rho) (f : Z -> R) a :
  Meas rho f -> Int rho (fun z => `|f z|) a ->
  total_scalar_lp rho 1%:E f /\ finite_total_scalar_lp_norm rho 1%:E f = a.
Proof.
move=> hf ha.
have ha0 := nonnegative_integral_value hr (fun z => normr_ge0 (f z)) ha.
have e : (fun z => real_power `|f z| 1) = (fun z => `|f z|).
  by apply: funext=> z; rewrite real_power_one_exponent.
have [hL hN] := @gt_scalar_lp_of_power R Z rho hr 1 f a (lexx 1) ha0 hf
  (eq_ind_r (fun g => Int rho g a) ha e).
by rewrite hN invr1 real_power_one_exponent.
Qed.

(** Source for [gt_7_15_probability_kernel_contraction_lone]: the
    estimate (7.15), p. 148, for p = 1. The pointwise bound
    |u(x)| <= b(x) is the triangle inequality for the integral, and
    b has the integral of |f| by Fubini. *)
Theorem gt_7_15_probability_kernel_contraction_lone (K : X -> Y -> R)
    (f : Y -> R) (u b : X -> R) a :
  measure_countably_measurable mu setT ->
  measure_countably_measurable nu setT ->
  (forall x y, 0 <= K x y) ->
  is_measure_measurable_function pi
    (real_total_integrand (fun z : X*Y => K z.1 z.2*`|f z.2|)) ->
  Meas nu f -> Meas mu u ->
  (forall x, is_measure_measurable_function nu
    (real_total_integrand (fun y => K x y*f y))) ->
  (forall y, Int mu (fun x => K x y) 1) ->
  (forall x, Int nu (fun y => K x y*`|f y|) (b x)) ->
  (forall x, Int nu (fun y => K x y*f y) (u x)) ->
  Int nu (fun y => `|f y|) a -> L mu u /\ L nu f /\ N mu u <= N nu f.
Proof.
move=> hMu hNu hK hP hf hu hKf hMassX hb hU hA.
have hDom x : `| `|u x| | <= b x.
  have hle y : `|K x y*f y| <= K x y*`|f y|.
    by rewrite normrM (ger0_norm (hK x y)).
  have [d [hd hD]] := @real_total_dominated_integral R Y nu hn _ _ _
    (hKf x) (hb x) hle.
  by rewrite normr_id -(EFin_inj (measure_integral_unique hd (hU x))).
have hbMass := @gt_7_15_fubini_probability_kernel R X Y mu nu hm hn K
  (fun y => `|f y|) b a hMu hNu hK (fun y => normr_ge0 (f y)) hP hMassX hb hA.
have hUabs : is_measure_measurable_function mu
    (real_total_integrand (fun x => `|u x|)).
  have hPow := @measurable_norm_positive_power R X R^o (fun z : R^o => `|z|)
    (@scalar_absolute_value_norm R) mu hm 1 (total_scalar_function u)
    ltr01 hu.
  apply: (@measurable_function_graph_equivalent R X _ mu _ _ _ hPow)=> x z.
  rewrite real_total_integrand_graph.
  split.
  - move=> [w [hw hz]]; change (u x = w) in hw.
    by rewrite -hz -hw real_power_one_exponent.
  move=> hz; exists (u x); split=> //.
  by rewrite real_power_one_exponent ?normr_ge0 // -hz.
have [c [hc hC]] := @real_total_dominated_integral R X mu hm _ _ _
  hUabs hbMass hDom.
have [hLU hNU] := lone_norm_of_absolute_integral hm hu hc.
have [hLF hNF] := lone_norm_of_absolute_integral hn hf hA.
split=> //; split=> //.
by rewrite hNU hNF; exact: le_trans (ler_norm c) hC.
Qed.
End KernelContractionLone.

Section LebesgueContractionLone.
Variables (R : realType) (n : nat).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation T := (inner_metric_space hX).
Local Notation E := (real_norm_metric_space GX).
Local Notation M := (real_line_metric R).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation S := (real_norm_metric_space GS).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation TT := [the topologicalType of (T*T)%type].
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Local Notation pi := (product_measure hm hm).
Local Notation Int f a :=
  (is_measure_integral Leb (real_total_integrand f) a%:E).
Local Notation L := (total_scalar_lp Leb 1%:E).
Local Notation N := (finite_total_scalar_lp_norm Leb 1%:E).

(** Source for [gt_7_15_euclidean_convolution_contraction_lone]: the
    estimate (7.15), p. 148, for p = 1 and Borel data, with the
    translated kernel of the convolution (7.13). *)
Theorem gt_7_15_euclidean_convolution_contraction_lone (a C : R)
    (phi : E -> M) (f g : T -> M) :
  continuous phi -> (forall z, 0 <= phi z <= C) ->
  Int (fun z : T => phi z) 1 ->
  is_borel_function f -> is_borel_function g ->
  Int (fun y : T => `|f y|) a ->
  (forall x, Int (fun y : T => phi (x-y)*f y) (g x)) ->
  L g /\ L f /\ N g <= N f.
Proof.
move=> hPhi hPhiB hPhiI hf hg hfI hConv.
pose K (x y : T) := phi (x-y).
pose F (y : T) := (`|f y| : M).
have hReg := @euclidean_lebesgue_borel_regular R n.
have hMeas (u : T -> M) : is_borel_function u ->
    is_measure_measurable_function Leb (real_total_integrand u).
  exact: (@gt_7_14_borel_integrand R T Leb hm hReg u).
have hM (u : T -> M) : is_borel_function u ->
    is_measure_measurable_function Leb (total_scalar_function u).
  move=> hu.
  exact: (@real_integrand_measurable_scalar_norm R T Leb hm u (hMeas u hu)).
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
    (@real_norm_metric_subtract_continuous R _ NX GX (z.1,z.2))
    (hPhi (z.1-z.2)))).
have hSect x : is_borel_function (fun y : T => (K x y : M)).
  apply: (@borel_function_composition T TT M (fun y : T => ((x : T),y))
    _ _ hKer).
  apply: continuous_borel_function.
  apply: (@topological_pair_continuous T T T (fun _ => x) id).
    exact: cst_continuous.
  by move=> y; exact: cvg_id.
have hAbs : continuous (fun z : M => (`|z| : M)).
  apply: (@metric_fixed_lipschitz_continuous R M M _ 1 ler01)=> x y.
  rewrite !real_line_metric_distanceE mul1r.
  exact (@real_norm_change_bound R R^o (fun z : R^o => `|z|) GS x y).
have hF : is_borel_function F.
  exact: borel_function_composition hf (continuous_borel_function hAbs).
have [Open hOpen] := euclidean_countable_open_base R n.
have hPi := @product_measure_borel_regular R T T Leb Leb hm hm Open Open
  hOpen hOpen hReg hReg.
have hProduct : is_measure_measurable_function pi
    (real_total_integrand (fun z : T*T => K z.1 z.2*F z.2)).
  apply: (@gt_7_14_borel_integrand R TT pi (product_measure_is_measure hm hm)
    hPi).
  apply: borel_finite_real_product hKer _.
  exact: borel_function_composition
    (continuous_borel_function (@second_projection_continuous T T)) hF.
have hXmass y : Int (fun x : T => K x y) 1.
  have hInj : injective (@euclidean_translation R n (-y)).
    move=> x z h.
    have he := congr1 (fun t : T => y+t) h.
    by rewrite /euclidean_translation !addrA addrN !add0r in he.
  have hInv := @invariant_real_total_integral R T Leb hm
    (@euclidean_translation R n (-y)) (fun z : T => phi z) 1
    hInj (@euclidean_lebesgue_translation_pushforward R n (-y)) hPhiI.
  have e : (fun x : T => phi (euclidean_translation (-y) x)) =
      (fun x : T => K x y).
    by apply: funext=> x; rewrite /K /euclidean_translation addrC.
  by rewrite e in hInv.
have hMoment x : exists b, Int (fun y : T => K x y*F y) b.
  have hi := @real_total_integral_scale R T Leb hm F a C hfI.
  have hB := @borel_finite_real_product R T _ _ (hSect x) hF.
  have hDom y : `|K x y*F y| <= C*F y.
    have hF0 : 0 <= F y := normr_ge0 _.
    rewrite (ger0_norm (mulr_ge0 (hK0 x y) hF0)).
    have hb : K x y <= C := (andP (hPhiB (x-y))).2.
    exact (@ler_wpM2r R (F y) hF0 (K x y) C hb).
  have [b [hb _]] := @real_total_dominated_integral R T Leb hm _ _ _
    (hMeas _ hB) hi hDom.
  by exists b.
have [b hb] := choice hMoment.
have hCt := @euclidean_lebesgue_countably_measurable R n.
have [hG [hFL hle]] := @gt_7_15_probability_kernel_contraction_lone R T T
  Leb Leb hm hm K f g b a hCt hCt hK0 hProduct (hM f hf) (hM g hg)
  (fun x => hMeas _ (borel_finite_real_product (hSect x) hf))
  hXmass hb hConv hfI.
by [].
Qed.

(** Source for [gt_7_15_euclidean_convolution_lone]: the estimate
    (7.15), p. 148, for p = 1 and the actual convolution (7.13) of
    an integrable function. A Borel representative of the input
    leaves every section integral unchanged. *)
Theorem gt_7_15_euclidean_convolution_lone (C : R) (phi : E -> M)
    (f g : T -> M) :
  continuous phi -> (forall z, 0 <= phi z <= C) ->
  Int (fun z : T => phi z) 1 ->
  L f -> is_borel_function g ->
  (forall x, Int (fun y : T => phi (x-y)*f y) (g x)) ->
  L g /\ N g <= N f.
Proof.
move=> hPhi hPhiB hPhiI hf hg hConv.
have [D [hD hDense]] := @scalar_norm_separable R.
have [F [hFB hEq]] := @lusin_borel_version_metric R T S Leb hm
  (@euclidean_lebesgue_borel_regular R n) D (total_scalar_function f) 0
  hD hDense hf.2.1 (@euclidean_lebesgue_countably_measurable R n).
have hF := @measure_lp_function_almost_equal R T R^o NS GS Leb hm 1
  (total_scalar_function f) (total_scalar_function F)
  ((@total_scalar_lp_finite_equivalence R T Leb hm 1 f).1 hf) hEq.
have hLF := (@total_scalar_lp_finite_equivalence R T Leb hm 1 F).2 hF.
have hFEq : measure_almost_everywhere Leb [set x : T | f x = F x].
  apply: (@measure_almost_everywhere_mono R T Leb hm _ _ _ hEq).
  by move=> x [z [hfz hFz]]; exact: eq_trans hfz (esym hFz).
have hB : is_borel_function (fun x : T => (F x : M)).
  exact: borel_function_composition hFB
    (continuous_borel_function (@scalar_norm_to_line_continuous R)).
have hFI := @total_scalar_lone_absolute_integral R T Leb hm F hLF.
have hConvF x : Int (fun y : T => phi (x-y)*F y) (g x).
  apply: (@measure_integral_almost_equal R T Leb hm _ _ _ (hConv x)).
  apply: (@measure_almost_everywhere_mono R T Leb hm _ _ _ hFEq)=> y hy.
  exists (phi (x-y)*f y)%:E; rewrite !real_total_integrand_graph.
  split; first by [].
  have e : f y = F y := hy.
  by rewrite e.
have [hG [_ hGnorm]] := @gt_7_15_euclidean_convolution_contraction_lone
  (N F) C phi F g hPhi hPhiB hPhiI hB hg hFI hConvF.
split=> //.
have he := @total_scalar_lp_norm_almost_equal R T Leb hm 1%:E f F hf hLF
  hFEq.
by rewrite /finite_total_scalar_lp_norm he.
Qed.
End LebesgueContractionLone.
