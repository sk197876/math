(** Kolasiński (2026), "Regularity for H-systems of bounded distortion",
    3.1 (mr:stress) and 3.4 (mr:push:measure): the standing hypotheses of
    section 3 imply the record [hsys_push_hypotheses] of
    HsysPushSetting.v. If u is a weak solution in the sense of 2.4, then
    u ∈ W^{1,n}(U, R^{n+1}); hence the entries D_i u_j of Du lie in
    L^n(U(0, ρ)) for 0 < ρ <= 1 (Gilbarg and Trudinger, Lemma 7.2), and
    |Du|^n <= (n (n+1))^{n/2} Σ_{i,j} |D_i u_j|^n (Federer 1.7.9) is
    L^n ⌞ U(0, ρ) summable (Federer 2.4.9, 2.4.12). *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormMetricContinuity
  RealMetricBackground GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerNorm InnerProductUP HilbertFormCompactness
  InnerMetric HomInner EuclideanHomInnerCharts EuclideanStiefelInnerSplitting
  OrthonormalFamilies EuclideanLebesgueDimensions ExtendedRealOrderTopology
  PartialFunctionUP PartialFunctionBasic PartialExtendedOrderLoci
  PartialAbsolutePartsGraph PartialNormPower MeasureUP MeasureBasic
  MeasureAlmostUP MeasureAlmostBasic MeasureRestriction MeasurableFunctionUP
  MeasureStepIntegralIdentification MeasureIntegralUP
  MeasureIntegralGraphEquivalence MeasureAbsoluteSummability
  MeasureLpPowerIntegral SummableRealFunctionUP SummableRealArithmetic
  TotalScalarLpUP TotalScalarLpFiniteSeminorm RealPower
  RealPowerNaturalHausdorff BorelRegularMeasureUP TopologicalBorel
  BorelFunctionUP BorelFunctionBasic BVCurveMeasurable.
From GT2001 Require Import SobolevVectorMaps MollificationLpRestriction.
From DPGPR Require Import DgprMainMeasure.
From Kolasinski2026 Require Import HsysNotation HsysNotationFacts
  HsysHadamard HsysWeakSolution HsysPushSetting.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SummableSums.
Variables (R : realType) (T : choiceType).
Variable mu : set T -> \bar R.
Hypothesis hm : is_measure mu.

(** Source for [hsys_summable_sum]: Federer 2.5.1, p. 91: a finite sum
    of μ summable functions is μ summable. *)
Lemma hsys_summable_sum (I : Type) (r : seq I) (g : I -> T -> R) :
  summable_real_functions mu (fun _ => 0) ->
  (forall i, summable_real_functions mu (g i)) ->
  summable_real_functions mu (fun x => \sum_(i <- r) g i x).
Proof.
move=> h0 hg; elim: r => [|i r ih].
  by under eq_fun do rewrite big_nil.
under eq_fun do rewrite big_cons.
by have := summable_real_add hm (hg i) ih.
Qed.

(** Source for [hsys_measurable_power]: Federer 2.3.2(9), p. 74: the
    powers f^k, k >= 1, of a μ measurable real function f are μ
    measurable. *)
Lemma hsys_measurable_power (f : T -> R) (k : nat) :
  is_measure_measurable_function mu (real_total_integrand f) ->
  is_measure_measurable_function mu (real_total_integrand (fun x => f x ^+ k.+1)).
Proof.
move=> hf; elim: k => [|k ih].
  by under eq_fun do rewrite expr1.
under eq_fun do rewrite exprSr.
by have := dgpr_real_total_multiply_measurable hm ih hf.
Qed.

End SummableSums.

Section PushSummable.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R n.+1).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation hZ := (@euclidean_inner_productP R n.+1).
Local Notation heX := (@coordinate_basisP R n).
Local Notation ex := (@coordinate_basis R n).
Local Notation NZ := (inner_norm hZ).
Local Notation T := (inner_metric_space hX).
Local Notation TZ := (inner_metric_space hZ).
Local Notation HXZ := (real_norm_metric_space
  (inner_norm_real_norm (hom_inner_productP hX hZ heX))).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation dotX := (@euclidean_inner_product R n).

Hypothesis hn : (0 < n)%N.

(** Source for [hsys_hom_norm_entries]: Federer 1.7.9, p. 35:
    |A|^2 = Σ_{i,j} (A(e_i)_j)^2 for A ∈ Hom(R^n, R^{n+1}); hence
    |A|^n <= (n (n+1))^{n/2} Σ_{i,j} |A(e_i)_j|^n. *)
Lemma hsys_hom_norm_entries (A : Hom X Z) :
  hsys_hom_norm A ^+ n <=
    Num.sqrt (n * n.+1)%:R ^+ n * \sum_i \sum_j `|A (ex i) j| ^+ n.
Proof.
pose a (p : 'I_n * 'I_n.+1) := `|A (ex p.1) p.2|.
have [p0 _ hmax] := @arg_maxP _ _ _ (Ordinal hn, ord0) xpredT a isT.
set M := a p0.
have hM : 0 <= M by exact: normr_ge0.
have hsq : hsys_hom_norm A ^+ 2 <= (Num.sqrt (n * n.+1)%:R * M) ^+ 2.
  rewrite (hsys_hom_norm_sqr_orthonormal A heX
    (@euclidean_coordinate_orthonormal_family R n)).
  rewrite exprMn sqr_sqrtr ?ler0n // natrM -mulrA.
  have -> : (n%:R * (n.+1%:R * M ^+ 2) : R) = \sum_(i < n) \sum_(j < n.+1) M ^+ 2.
    by rewrite !big_const_ord !iter_addr !addr0 !mulr_natl.
  apply: ler_sum => i _; rewrite (inner_norm_sqr hZ) /euclidean_inner_product.
  apply: ler_sum => j _.
  rewrite -expr2 -real_normK ?num_real //.
  by apply: lerXn2r; rewrite ?nnegrE ?normr_ge0 //; exact: (hmax (i, j)).
have hle : hsys_hom_norm A <= Num.sqrt (n * n.+1)%:R * M.
  rewrite -(ler_pXn2r (isT : (0 < 2)%N)) ?nnegrE //.
    exact: hsys_hom_norm_ge0.
  by rewrite mulr_ge0 ?sqrtr_ge0.
apply: le_trans (lerXn2r _ _ _ hle) _.
- by rewrite nnegrE hsys_hom_norm_ge0.
- by rewrite nnegrE mulr_ge0 ?sqrtr_ge0.
rewrite exprMn; apply: ler_wpM2l; first by rewrite exprn_ge0 ?sqrtr_ge0.
rewrite (bigD1 p0.1) //= (bigD1 p0.2) //= -addrA.
by rewrite lerDl addr_ge0 ?sumr_ge0 // => *; rewrite ?sumr_ge0 // => *;
  rewrite exprn_ge0.
Qed.

Variables (h : R) (H : Z -> R) (u : X -> Z) (Du : X -> Hom X Z) (rho : R).
Hypothesis hW : hsys_weak_solution h H u Du.
Hypothesis hDu : is_borel_function (Du : T -> HXZ).
Hypothesis hrho : rho <= 1.
Local Notation mu1 := (measure_restrict Leb (hsys_ball 0 1)).
Local Notation lam := (measure_restrict Leb (hsys_ball 0 rho)).

Let hLm : is_measure Leb := euclidean_lebesgue_is_measure R n.
Let hlam : is_measure lam := measure_restrict_is_measure hLm _.
Let hmu1 : is_measure mu1 := measure_restrict_is_measure hLm _.

(** Source for [hsys_lam_restrict]: U(0, ρ) ⊆ U(0, 1) for ρ <= 1, hence
    (L^n ⌞ U(0, 1)) ⌞ U(0, ρ) = L^n ⌞ U(0, ρ) (Federer 2.1.2). *)
Lemma hsys_lam_restrict : measure_restrict mu1 (hsys_ball 0 rho) = lam.
Proof.
apply: funext => B; rewrite /measure_restrict setIA; congr Leb.
apply/seteqP; split=> x; first by case=> [[_ hx] hB].
move=> [hx hB]; split=> //; split=> //.
by apply: lt_le_trans hrho; exact: hx.
Qed.

(** Source for [hsys_partial_lp]: Kolasiński (2026), 2.4: the weak
    partial derivatives D_i u_j of u ∈ W^{1,n}(U, R^{n+1}) belong to
    L^n(U(0, ρ)) (Gilbarg and Trudinger, Lemma 7.2, p. 149). *)
Lemma hsys_partial_lp (i : 'I_n) (j : 'I_n.+1) :
  total_scalar_lp lam n%:R%:E (vector_weak_partial Du i j).
Proof.
have hS := (hW.2.1.2 j).2 i.
have hp : 1 <= (n%:R : R) by rewrite ler1n.
have hU : measure_measurable mu1 (hsys_ball 0 rho).
  apply: (borel_regular_borel_measurable hmu1 (hsys_lam_borel_regular n 1)).
  exact: hsys_ball_borel.
have := gt_7_2_restriction_lp_bound hmu1 hp hU hS.
by rewrite hsys_lam_restrict; case.
Qed.

(** Source for [hsys_partial_power_summable]: Federer 2.4.12, p. 86:
    |D_i u_j|^n is L^n ⌞ U(0, ρ) summable. *)
Lemma hsys_partial_power_summable (i : 'I_n) (j : 'I_n.+1) :
  summable_real_functions lam (fun x => `|vector_weak_partial Du i j x| ^+ n).
Proof.
have hf := hsys_partial_lp i j.
have hp : 1 <= (n%:R : R) by rewrite ler1n.
have hNorm := finite_total_scalar_lp_norm_exact hlam hf.
have hi := @measure_power_integral_from_finite_lp_norm R T R^o
  (fun z : R^o => `|z|) (@scalar_absolute_value_norm R) lam hlam n%:R
  (finite_total_scalar_lp_norm lam n%:R%:E (vector_weak_partial Du i j))
  (total_scalar_function (vector_weak_partial Du i j)) hp hf.2.1 (esym hNorm).
eexists; apply: (measure_integral_graph_equivalent _ hi) => x z.
rewrite real_total_integrand_graph /partial_norm_power /=; split.
  move=> [y [hy <-]]; change (vector_weak_partial Du i j x = y) in hy.
  by rewrite -hy real_power_natural_exponent.
move=> <-; exists (vector_weak_partial Du i j x); split => //.
by rewrite real_power_natural_exponent.
Qed.

(** Source for [hsys_push_density_measurable_weak]: |Du|^n is
    L^n ⌞ U(0, ρ) measurable, since Du is a Borel map and the norm is
    continuous (Federer 2.3.2, 2.2.3). *)
Lemma hsys_hom_norm_power_measurable :
  is_measure_measurable_function lam
    (real_total_integrand (fun x => hsys_hom_norm (Du x) ^+ n)).
Proof.
have hnorm : is_measure_measurable_function lam
    (real_total_integrand (fun x => hsys_hom_norm (Du x))).
  under eq_fun do rewrite hsys_hom_normE.
  apply: (measurable_partial_real_embedding hlam).
  apply: (borel_map_measure_measurable hlam (hsys_lam_borel_regular n rho)).
  have hc := @real_norm_metric_norm_continuous R _ _
    (inner_norm_real_norm (hom_inner_productP hX hZ heX)).
  have hb := borel_function_composition hDu (continuous_borel_function hc).
  exact: hb.
have hpow := hsys_measurable_power hlam n.-1 hnorm.
by rewrite prednK in hpow.
Qed.

(** Source for [hsys_push_density_summable]: Kolasiński (2026), 3.4:
    |Du|^n is L^n ⌞ U(0, ρ) summable for a weak solution u, by
    [hsys_hom_norm_entries] and Federer 2.4.9, p. 85. *)
Theorem hsys_push_density_summable :
  summable_real_functions lam (fun x => hsys_hom_norm (Du x) ^+ n).
Proof.
pose C : R := Num.sqrt (n * n.+1)%:R ^+ n.
pose g x := \sum_i \sum_j `|vector_weak_partial Du i j x| ^+ n.
have h0 : summable_real_functions lam (fun _ => 0).
  have -> : (fun _ => 0) = (fun x =>
      0 * `|vector_weak_partial Du (Ordinal hn) ord0 x| ^+ n).
    by apply: funext => x; rewrite mul0r.
  have hs := summable_real_scale hlam 0
    (hsys_partial_power_summable (Ordinal hn) ord0).
  exact: hs.
have hg : summable_real_functions lam g.
  apply: hsys_summable_sum => // i.
  apply: hsys_summable_sum => // j; exact: hsys_partial_power_summable.
have hCg : summable_real_functions lam (fun x => C * g x).
  have hs := summable_real_scale hlam C hg; exact: hs.
have [c hc] := hCg.
have hdom : measure_almost_everywhere lam (partial_extended_le_locus
    (partial_extended_function_absolute_value
      (real_total_integrand (fun x => hsys_hom_norm (Du x) ^+ n)))
    (real_total_integrand (fun x => C * g x))).
  apply: (measure_almost_everywhere_mono hlam _
    (measure_almost_everywhere_true hlam)) => x _.
  exists (`|hsys_hom_norm (Du x) ^+ n|)%:E, (C * g x)%:E; split.
    exists (hsys_hom_norm (Du x) ^+ n)%:E.
    by split; first exact/real_total_integrand_graph.
  split; first exact/real_total_integrand_graph.
  rewrite lee_fin ger0_norm ?exprn_ge0 ?hsys_hom_norm_ge0 //.
  exact: hsys_hom_norm_entries.
have [hs _] := measure_dominated_summable hlam hsys_hom_norm_power_measurable
  (ex_intro _ c hc) hdom.
exact: hs.
Qed.

End PushSummable.

Section PushHypotheses.
Variables (R : realType) (n : nat).
Local Notation X := (R_n R n).
Local Notation Z := (R_n R n.+1).
Local Notation hX := (@euclidean_inner_productP R n).
Local Notation hZ := (@euclidean_inner_productP R n.+1).
Local Notation heX := (@coordinate_basisP R n).
Local Notation T := (inner_metric_space hX).
Local Notation TZ := (inner_metric_space hZ).
Local Notation HXZ := (real_norm_metric_space
  (inner_norm_real_norm (hom_inner_productP hX hZ heX))).

(** Source for [hsys_push_hypotheses_of_weak_solution]: Kolasiński
    (2026), 3.1: if 0 < n, H and u are as in 2.4 (with h), and u and Du
    are Borel representatives of u and its weak derivative, then the
    standing hypotheses [hsys_push_hypotheses] of 3.3 and 3.4 hold for
    0 < ρ <= 1. *)
Theorem hsys_push_hypotheses_of_weak_solution (h : R) (H : Z -> R)
    (u : X -> Z) (Du : X -> Hom X Z) (rho : R) :
  (0 < n)%N -> hsys_weak_solution h H u Du ->
  is_borel_function (u : T -> TZ) -> is_borel_function (Du : T -> HXZ) ->
  rho <= 1 -> hsys_push_hypotheses u Du rho.
Proof.
move=> hn hW hu hDu hrho; split => //.
have hs := hsys_push_density_summable hn hW hDu hrho; exact: hs.
Qed.

End PushHypotheses.
