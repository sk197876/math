(** Federer (1969), 2.4.9, p. 85, and 2.4.12, p. 87, as used in 5.2.11,
    p. 548: differentiation under the integral sign for Banach-valued
    integrals with dominated difference quotients. Suppose
      F(y) = int Psi(y, w) d mu w
    for y on the segment {y0 + t e_i : |t| < r}, D is mu summable with
    integral d, and for mu almost all w the partial derivative
    D_i [y |-> Psi(y, w)](y0) equals D(w) and
      |t^(-1) (Psi(y0 + t e_i, w) - Psi(y0, w)) - D(w)| <= g(w)
    for 0 < |t| < r, where g is mu summable. Then D_i F(y0) = d. The
    proof applies Lebesgue's dominated convergence theorem 2.4.9 to the
    norms of the errors along an arbitrary sequence t_n -> 0, and the
    estimate |int f| <= int |f| of 2.4.12. In contrast to the continuous
    case of 5.2.9 ([parametric_integral_partial]), no continuity of the
    integrand is needed and exceptional null sets are allowed; this is
    the form required by the logarithmic kernel of 5.2.11 for even m. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import GrassmannAbbreviations FiniteCoordinates
  RealNormUP NormMetric NormedCurveDerivativeUP NormPartialDerivative
  PartialFunctionUP PartialFunctionBasic MeasureUP MeasureAlmostUP
  MeasureAlmostBasic MeasurableFunctionUP MeasureIntegralUP
  MeasureIntegralUniqueness SummableRealFunctionUP SummableRealArithmetic
  MeasureVectorIntegralUP TotalVectorIntegralArithmetic
  TotalVectorIntegralEstimate TotalVectorNormIntegrability
  ExtendedRealOrderLimit RealErrorOrderLimit PartialExtendedOrderLoci
  PartialAbsolutePartsGraph PartialDominatedConvergence
  MeasureBoundedConvergence.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section DominatedParametricPartial.
Variable R : realType.
Variable X : choiceType.
Variable mu : set X -> \bar R.
Hypothesis hm : is_measure mu.
Variable V : lmodType R.
Variable NV : V -> R.
Hypothesis hNV : is_real_norm NV.
Local Notation Vm := (real_norm_metric_space hNV).
Variable q : nat.
Local Notation Y := (R_n R q).
Local Notation e := (@coordinate_basis R q).
Local Notation vtot f := (partial_function_total (fun w => (f w : Vm))).

(** Source for [shrinking_sequence_bound]: Federer 2.4.9, p. 85, the
    sequence t_n with |t_n| < 1/(n+1) tends to 0. *)
Lemma shrinking_sequence_bound (t : nat -> R) (d : R) :
  (forall n, `|t n| < n.+1%:R^-1) -> 0 < d ->
  exists N, forall n, (N <= n)%N -> `|t n| < d.
Proof.
move=> ht hd; have [N hN] := ltr_add_invr hd; rewrite add0r in hN.
exists N=> n hn; apply: lt_trans (ht n) _; apply: le_lt_trans _ hN.
by rewrite lef_pV2 ?posrE ?ltr0n // ler_nat ltnS.
Qed.

(** Source for [dominated_parametric_partial]: Federer 2.4.9, p. 85,
    and 2.4.12, p. 87, differentiation under the integral sign with a
    summable majorant g of the error of the difference quotients, as
    used in 5.2.11, p. 548. *)
Theorem dominated_parametric_partial (Psi : Y -> X -> V) (F : Y -> V)
    (D : X -> V) (d : V) (g : X -> R) (y0 : Y) (i : 'I_q) (r : R) :
  0 < r ->
  (forall t, `|t| < r -> is_measure_vector_integral mu
     (vtot (Psi (y0 + t *: e i))) (F (y0 + t *: e i))) ->
  is_measure_vector_integral mu (vtot D) d ->
  summable_real_functions mu g ->
  measure_almost_everywhere mu [set w |
    (forall t, 0 < `|t| < r ->
      NV (t^-1 *: (Psi (y0 + t *: e i) w - Psi y0 w) - D w) <= g w) /\
    has_norm_partial_derivative NV (fun y => Psi y w) y0 i (D w)] ->
  has_norm_partial_derivative NV F y0 i d.
Proof.
move=> hr hI hD [a hg] hAE.
have hy0 : y0 + 0 *: e i = y0 by rewrite scale0r addr0.
have hI0 : is_measure_vector_integral mu (vtot (Psi y0)) (F y0).
  by have := hI 0; rewrite normr0 hy0; apply.
pose Q t w := t^-1 *: (Psi (y0 + t *: e i) w - Psi y0 w) - D w.
have hQ t : `|t| < r -> is_measure_vector_integral mu (vtot (Q t))
    (t^-1 *: (F (y0 + t *: e i) - F y0) - d).
  move=> ht.
  have h1 := @total_vector_integral_subtract R X V NV hNV mu hm
    (Psi (y0 + t *: e i)) (Psi y0) _ _ (hI t ht) hI0.
  have h2 := @total_vector_integral_scale R X V NV hNV mu hm _ _ t^-1 h1.
  exact: (@total_vector_integral_subtract R X V NV hNV mu hm _ D _ _ h2 hD).
move=> eps heps; apply: contrapT=> hnot.
have hseq n : exists t, (0 < `|t| < Num.min r n.+1%:R^-1) /\
    eps <= NV (t^-1 *: (F (y0 + t *: e i) - F y0) - d).
  apply: contrapT=> hn; apply: hnot.
  exists (Num.min r n.+1%:R^-1); split.
    by rewrite lt_min hr invr_gt0 ltr0n.
  move=> t ht; rewrite ltNge; apply/negP=> hle; apply: hn.
  by exists t.
pose t n := projT1 (cid (hseq n)).
have ht n : (0 < `|t n| < Num.min r n.+1%:R^-1) /\
    eps <= NV ((t n)^-1 *: (F (y0 + t n *: e i) - F y0) - d).
  exact: (projT2 (cid (hseq n))).
have htr n : 0 < `|t n| < r.
  have [/andP [h0 h1] _] := ht n; rewrite h0 /=.
  by move: h1; rewrite lt_min=> /andP [].
have htn n : `|t n| < n.+1%:R^-1.
  have [/andP [_ h1] _] := ht n.
  by move: h1; rewrite lt_min=> /andP [].
have hQn n := hQ (t n) (andP (htr n)).2.
pose f n w := NV (Q (t n) w).
have hfM n : is_measure_measurable_function mu (real_total_integrand (f n)).
  exact: (@total_vector_norm_integrand_measurable R X V NV hNV mu hm
    (Q (t n)) (hQn n).1.2.1.1).
have hZero : is_measure_integral mu (real_total_integrand (fun _ : X => 0))
    0%:E.
  have hz := real_total_integral_scale hm 0 hg.
  rewrite mul0r in hz; move: hz.
  by congr (is_measure_integral _ (real_total_integrand _) _);
    apply: funext=> w; rewrite mul0r.
have hBound n : measure_almost_everywhere mu (partial_extended_le_locus
    (partial_extended_function_absolute_value (real_total_integrand (f n)))
    (real_total_integrand g)).
  apply: (measure_almost_everywhere_mono hm _ hAE)=> w [hw _].
  exists (`|f n w|)%:E, (g w)%:E; split.
    exists (f n w)%:E; split; first exact/real_total_integrand_graph.
    by rewrite abse_EFin.
  split; first exact/real_total_integrand_graph.
  rewrite lee_fin ger0_norm; first exact: hw (htr n).
  exact: real_seminorm_nonnegative hNV.1 _.
have hLimit : measure_almost_everywhere mu (partial_extended_convergence_locus
    (fun n => real_total_integrand (f n)) (real_total_integrand (fun _ => 0))).
  apply: (measure_almost_everywhere_mono hm _ hAE)=> w [_ hw].
  exists (fun n => (f n w)%:E), 0%:E; split.
    by move=> n; exact/real_total_integrand_graph.
  split; first exact/real_total_integrand_graph.
  apply: real_error_extended_order_limit=> c hc.
  have [d0 [hd0 hb]] := hw c hc.
  have [N hN] := shrinking_sequence_bound htn hd0.
  exists N=> n hn; rewrite subr0 ger0_norm; last first.
    exact: real_seminorm_nonnegative hNV.1 _.
  apply: hb; apply/andP; split; [exact: (andP (htr n)).1|exact: hN].
have [a' [e' [b [hai [hbi [_ [_ hal]]]]]]] :=
  @measure_bounded_convergence R X mu hm (fun n => real_total_integrand (f n))
    (real_total_integrand (fun _ => 0)) (real_total_integrand g)
    (ex_intro _ a hg) hfM hZero.1 hBound hLimit.
have hb0 : b = 0 by apply: EFin_inj; exact: measure_integral_unique hbi hZero.
rewrite hb0 in hal.
have [N hN] := extended_finite_order_limit_error hal heps.
have hle : NV ((t N)^-1 *: (F (y0 + t N *: e i) - F y0) - d) <= a' N.
  apply: (@total_vector_integral_dominated_norm R X V NV hNV mu hm _ _ _ _
    (hQn N) (hai N)).
  by move=> w.
have hlt : a' N < eps.
  have := hN N (leqnn N); rewrite subr0=> h.
  exact: le_lt_trans (ler_norm _) h.
by have := le_lt_trans (ht N).2 (le_lt_trans hle hlt); rewrite ltxx.
Qed.
End DominatedParametricPartial.
