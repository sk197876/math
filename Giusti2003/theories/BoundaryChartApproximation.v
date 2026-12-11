(** Giusti (2003), §8.5, pp. 284–285, and Theorem 10.3, p. 352.
    Transport quadratic convergence of the fields and their
    gradients through the spherical boundary chart. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric EuclideanHomInnerCharts EuclideanHomCompositionBound
  EuclideanHomOperator HomSpaceTopology NormDifferentialUP FiniteCoordinates
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  AdmissibleDeformationRectifiableRestriction MeasureIntegralUP MeasureIntegralComparison
  SummableRealFunctionUP SummableRealArithmetic MeasureIntegralUniqueness MeasurableFunctionUP
  PartialFunctionBasic PartialExtendedOrderLoci ExtendedRealOrderTopology RealTotalCharacteristicBounds
  LatticeL1ApproximationLaws RadialHolderExtensionPolar
  ExtendedRealOrderLimit RealErrorOrderLimit RealScalarOrderLimits.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryChartRegularity
  BallBoundaryChartLipschitz BallBoundaryChartImage BallBoundaryChartCoefficient BoundaryChartEnergyIntegral.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Lemma giusti_8_5_spherical_differential_hilbert_norm (R : realType) n (r : R)
    (x : R_n R n.+1) (D : Hom (R_n R n.+1) (R_n R n.+1)) :
  0 < r -> @giusti_8_5_ball_chart_smaller_strip R n r x ->
  let NX := inner_norm (@euclidean_inner_productP R n.+1) in
  has_norm_differential NX NX (@giusti_8_5_ball_chart_strip R n r)
    (@giusti_8_5_ball_boundary_chart R n r) x D ->
  inner_norm (@euclidean_hom_inner_productP R n.+1 n.+1) D <= Num.sqrt (n.+1)%:R*3.
Proof.
move=> hr hx NX hD.
apply: le_trans (euclidean_hilbert_le_dimension_operator_norm D) _.
apply: ler_wpM2l; first exact: sqrtr_ge0.
rewrite /euclidean_operator_norm.
apply: hom_operator_norm_least; first by rewrite ler0n.
exact: (@giusti_8_5_spherical_differential_norm R n r hr x D hD hx).
Qed.

Section BoundaryChartApproximation.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation NXH := (inner_norm (@euclidean_hom_inner_productP R n.+1 n.+1)).
Local Notation NH := (inner_norm (@euclidean_hom_inner_productP R n.+1 k)).
Local Notation NY := (inner_norm (@euclidean_inner_productP R k)).
Local Notation E := (inner_metric_space (@euclidean_inner_productP R n.+1)).
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R n.+1).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).
Local Notation small := (@giusti_8_5_ball_chart_smaller_strip R n r).
Variable P : set E.
Hypothesis hP : P `<=` small.
Local Notation mu := (measure_restrict Leb P).
Local Notation hMu := (measure_restrict_is_measure hLeb P).
Local Notation nu := (measure_restrict Leb (chart @` P)).
Local Notation I gamma f a := (is_measure_integral gamma (real_total_integrand f) a%:E).
Local Notation L0 a := (extended_order_limit (fun j => (a j)%:E) 0).
Variable D : X -> Hom X X.
Variable K : R.
Hypotheses (hK : 0 <= K) (hD : forall x, P x -> NXH (D x) <= K).
Local Notation push F := (@giusti_8_5_chart_gradient R n k r D F).
Local Notation C := ((n.+1)%:R*K^+2).

Local Lemma giusti_8_5_chart_gradient_norm_square (F : X -> H) x :
  P x -> (NH (push F x))^+2 <= C*(NH (F (chart x)))^+2.
Proof.
move=> hx.
have hBound := @euclidean_composition_hilbert_bound R n.+1 n.+1 k (F (chart x)) (D x).
have hN : 0 <= NH (F (chart x)) := inner_norm_nonnegative _ _.
have hC : 0 <= Num.sqrt (n.+1)%:R := @sqrtr_ge0 R (n.+1)%:R.
have hUpper := ler_wpM2l hC (ler_wpM2l hN (hD hx)).
have h := le_trans hBound hUpper.
have hR : 0 <= Num.sqrt (n.+1)%:R*(NH (F (chart x))*K) by rewrite !mulr_ge0.
rewrite -(ler_sqr (inner_norm_nonnegative _ _) hR) in h.
have eR : (Num.sqrt (n.+1)%:R*(NH (F (chart x))*K))^+2 = C*(NH (F (chart x)))^+2.
  rewrite !exprMn sqr_sqrtr ?ler0n //; ring.
by rewrite eR in h.
Qed.

Theorem giusti_8_5_chart_gradient_square_moment (G : X -> H) b :
  I nu (fun x => (NH (G x))^+2) b ->
  is_measure_measurable_function mu (real_total_integrand (fun x => (NH (push G x))^+2)) ->
  exists q : R, I mu (fun x => (NH (push G x))^+2) q /\ 0 <= q <= C*b.
Proof.
move=> hb hMeas.
pose f x := (NH (push G x))^+2.
pose g x := (NH (G (chart x)))^+2.
have hg : I mu g b := (@giusti_8_5_ball_chart_change_of_variables R n r hr P
  (fun x => (NH (G x))^+2) b%:E hP).2 hb.
have hMajor : I mu (fun x => C*g x) (C*b) := real_total_integral_scale hMu C hg.
have hDom : measure_almost_everywhere mu
    (partial_extended_le_locus (real_total_integrand f) (real_total_integrand (fun x => C*g x))).
  apply: (@measure_almost_everywhere_mono R E mu hMu _ _ _
    (@measure_restrict_almost_everywhere_set R E Leb hLeb P))=> x hx.
  exists (f x)%:E, (C*g x)%:E; split; first by apply/real_total_integrand_graph.
  split; first by apply/real_total_integrand_graph.
  rewrite lee_fin /f /g.
  exact: (@giusti_8_5_chart_gradient_norm_square G x hx).
have [q [z [hq [hz hLe]]]] := @measurable_integral_comparison R E mu hMu _ _
  hMeas hMajor.1 hDom (or_introl (ex_intro _ _ (conj hMajor (ltry _)))).
rewrite (measure_integral_unique hz hMajor) in hLe.
have hQ0 := @total_integral_nonnegative R E mu f q hMu (fun x => sqr_ge0 _) hq.
have hf : q \is a fin_num by rewrite ge0_fin_numE //; exact: le_lt_trans hLe (ltry _).
exists (fine q); rewrite fineK //.
split; first exact: hq.
apply/andP; split; [by rewrite -lee_fin fineK | by rewrite -lee_fin fineK].
Qed.

Theorem giusti_8_5_chart_quadratic_approximation (u : X -> Y) (F : X -> H)
    (u_j : nat -> X -> Y) (F_j : nat -> X -> H) (a b : nat -> R) :
  (forall j, I nu (fun x => (NY (u_j j x-u x))^+2) (a j)) ->
  (forall j, I nu (fun x => (NH (F_j j x-F x))^+2) (b j)) ->
  (forall j, is_measure_measurable_function mu
    (real_total_integrand (fun x => (NH (push (F_j j) x-push F x))^+2))) ->
  L0 a -> L0 b ->
  (forall j, I mu (fun x => (NY (u_j j (chart x)-u (chart x)))^+2) (a j)) /\
  L0 a /\ exists d : nat -> R,
    (forall j, I mu (fun x => (NH (push (F_j j) x-push F x))^+2) (d j) /\ 0 <= d j <= C*b j) /\
    L0 d.
Proof.
move=> hU hF hMeas hA hB.
split.
- move=> j.
  exact ((@giusti_8_5_ball_chart_change_of_variables R n r hr P
    (fun x => (NY (u_j j x-u x))^+2) (a j)%:E hP).2 (hU j)).
split=> //.
have hEach j : exists q : R,
    I mu (fun x => (NH (push (F_j j) x-push F x))^+2) q /\ 0 <= q <= C*b j.
  have eQ : (fun x => push (F_j j) x-push F x) = push (fun y => F_j j y-F y).
    apply: funext=> x; apply: hom_ext=> v.
    by rewrite /giusti_8_5_chart_gradient -!scaleN1r !hom_addE !hom_scaleE !hom_compE !hom_addE !hom_scaleE.
  have e : (fun x => (NH (push (F_j j) x-push F x))^+2) =
      fun x => (NH (push (fun y => F_j j y-F y) x))^+2 by apply: funext=> x; rewrite -eQ.
  rewrite e; apply: giusti_8_5_chart_gradient_square_moment; first exact: hF j.
  by rewrite -e; exact: hMeas j.
have [d hd] := choice hEach.
exists d; split=> //.
have hError j : `|d j-0| <= C*b j by rewrite subr0 (ger0_norm (andP (hd j).2).1); exact: (andP (hd j).2).2.
apply: real_integral_error_comparison_limit hError _.
by move: (real_scalar_order_limit C hB); rewrite mulr0.
Qed.
End BoundaryChartApproximation.
