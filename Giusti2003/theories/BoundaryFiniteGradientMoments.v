(** Giusti (2003), section 10.2, Theorem 10.7, p. 357.
    The centred quadratic moment of the gradient is bounded by the
    uncentred one. The coordinate means are defined by the signed
    integrals on the actual finite measure. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerNorm InnerMetric Hom HomInnerCoordinates EuclideanStiefelInnerSplitting
  RealNormUP NormMetric RealMetricBackground MeasureUP MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralUniqueness MeasurableFunctionUP
  MeasurableTotalBasic BorelFunctionBasic PartialFunctionBasic EllipticFrozenProductMeasurable TotalScalarMeasurability
  TotalScalarLpUP SummableRealFunctionUP EllipticFiniteTestIntegrals VectorDaniellPairingMeasurability
  GradientKernelConvolution ScalarCountableEmbedding ClassOneWeakHarmonic.
From GT2001 Require Import SobolevLonePassage.
From Giusti2003 Require Import CampanatoMean BoundaryScalarPairingMoment.
From Giusti2003 Require Import BoundarySummedDerivativeLp.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryFiniteGradientMoments.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NH := (inner_norm hH).
Local Notation T := (inner_metric_space hH).
Local Notation e := (@coordinate_basis R m).
Local Notation RT := (real_line_metric R).
Local Notation ST := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Variable E : choiceType.
Variable mu : set E -> \bar R.
Hypothesis hm : is_measure mu.
Variable F : E -> H.
Local Notation f i j := (fun x : E => F x (e i) j).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).

Theorem giusti_10_7_finite_gradient_centred_moment mass b :
  0 < mass -> mu setT=mass%:E ->
  @is_measure_measurable_function R E T mu (partial_function_total (F : E -> T)) ->
  I (fun x => (NH (F x))^+2) b ->
  exists (vmean : 'I_m -> 'I_k -> R) b0,
    (forall i j, I (f i j) (vmean i j*mass)) /\
    I (fun x => \sum_i \sum_j (f i j x-vmean i j)^+2) b0 /\ b0 <= b.
Proof.
move=> hm0 hmE hF hb.
have hChoice i j : exists q : R*(R*R),
    I (f i j) q.1 /\ I (fun x => (f i j x)^+2) q.2.1 /\
    I (fun x => (f i j x-q.1/mass)^+2) q.2.2 /\ q.2.2 <= q.2.1.
  pose g := f i j.
  have hM : @is_measure_measurable_function R E ST mu (total_scalar_function g).
    apply: (@real_total_scalar_measurable R E mu hm).
    exact: (@measurable_total_borel_postcomposition R E T RT mu hm F _ hF
      (continuous_borel_function (@elliptic_hom_entry_continuous R m k i j))).
  have hDom x : (g x)^+2 <= (NH (F x))^+2.
    have h : `|g x|^+2 <= (NH (F x))^+2.
      rewrite (ler_sqr (normr_ge0 _) (inner_norm_nonnegative hH (F x))).
      exact: (@hom_entry_le_norm R m k (F x) i j).
    by rewrite -normrX (ger0_norm (sqr_ge0 (g x))) in h.
  have [hLp _] := @giusti_10_22_ltwo_of_dominating_moment R E mu hm g _ b hM hb hDom.
  have hp : (1:R) < 2 by change (is_true ((1%:R : R) < 2%:R)); rewrite ltr_nat.
  have [s [hs _]] := @gt_7_5_finite_mass_lone_bound R E mu hm 2 hp mass g (ltW hm0) hmE hLp.
  have hMR := @scalar_real_integrand_measurable R E mu hm g hM.
  have [a [ha _]] := @real_total_dominated_integral R E mu hm g (fun x => `|g x|) s hMR hs (fun _ => lexx _).
  have hMsq := @giusti_10_3_square_of_measurable R E mu hm g hM.
  have [b0 [hb0 _]] := @real_total_dominated_integral R E mu hm (fun x => (g x)^+2) _ b hMsq hb
    (fun x => ltac:(rewrite (ger0_norm (sqr_ge0 (g x))); exact: hDom x)).
  have [c0 [c1 [hc0 [hc1 _]]]] :=
    @giusti_2_4_square_mean_comparison R E mu hm mass a b0 g hm0 hmE ha hb0 0.
  have h1 : I (fun x => (g x)^+2) c1.
    by apply: (measure_integral_graph_equivalent _ hc1)=> x z; rewrite !real_total_integrand_graph subr0.
  have e0 := EFin_inj (measure_integral_unique h1 hb0).
  have hBound := (andP (@giusti_2_4_mean_minimises_square R E mu hm mass a b0 g hm0 hmE ha hb0 0 c0 c1 hc0 hc1)).2.
  exists (a,(b0,c0)); split=> //; split=> //; split=> //.
  by rewrite -e0.
have hChooseByRow i : exists q : 'I_k -> R*(R*R), forall j,
    I (f i j) (q j).1 /\ I (fun x => (f i j x)^+2) (q j).2.1 /\
    I (fun x => (f i j x-(q j).1/mass)^+2) (q j).2.2 /\ (q j).2.2 <= (q j).2.1.
  have [q hq] := choice (hChoice i).
  by exists q.
have [q hq] := choice hChooseByRow.
pose mean i j := (q i j).1/mass.
have hSq : I (fun x => \sum_i \sum_j (f i j x)^+2) (\sum_i \sum_j (q i j).2.1).
  apply: (@elliptic_finite_test_integrals_sum R E mu hm 'I_m)=> i.
  exact: (@elliptic_finite_test_integrals_sum R E mu hm 'I_k _ _ (fun j => (hq i j).2.1)).
have eSq : (fun x => (NH (F x))^+2)=(fun x => \sum_i \sum_j (f i j x)^+2).
  by apply: funext=> x; rewrite elliptic_hom_norm_square pair_bigA.
rewrite -eSq in hSq.
have eB := EFin_inj (measure_integral_unique hSq hb).
exists mean,(\sum_i \sum_j (q i j).2.2); split.
- move=> i j; by rewrite /mean divfK ?gt_eqF //; exact: (hq i j).1.
split.
- apply: (@elliptic_finite_test_integrals_sum R E mu hm 'I_m)=> i.
  exact: (@elliptic_finite_test_integrals_sum R E mu hm 'I_k _ _ (fun j => (hq i j).2.2.1)).
rewrite -eB; apply: ler_sum=> i _; apply: ler_sum=> j _.
exact: (hq i j).2.2.2.
Qed.
End BoundaryFiniteGradientMoments.
