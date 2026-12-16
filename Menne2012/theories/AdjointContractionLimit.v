(** Menne (2012), Lemma 7.8, p. 42.
    Centered contraction converges in L1 on the closure of compact
    Lipschitz fields, for both the adjoint and its scaled gradient. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP NormMetric EuclideanClosedBallGrowth
  NormMetricScaleContinuity EuclideanLebesgueDimensions MeasureUP
  MeasureIntegralUP MeasureIntegralGraphEquivalence SummableRealFunctionUP
  SummableRealArithmetic LatticeL1ApproximationLaws MeasureIntegralComparison RealTotalCharacteristicBounds
  MeasurableFunctionUP MeasurableNormedFunctionUP PartialFunctionBasic MeasurableTotalBasic BorelFunctionBasic
  VectorDaniellHypotheses SeparableTargetNormedMeasurability VectorLoneApproximation.
From Menne2012 Require Import AdjointContraction.
From Menne2012 Require Import AdjointContractionError.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ContractionLimit.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation Int f a := (is_measure_integral Leb (real_total_integrand f) a%:E).
Variables (V : lmodType R) (NV : V -> R).
Hypothesis GV : is_real_norm NV.
Local Notation T := (real_norm_metric_space GV).
Local Notation Meas f := (is_measure_measurable_function Leb (partial_function_total (f : X -> T))).
Variable a : X.
Local Notation pull s := (@menne_adjoint_contraction_source R m a s).
Local Notation fold s c f := (fun x => c *: f (pull s x)).

Definition menne_adjoint_compact_lipschitz_field (v : X -> V) :=
  Meas v /\ exists r L M : R,
    0 < r /\ 0 <= L /\ 0 <= M /\
    (forall x y, NV (v x-v y) <= L*NX (x-y)) /\
    (forall x, NV (v x) <= M) /\
    (forall x, r < NX (x-a) -> v x = 0).

Theorem menne_adjoint_contraction_lone_limit (f : X -> V) :
  is_separable_normed_space GV ->
  Meas f ->
  is_vector_lone_approximable NV Leb menne_adjoint_compact_lipschitz_field f ->
  forall e : R, 0 < e -> exists delta : R, 0 < delta /\
    forall s c : R, 1-delta < s <= 1 -> `|c-1| < delta ->
    exists d : R, Int (fun x => NV (c*:f (pull s x)-f x)) d /\ d < e.
Proof.
move=> [D [hCount hDense]] hf hApprox e he.
have hMeasNorm (g : X -> T) : Meas g ->
    is_measurable_normed_function Leb (partial_function_total g).
  exact: (@separable_target_measurable_normed R X V NV GV D Leb hLeb
    (partial_function_total g) hCount hDense).
have he8 : 0 < e/8 by rewrite divr_gt0 // ltr0n.
have [v [b [[hv [r [L [M [hr [hL [hM [hLip [hBound hOff]]]]]]]]] [hb hb8]]]] :=
  hApprox (e/8) he8.
pose vol := (@euclidean_closed_unit_volume R m)*r^+m.
pose C := (4*L*r+M)*vol.
have hVol : 0 <= vol :=
  mulr_ge0 (ltW (@euclidean_closed_unit_volume_laws R m).2) (exprn_ge0 _ (ltW hr)).
have hC : 0 <= C :=
  mulr_ge0 (addr_ge0 (mulr_ge0 (mulr_ge0 (@ler0n R 4) hL) (ltW hr)) hM) hVol.
have hC1 : 0 < C+1 by lra.
pose delta := Num.min (1/2) ((e/2)/(C+1)).
have hdPos : 0 < delta by rewrite /delta lt_min !divr_gt0 ?ltr0n ?ltr01.
exists delta; split=> // s c /andP [hsNear hs1] hcNear.
have hd2 : delta <= 1/2 by rewrite /delta ge_min lexx.
have hdE : delta <= (e/2)/(C+1) by rewrite /delta ge_min lexx orbT.
have hsHalf : 1/2 < s by nra.
have hs : 0 < s by nra.
have hsBit : 0 <= 1-s by rewrite subr_ge0.
have hsDiff : 0 <= s^-1-1 by rewrite subr_ge0 -div1r ler_pdivlMr // mul1r.
have hsInv : s^-1-1 <= 2*(1-s).
  rewrite -div1r lerBlDr ler_pdivrMr //.
  have hsHalfNonneg : 0 <= s-1/2 by rewrite subr_ge0; exact: ltW hsHalf.
  have h := mulr_ge0 hsBit hsHalfNonneg.
  nra.
have hc2 : `|c| <= 2.
  have ha := ler_normD (c-1) (1:R).
  rewrite subrK normr1 in ha.
  apply: le_trans ha _.
  have hc := le_trans (ltW hcNear) hd2.
  nra.
have hConMeas (g : X -> T) : Meas g -> Meas (fold s c g).
  move=> hg.
  have hPull := @menne_adjoint_contraction_measurable R m a s
    [the topologicalType of T] g hs hg.
  exact: (@measurable_total_borel_postcomposition R X T T Leb hLeb _
    (fun z : T => (c*:z : T)) hPull
    (continuous_borel_function (@real_norm_metric_scale_continuous R V NV GV c))).
have hb0 : 0 <= b.
  have h := @measure_integral_monotone R X Leb hLeb _ _ 0%:E b%:E
    (real_total_zero_integral hLeb) hb
    (@real_total_pointwise_order_almost R X Leb hLeb _ _
      (fun x => real_seminorm_nonnegative GV.1 (f x-v x))).
  by move: h; rewrite lee_fin.
have hCerr := @menne_adjoint_contraction_integral R m a s _ _ hs hb.
have hScaled := @real_total_integral_scale R X Leb hLeb _ _ `|c| hCerr.
have hApproxI : Int (fun x => NV (fold s c f x-fold s c v x)) (`|c|*(s^+m*b)).
  apply: (measure_integral_graph_equivalent _ hScaled)=> x z.
  by rewrite !real_total_integrand_graph -scalerBr (real_seminorm_scale GV.1).
have [dv [hDv hDvB]] := @menne_adjoint_contraction_lipschitz_lone R m V NV GV
  a s c r L M v (introT andP (conj hs hs1)) hr hL hM hLip hBound hOff.
have hPower : s^+m <= 1 := exprn_ile1 m (ltW hs) hs1.
have hSmallApprox : `|c|*(s^+m*b) <= 2*b.
  have hSb := ler_wpM2r hb0 hPower.
  rewrite mul1r in hSb.
  apply: le_trans (@ler_wpM2l R `|c| (normr_ge0 _) _ _ hSb) _.
  exact: (@ler_wpM2r R b hb0 _ _ hc2).
have hdvBound : dv < e/2.
  apply: le_lt_trans hDvB _.
  change ((`|c|*L*(s^-1-1)*r + `|c-1|*M)*vol < e/2).
  have hsDelta : 1-s < delta by lra.
  have hsSmall : s^-1-1 <= 2*delta :=
    le_trans hsInv (@ler_wpM2l R 2 (@ler0n R 2) _ _ (ltW hsDelta)).
  have hOneC := @ler_wpM2r R L hL _ _ hc2.
  have hOneS := @ler_wpM2r R (s^-1-1) hsDiff _ _ hOneC.
  have hOneD := @ler_wpM2l R (2*L) (mulr_ge0 (@ler0n R 2) hL) _ _ hsSmall.
  have hOne := @ler_wpM2r R r (ltW hr) _ _ (le_trans hOneS hOneD).
  have hTwo := @ler_wpM2r R M hM _ _ (ltW hcNear).
  have hTot := @ler_wpM2r R vol hVol _ _ (lerD hOne hTwo).
  apply: le_lt_trans hTot _.
  have hE := hdE.
  rewrite ler_pdivlMr // in hE.
  have hStrict : delta*C < e/2 by rewrite mulrDr mulr1 in hE; lra.
  have -> : (2*L*(2*delta)*r+delta*M)*vol = delta*C by rewrite /C; ring.
  exact: hStrict.
have hOpp : Int (fun x => NV (v x-f x)) b.
  apply: (measure_integral_graph_equivalent _ hb)=> x z.
  by rewrite !real_total_integrand_graph (real_seminorm_subtract GV.1).
have [d1 [hd1 hd1B]] := @vector_norm_error_transfer_integral R X V NV GV Leb hLeb
  (fold s c f) (fold s c v) v _ _ (hMeasNorm _ (hConMeas _ hf)) (hMeasNorm _ hv)
  hApproxI hDv.
have [d2 [hd2' hd2B]] := @vector_norm_error_transfer_integral R X V NV GV Leb hLeb
  (fold s c f) v f _ _ (hMeasNorm _ (hConMeas _ hf)) (hMeasNorm _ hf)
  hd1 hOpp.
exists d2; split=> //.
lra.
Qed.
End ContractionLimit.
