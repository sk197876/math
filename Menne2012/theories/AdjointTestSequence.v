(** Menne (2012), Lemma 7.8, p. 42.
    Choose the compact tests with summable gradient errors and pass
    from their integral errors to pointwise convergence almost everywhere. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  EuclideanHomInnerCharts InnerNorm InnerMetric HilbertFormCompactness RealNormUP
  NormRegularity NormOpenDomainLaws CurrentMapDifferential
  CurrentMapDifferentialOpenRestriction EuclideanLebesgueDimensions
  MeasureUP MeasureRestriction MeasureAlmostUP MeasureAlmostBasic
  AdmissibleDeformationRectifiableRestriction MeasureIntegralUP MeasureIntegralComparison
  SummableRealFunctionUP LatticeL1ApproximationLaws RealTotalCharacteristicBounds
  NonnegativeSumUP NonnegativeSum NonnegativeSumSealed FiniteIntegralNonnegativeSeries
  GeometricErrorBudget NuDeformationIntegralGeometricUpperLimit
  ExtendedRealOrderLimit ExtendedRealOrderTopology RealErrorOrderLimit
  EllipticSystemForms.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section AdjointTestSequence.
Variables (R : realType) (m k : nat).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation Int f a := (is_measure_integral Leb (real_total_integrand f) a%:E).

Theorem menne_7_8_adjoint_test_sequence
    (a : X) (r M : R) (Du : X -> H) :
  let U := [set x : T | NX (x-a) < r] in
  0 <= M ->
  (forall e : R, 0 < e -> exists (theta : X -> Y) (d : R),
    is_elliptic_system_test U theta /\
    norm_class_all_orders GX GY setT theta /\
    Int (fun z => NH (@current_map_differential R m k setT theta z-Du z)) d /\
    d < e /\
    forall z, U z -> NH (@current_map_differential R m k U theta z) <= M+e) ->
  exists (eta : nat -> X -> Y) (B : nat -> R),
    (forall i, is_elliptic_system_test U (eta i)) /\
    (forall i, 0 <= B i <= M+1) /\
    (forall i x, U x -> NH (@current_map_differential R m k U (eta i) x) <= B i) /\
    extended_order_limit (fun i => (B i)%:E) M%:E /\
    measure_almost_everywhere (measure_restrict Leb U)
      [set x | extended_order_limit
        (fun i => (NH (@current_map_differential R m k U (eta i) x-Du x))%:E) 0].
Proof.
move=> U hM hApprox.
pose eps i := geometric_error_budget (1:R) i.
have hPos i : 0 < eps i := geometric_error_budget_positive i ltr01.
have hSum := @geometric_error_sum_bound R 1 ltr01.
have hSumFin : (nonnegative_sum setT (fun i => (eps i)%:E) < +oo)%E.
  exact: le_lt_trans hSum (ltry _).
have hEOne i : eps i <= 1.
  have hi := @nonnegative_sum_term R nat setT (fun i => (eps i)%:E) i I.
  have h := le_trans hi hSum.
  rewrite lee_fin in h.
  have hHalf : (1/2 : R) <= 1 by rewrite ler_pdivrMr ?ltr0n // mul1r ler1n.
  exact: le_trans h hHalf.
have hELim := @nu_deformation_geometric_summable_subsequence_zero R
  (fun i => (eps i)%:E) (fun i => i) (fun i => leqnn i)
  (fun i => ltW (hPos i)) hSumFin.
have hEach i := hApprox (eps i) (hPos i).
have [eta hEta] := choice hEach.
have [d hD] := choice hEta.
pose err i x := NH (@current_map_differential R m k setT (eta i) x-Du x).
have hNonneg i x : 0 <= err i x := inner_norm_nonnegative hH _.
have hInt i : Int (err i) (d i) := (hD i).2.2.1.
have hDSum : (nonnegative_sum setT (fun i => (d i)%:E) < +oo)%E.
  apply: le_lt_trans _ hSumFin.
  apply: nonnegative_sum_mono=> i _.
  rewrite lee_fin; exact: ltW (hD i).2.2.2.1.
have hAE := @finite_integral_nonnegative_series_almost R X Leb err d hLeb hNonneg hInt hDSum.
have hALim : measure_almost_everywhere Leb
    [set x | extended_order_limit (fun i => (err i x)%:E) 0].
  apply: (measure_almost_everywhere_mono hLeb _ hAE)=> x hx.
  have hErrNonneg i : (0 <= (err i x)%:E)%E by rewrite lee_fin; exact: hNonneg.
  exact: (@nu_deformation_geometric_summable_subsequence_zero R
    (fun i => (err i x)%:E) (fun i => i) (fun i => leqnn i) hErrNonneg hx).
pose B i := M+eps i.
exists eta,B; split; first by move=> i; exact: (hD i).1.
split.
- move=> i; apply/andP; split.
  + exact: addr_ge0 hM (ltW (hPos i)).
  by rewrite /B lerD2l.
split.
- move=> i x hx; exact: (hD i).2.2.2.2 x hx.
split.
- apply: real_error_extended_order_limit=> t ht.
  have htE : (0 < t%:E)%E by rewrite lte_fin.
  have [N hN] := hELim.2 _ htE.
  exists N=> i hi.
  have h := hN i hi.
  rewrite lte_fin in h.
  have eB : B i-M = eps i by rewrite /B (addrC M _) addrK.
  by rewrite eB (ger0_norm (ltW (hPos i))).
have hRest := @measure_restrict_almost_everywhere R T Leb hLeb U _ hALim.
have hOnly := @measure_restrict_almost_everywhere_set R T Leb hLeb U.
have hBoth := measure_almost_everywhere_and (measure_restrict_is_measure hLeb U) hOnly hRest.
apply: (measure_almost_everywhere_mono (measure_restrict_is_measure hLeb U) _ hBoth).
move=> x hx.
have hIn := hx.1.
have eD i : @current_map_differential R m k U (eta i) x =
    @current_map_differential R m k setT (eta i) x.
  exact: (@current_map_differential_open_restriction R m k U setT
    (@norm_open_ball_domain_interior R X NX GX a r) (fun _ _ => I) (eta i)
    (hD i).2.1 x hIn).
have e : (fun i => (NH (@current_map_differential R m k U (eta i) x-Du x))%:E) =
    (fun i => (err i x)%:E) by apply: funext=> i; rewrite eD.
change (extended_order_limit
  (fun i => (NH (@current_map_differential R m k U (eta i) x-Du x))%:E) 0).
by rewrite e; exact: hx.2.
Qed.
End AdjointTestSequence.
