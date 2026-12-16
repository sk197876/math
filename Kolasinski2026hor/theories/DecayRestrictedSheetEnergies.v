(** Kolasiński, Lemma 9.17, equation (dg:sheets). Restrict the
    canonical sheets over the test ball, construct their real
    square integrals, and compare the sum to varifold tilt. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp classical_sets
  functions reals ereal topology.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  InnerMetric InnerNorm InnerNormInequalities NormMetricScaleContinuity EuclideanHomOperator EuclideanHomCompositionBound EuclideanRectangularAdjoint
  EuclideanLebesgueDimensions EuclideanJacobianMeasurable EllipticSystemForms HausdorffMeasure
  CoveringFamilyUP LipschitzUP LipschitzBasic BorelFunctionUP RealMetricBackground MeasureUP MeasureBasic MeasureFiniteClosure
  MeasureSplit MeasureRestriction MeasureNonnegativeIntegral MeasureIntegralBounds MeasureIntegralUP
  RealTotalCharacteristicBounds SummableRealFunctionUP PartialFunctionUP PartialFunctionBasic MeasurableFunctionUP
  RestrictedFunctionMeasurability NonnegativeSum.
From Allard Require Import AllardGrassmann AllardVarifolds AllardSetVarifold AllardRectifiableVarifolds.
From Menne2012 Require Import ProjectionPairGeometry.
From MK2 Require Import Section8LemmaSetting DecayComparisonFrame DecaySheetRectifiability AreaIntegrand
  EnergyHessianMeasuredFields DecayOpenSheetCut DecayFiniteGradientEnergy DecaySheetEnergyFromTilt DecaySheetEnergySeries.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DecayRestrictedSheetEnergies.
Variables (R : realType) (m l : nat).
Local Notation n := (m+l)%N.
Local Notation E d := (R_n R d).
Local Notation IP d := (@euclidean_inner_productP R d).
Local Notation X d := (inner_metric_space (IP d)).
Local Notation H := (Hom (E m) (E l)).
Local Notation HP := (@euclidean_hom_inner_productP R m l).
Local Notation NH := (inner_norm HP).
Local Notation W0 := (inner_metric_space HP).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation LM := (@euclidean_lebesgue_is_measure R m).
Local Notation HK := (@hausdorff_measure R (X n) m).
Local Notation GA := (projection_grassmann R n m).
Local Notation GB := (grassmann_bundle R n m).
Local Notation J := [the countType of ((nat * nat * nat)%type : Type)].
Local Notation pi := (@grassmann_bundle_point R n m).
Local Notation onorm := (@euclidean_operator_norm R n n).
Local Notation slope := (@euclidean_operator_norm R m l).
Local Notation proj S := (set_val (S : GA) : Hom (E n) (E n)).
Variables (T : GA) (p : Hom (E n) (E m)) (q : Hom (E n) (E l)).
Local Notation j := (euclidean_rectangular_adjoint p).
Local Notation i := (euclidean_rectangular_adjoint q).
Variables (U : set (X m)) (D : J -> set (X m)) (u : J -> X m -> X l) (Du : J -> X m -> W0).
Variables (S : J -> X m -> GA) (P : X m -> GA) (Dv : X m -> W0).
Local Notation A a := (U `&` D a).
Local Notation w a := (fun x : X m => (j x+i (u a x):X n)).
Local Notation F a := (w a @` D a).
Local Notation C a := (w a @` A a).
Local Notation sheet a := (@set_varifold R n m (C a)).
Local Notation tilt := (fun z : GB => (onorm (proj z.2-proj (P (p z.1))))^+2).
Local Notation field K D := (is_measure_measurable_function (measure_restrict Leb K) (partial_function_total D)).
Variable V : set GB -> \bar R.
Variables (Lip M v : R).

Theorem mk2_9_17_restricted_sheet_energies :
  mk2_8_2_projections T p q -> open U -> measure_measurable Leb U -> (Leb U < +oo)%E ->
  (forall a, metric_set_bounded (D a) /\ measure_measurable Leb (D a) /\
    is_metric_lipschitz_bound setT (u a) Lip) ->
  (forall a x, D a x -> partial_function_graph (extended_euclidean_jacobian (w a)) x
    (@mk2_7_2_area_integrand R m l (Du a x))%:E) ->
  (forall a x, D a x -> partial_function_graph (@approximate_tangent_plane R n m (measure_restrict HK (F a)))
    (w a x) (S a x)) ->
  (forall a x z, D a x -> proj (S a x) z=z <-> range (j+hom_comp i (Du a x)) z) ->
  (forall x z, U x -> proj (P x) z=z <-> range (j+hom_comp i (Dv x)) z) ->
  (forall a x, D a x -> slope (Du a x) <= 1/2) -> (forall x, U x -> slope (Dv x) <= 1/2) ->
  (forall a, field (A a) (Du a)) -> field U Dv -> is_borel_function (tilt : GB -> real_line_metric R) ->
  (forall z, tilt z <= M) -> 0 <= M -> is_measure V -> (V setT < +oo)%E ->
  (forall K, (nonnegative_sum setT (fun a => sheet a K) <= V K)%E) ->
  is_measure_integral V (real_total_integrand tilt) v%:E ->
  exists (e : J -> R) (total : R),
    (forall a, 0 <= e a /\ is_elliptic_gradient_square (A a) (fun x => Du a x-Dv x) (e a)) /\
    nonnegative_sum setT (fun a => (e a)%:E)=total%:E /\ total <= 2 * m%:R*v.
Proof.
move=> frame open_U measured_U finite_U domains jacobian tangent fixed_S fixed_P
  slope_u slope_v measured_u measured_v borel capped M0 measure_V finite_V dominated integral_V.
have [_ [_ [_ [_ [pj [_ [pi0 _]]]]]]] := mk2_9_2_comparison_frame frame.
have projection a x : p (w a x)=x by rewrite (linD (hom_linear p)) pj pi0 addr0.
pose O := (fun z : X n => (p z : X m)) @^-1` U.
have p_cont : continuous (fun z : X n => (p z : X m)).
  apply: (@metric_fixed_lipschitz_continuous R (X n) (X m) _ 1 ler01).
  move=> x y; rewrite !inner_metric_distanceE mul1r -(linB (hom_linear p)).
  exact: (@menne_projection_contract R m l T p q (mk2_8_2_projections_menne frame) (x-y)).1.
have open_O : open O := (@continuousP (X n) (X m) _).1 p_cont U open_U.
have carrier a : C a=F a `&` O.
  apply/seteqP; split.
  - move=> z [x [Ux Dx] <-]; split; first by exists x.
    by change (U (p (w a x))); rewrite projection.
  move=> z [[x Dx <-] Oz]; exists x=> //; split=> //.
  by change (U (p (w a x))) in Oz; rewrite projection in Oz.
have rect a : @is_locally_rectifiable_set R n m (C a).
  rewrite carrier.
  exact: (@mk2_9_15_sheet_rectifiable_over R m l T p q (u a) (D a) U Lip frame
    (domains a).2.2 (domains a).1 (domains a).2.1 measured_U).
have measured_A a := @measure_measurable_intersection R (X m) Leb LM U (D a) measured_U (domains a).2.1.
have finite_A a : (Leb (A a) < +oo)%E.
  by apply: le_lt_trans _ finite_U; apply: (measure_mono LM)=> x [Ux _].
have measurable_Dv a : field (A a) Dv.
  have restricted := @measurable_function_for_restricted_measure R (X m) W0 (measure_restrict Leb U)
    (measure_restrict_is_measure LM U) (D a) _ measured_v.
  have equal : measure_restrict (measure_restrict Leb U) (D a)=measure_restrict Leb (A a).
    by apply: funext=> K; rewrite /measure_restrict setIA.
  by rewrite equal in restricted.
have hilbert_cap (Z : H) : slope Z <= 1/2 -> NH Z <= Num.sqrt (m%:R:R).
  move=> small; apply: le_trans (euclidean_hilbert_le_dimension_operator_norm Z) _.
  have one : slope Z <= 1 := le_trans small (ltW (ltac:(by rewrite ltr_pdivrMr ?ltr0n // mul1r ltr1n) : (1/2:R) < 1)).
  have cap := @ler_wpM2l R (Num.sqrt (m%:R:R)) (sqrtr_ge0 _) _ _ one.
  by rewrite mulr1 in cap.
have energies a : exists e, 0 <= e /\ is_elliptic_gradient_square (A a) (fun x => Du a x-Dv x) e.
  have diff := @mk2_6_16_measurable_hom_subtract R m l (X m) (measure_restrict Leb (A a))
    (measure_restrict_is_measure LM (A a)) (Du a) Dv (measured_u a) (measurable_Dv a).
  apply: (@mk2_9_17_finite_gradient_energy R m l (A a) _ (Num.sqrt m%:R+Num.sqrt m%:R)
    (measured_A a) (finite_A a) (addr_ge0 (sqrtr_ge0 _) (sqrtr_ge0 _)) diff).
  move=> x [Ux Dx]; apply: le_trans (inner_norm_triangle HP (Du a x) (-Dv x)) _.
  by rewrite inner_normN; exact: lerD (hilbert_cap _ (slope_u a x Dx)) (hilbert_cap _ (slope_v x Ux)).
have [e energy] := choice energies.
have measured_sheet a := varifold_measure (@set_varifold_is_varifold R n m (C a) (rect a)).
have finite_tilt a : exists b, is_measure_integral (sheet a) (real_total_integrand tilt) b%:E.
  have is_sheet := @set_varifold_is_varifold R n m (C a) (rect a).
  have measured := varifold_borel_measurable is_sheet borel.
  have [actual positive] := @nonnegative_measurable_function_integral R GB (sheet a) (measured_sheet a) _ measured
    (@real_total_nonnegative_almost R GB (sheet a) (measured_sheet a) tilt (fun _ => sqr_ge0 _)).
  have mass0 : (0 <= sheet a setT)%E := measure_nonnegative (measured_sheet a) _.
  have mass_fin : sheet a setT \is a fin_num.
    rewrite (ge0_fin_numE mass0); apply: le_lt_trans _ finite_V.
    exact: le_trans (@nonnegative_sum_term R J setT (fun h => sheet h setT) a Logic.I) (dominated _).
  have M1 : 0 < M+1 := lt_le_trans ltr01 (ltac:(by rewrite addrC lerDl) : 1 <= M+1).
  have M_le : M <= M+1 by rewrite lerDl ler01.
  have value_bound := @real_total_integral_supported_upper_bound R GB (sheet a) (measured_sheet a) setT _ _ (M+1)
    (measure_measurable_whole (measured_sheet a)) M1 actual (fun z _ => le_trans (capped z) M_le)
    (fun z outside => False_rect _ (outside I)).
  have value_fin : measure_lower_integral (sheet a) (real_total_integrand tilt) \is a fin_num.
    rewrite (ge0_fin_numE positive); apply: le_lt_trans value_bound _.
    by rewrite -(fineK mass_fin) -EFinM ltry.
  exists (fine (measure_lower_integral (sheet a) (real_total_integrand tilt))).
  by rewrite (fineK value_fin).
have [b tilt_values] := choice finite_tilt.
have sheet_bound a : 0 <= e a <= 2 * m%:R*b a.
  apply/andP; split; first exact: (energy a).1.
  apply: (@mk2_9_17_actual_sheet_energy_le_varifold_tilt R m l T p q (A a) (u a) (Du a) Dv (S a) P (e a) (b a)
    frame (metric_lipschitz_of_bound (mk2_9_15_sheet_chart_bound frame (domains a).2.2)) (measured_A a) (rect a)
    _ _ _ _ _ borel (energy a).2 (tilt_values a)).
  - by move=> x [_ Dx]; exact: jacobian a x Dx.
  - move=> x [Ux Dx]; rewrite carrier.
    have Ox : O (w a x) by change (U (p (w a x))); rewrite projection.
    exact: (mk2_9_17_open_sheet_cut_tangent (F a) (S a x) open_O Ox).2 (tangent a x Dx).
  - by move=> x z [_ Dx]; exact: fixed_S a x z Dx.
  - by move=> x z [Ux _]; exact: fixed_P x z Ux.
  by move=> x [Ux Dx]; split; [exact: slope_u a x Dx|exact: slope_v x Ux].
have [total [_ [sum_eq bound]]] := @mk2_9_17_sheet_energy_series_le_varifold_tilt R GB m V (fun a => sheet a) tilt e b v
  measure_V finite_V measured_sheet dominated (fun _ => sqr_ge0 _) tilt_values integral_V sheet_bound.
by exists e,total; split=> //; split.
Qed.

End DecayRestrictedSheetEnergies.
