(** Giusti (2003), section 10.2, equations (10.29) and (10.31).
    Pass the compact minor identity to a gradient with flat zero trace
    by convergence of the signed pairing with the fixed square-integrable test. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanRankOneInner EuclideanRankOneOperatorPairing FiniteCoordinates CoordinateProjection EuclideanScalarCoordinateMaps
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext InnerNorm InnerMetric InnerProductUP
  HilbertFormCompactness RealMetricBackground RealNormUP NormMetric Hom
  NormDifferentialUP NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
  NormOpenDomainLaws NormDirectionalClassLoss CurrentMapDifferential
  EllipticSystemForms EllipticSymbolOperator EllipticTestExtension EllipticCompactMinor EllipticMixedDirectionals
  SmoothCompactSet MeasureUP MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral
  RestrictedIntegralIdentity RealSubsetIntegralGraph SummableRealFunctionUP
  MeasureIntegralGraphEquivalence MeasureIntegralUniqueness Bilinear
  HomCompositionDeterminant PartialFunctionUP PartialFunctionBasic MeasurableFunctionUP RadialHolderExtensionPolar
  ExtendedRealOrderLimit ExtendedIncreasingLimitSupremum RealErrorOrderLimit.
From Giusti2003 Require Import BoundaryHalfCube BoundaryHalfCubeCutoff BoundaryRoundPatchMeasure
  BoundarySquareRestriction DirichletVolumeLoadPassage.
From Giusti2003 Require Import BoundaryFlatMinorTestIdentity BoundaryMatchingTraceSubtraction.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryFlatMinorTraceLimit.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NS := (fun z : R^o => Num.norm z).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation E := (inner_metric_space hX).
Local Notation NT := (real_norm_metric_space GX).
Local Notation e := (@coordinate_basis R m).
Local Notation d := (@coordinate_basis R k).
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation cube := (@giusti_10_20_full_cube R n).
Local Notation half := [set x : E | 0 < @coordinate_head R n x].
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation I W g b := (is_measure_integral (measure_restrict Leb W) (real_total_integrand g) b%:E).
Local Notation C1 f D := (is_norm_class_one_field NX NS setT f D).
Local Notation D f := (@current_map_differential R m k setT f).
Local Notation coord := (@euclidean_scalar_coordinate_map R k).
Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation rank := (@euclidean_rank_one_hom R m k).

Local Notation NH := (inner_norm hH).
Local Notation HT := (inner_metric_space hH).
Local Notation mh W f := (is_measure_measurable_function (measure_restrict Leb W)
  (partial_function_total (f : E -> HT))).
Local Notation sq f := (fun x => (NH (f x))^+2).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation trace := (@giusti_10_32_flat_trace R n k).
Local Notation Lim z := (extended_order_limit (fun a => (z a)%:E) 0).
Local Notation field := (@giusti_10_29_flat_minor_field R n k).

Theorem giusti_10_29_flat_minor_trace_limit (psi : X -> R^o) (P : X -> Hom X R^o) r i j
    (u : X -> Y) (F : X -> H) b :
  0 < r -> C1 psi P -> norm_class GX GS setT psi 2%N ->
  (forall x, ~ (cube r) x -> P x=0) -> trace u F ->
  mh (Q r) (field P i j) -> I (Q r) (sq (field P i j)) b ->
  I (Q r) (fun x => dot (field P i j x) (F x)) 0.
Proof.
move=> hr hPsi hPsi2 hOff hTrace hM hI.
have [hUM _] := @giusti_10_7_half_cube_volume R n r hr.
have hSub : Q r `<=` half.
  rewrite -(@giusti_10_20_full_cube_half R n r hr).
  by move=> x [hx _].
move: hTrace=> [theta [p [q [a_j [b_j [_ [hF [hTheta [_ [hErr [_ hLim]]]]]]]]]]].
have [hF0 [d0 [hd _]]] := @giusti_10_3_square_moment_restrict R E H dot hH Leb hLeb half
  (Q r) hSub hUM F q hF.1 hF.2.
have hEach l := @giusti_10_3_square_moment_restrict R E H dot hH Leb hLeb half
  (Q r) hSub hUM (fun x => D (theta l) x-F x) (b_j l) (hErr l).1 (hErr l).2.
have [v hv] := choice (fun l => (hEach l).2).
have h0 l : 0 <= v l.
  have h := @total_integral_nonnegative R E (measure_restrict Leb (Q r)) _ _ (hm (Q r))
    (fun x => sqr_ge0 (NH (D (theta l) x-F x))) (hv l).1.
  by rewrite lee_fin in h.
have hLim0 : Lim v.
  apply: real_error_extended_order_limit=> epsilon he.
  have [l hl] := @extended_finite_order_limit_error R b_j 0 _ hLim he.
  exists l=> s hs.
  have h := hl s hs.
  rewrite subr0 in h.
  rewrite subr0 (ger0_norm (h0 s)).
  exact: le_lt_trans (le_trans (hv s).2 (ler_norm _)) h.
have hBasis := @hom_rank_one_baseP R X Y m k e (@coordinate_basisP R m) d (@coordinate_basisP R k).
have hSol := @giusti_10_62_volume_load_passage R E H dot hH _ _ hBasis (measure_restrict Leb (Q r))
  (hm (Q r)) (field P i j) F (fun l => D (theta l)) b d0 v (fun _ => 0) hM hF0 hI hd
  (fun l => conj (hEach l).1 (conj (h0 l) (hv l).1)) hLim0
  (fun l => @giusti_10_29_flat_minor_compact_test R n k psi P hPsi hPsi2 r hr hOff i j (theta l) (hTheta l)).
have [c [hc [_ hC]]] := hSol.
have hZero : Lim (fun _ => (0:R)).
  apply: real_error_extended_order_limit=> epsilon he.
  exists 0%N=> s _.
  by rewrite subrr normr0.
have e0 : c = 0 := EFin_inj (@extended_order_limit_unique R _ _ _ hC hZero).
by rewrite e0 in hc.
Qed.
End BoundaryFlatMinorTraceLimit.
