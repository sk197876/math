(** Giusti (2003), section 10.2, equation (10.37).
    Extend the flat-boundary oscillation estimate to an arbitrary
    constant comparison by the normal-slope projection in (10.29). *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerNorm InnerProductUP
  HilbertFormCompactness RealNormUP NormDifferentialUP Hom CurrentMapDifferential
  EuclideanRankOneInner EllipticSystemForms EllipticTestExtension EllipticSymbolOperator SymmetricForms MeasureUP
  MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence SummableRealFunctionUP
  PartialFunctionBasic MeasurableFunctionUP TotalScalarLpUP TotalScalarLpClosure LatticeL1ApproximationLaws
  RealPower EuclideanBallVolume TopologicalBorel TotalScalarCutoff Bilinear
  ExtendedRealOrderLimit EuclideanCoordinateMetric FieldCoordinateFunctional
  EllipticLegendreSufficiency MeasureIntegralUniqueness EllipticIntegrationByParts RadialHolderExtensionPolar
  SummableRealArithmetic HomCompositionDeterminant FiniteNormMetricPolish
  ClassOneWeakHarmonic MeasureIntegralGraphEquivalence SymmetricOperatorNorm RadialHolderExtensionPolar.
From Giusti2003 Require Import BoundaryHalfCube BoundaryHalfCubeCutoff BoundaryRoundPatchMeasure
  BoundaryZeroExtendedField BoundaryScalarProjectionMoment BoundaryChartZeroTraceTest.
From Giusti2003 Require Import BoundaryTangentialDerivativeIteration BoundarySquareRestriction.
From Giusti2003 Require Import DirichletGradientAssembly.
From Giusti2003 Require Import BoundaryGradientComparisonSplit BoundaryMatchingTraceSubtraction
  BoundaryHalfCubeGradientDecay BoundaryHalfCubeGradientOscillation BoundaryNormalAffineTests
  BoundaryHessianDifferenceMoments BoundaryHessianCentredComparison.
Import Order.TTheory GRing.Theory Num.Theory.
From Giusti2003 Require Import BoundaryInhomogeneousGradientEstimates.
From Giusti2003 Require Import BoundaryFlatComparisonScale.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryGradientLoadGeneralComparison.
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
Local Notation NH := (inner_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation Qi s := (@giusti_10_7_half_cube_interior R n s).
Local Notation cube s := (@giusti_10_20_full_cube R n s).
Local Notation half := [set x : E | 0 < @coordinate_head R n x].
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation I W f a := (is_measure_integral (mu W) (real_total_integrand f) a%:E).
Local Notation M W T f := (is_measure_measurable_function (mu W) (partial_function_total (f : E -> T))).
Local Notation MY W f a := (M W YT f /\ I W (fun x => (NY (f x))^+2) a).
Local Notation MH W f a := (M W HT f /\ I W (fun x => (NH (f x))^+2) a).
Local Notation cut W := (@giusti_10_1_zero_field R E _ W).
Local Notation D f := (@current_map_differential R m k setT f).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Local Notation rank := (@euclidean_rank_one_hom R m k).
Local Notation dotY := (@euclidean_inner_product R k).
Variables (A : S_m H R^o 2) (c : R).
Hypotheses (hc : 0 < c) (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <= elliptic_form_value A (rank v w) (rank v w)).
Local Notation a := (elliptic_form_value A).


Local Notation dotH := (@euclidean_hom_inner_product R m k).
Local Notation e := (@coordinate_basis R m).
Local Notation data f Q0 g phi := (fun x => dotH (f x-Q0) (D phi x)+dotY (g x) (phi x)).
Local Notation Trace u F := (@giusti_10_32_flat_trace R n k u F).
Local Notation mass r := (r*(2*r)^+n).
Local Notation coord f i j := (fun x => f x (e i) j).


Local Notation GH := (inner_norm_real_norm hH).
Variable eta : R.
Local Notation TD s u F := (@giusti_10_5_homogeneous_trace_data R n k A
  (fun j => cube (eta^+j*s)) 0%N u F).


Variable M0 : R.
Hypotheses (hMC : 0 < M0) (hEta : 0 < eta) (hEta1 : eta < 1)
  (hA : (symmetric_operator_norm GH.1 (fun z : R^o => Num.norm z) A <= M0%:E)%E).
Local Notation sq F := (fun x => (NH (F x))^+2).
Local Notation err F L := (fun x : X => F x-L).
Local Notation grad := (@giusti_10_25_normal_affine_gradient R n k).
Local Notation build := (@giusti_10_61_assemble_gradient R m k).
Local Notation mean t F avg := (forall i j, I (Q t) (coord F i j) (avg i j*mass t)).

Theorem giusti_10_37_half_cube_inhomogeneous_gradient_general_comparison :
  exists C : R, 0 <= C /\ forall r t : R, 0 < r -> 0 < t -> t <= r ->
  forall (u g : X -> Y) (F f : X -> H) (Q0 : H) (L : H) b d0 f0 g0,
    Trace u F -> MH (Q r) F b -> I (Q r) (sq (err F L)) d0 ->
    MH (Q r) (err f Q0) f0 -> MY (Q r) g g0 ->
    (forall phi, is_elliptic_system_test (Q r) phi -> exists s : R,
      I half (fun x => a (F x) (D phi x)) s /\ I half (data f 0 g phi) s) ->
    exists avg d, mean t F avg /\ I (Q t) (sq (err F (build avg))) d /\
      d <= C*((t/r)^+m.+2*d0+f0+r^+2*g0).
Proof.
have [C [hC hOsc]] := @giusti_10_37_half_cube_inhomogeneous_gradient_oscillation R n k
  A c hc hRank eta M0 hMC hEta hEta1 hA.
have [K [hK hProject]] := @giusti_10_29_flat_trace_comparison R n k.
exists (C*(1+K)); split; first exact: mulr_ge0 hC (addr_ge0 ler01 hK).
move=> r t hr ht htr u g F f Q0 L b d0 f0 g0 hTrace hF hd0 hf hg hEq.
have hM0 := @giusti_10_39_shifted_column_measurable R E m k (mu (Q r)) (hm (Q r)) F L hF.1.
have [bd [hBd hB]] := @hProject r u F L d0 hr hTrace hM0 hd0.
have [avg [v [hMean [hV hCap]]]] := @hOsc r t hr ht htr u g F f Q0 (L (e ord0)) b bd f0 g0
  hTrace hF hBd hf hg hEq.
exists avg,v; split; first exact hMean.
split; first exact hV.
pose P := (t/r)^+m.+2.
have hP : 0 <= P := exprn_ge0 _ (divr_ge0 (ltW ht) (ltW hr)).
have h0 := @ler_wpM2l R P hP _ _ hB.
have hB1 := @ler_wpM2l R C hC _ _ (lerD (lerD h0 (lexx f0)) (lexx (r^+2*g0))).
apply: le_trans (le_trans hCap hB1) _.
have hd0' : 0 <= d0.
  have h := @total_integral_nonnegative R E (mu (Q r)) _ _ (hm (Q r))
    (fun x => sqr_ge0 (NH (F x-L))) hd0.
  by rewrite lee_fin in h.
have hf0 : 0 <= f0.
  have h := @total_integral_nonnegative R E (mu (Q r)) _ _ (hm (Q r))
    (fun x => sqr_ge0 (NH (f x-Q0))) hf.2.
  by rewrite lee_fin in h.
have hg0 : 0 <= g0.
  have h := @total_integral_nonnegative R E (mu (Q r)) _ _ (hm (Q r))
    (fun x => sqr_ge0 (NY (g x))) hg.2.
  by rewrite lee_fin in h.
rewrite -subr_ge0.
have e0 : C*(1+K)*(P*d0+f0+r^+2*g0)-C*(P*(K*d0)+f0+r^+2*g0) =
    C*(P*d0+K*(f0+r^+2*g0)) by ring.
rewrite e0.
exact: mulr_ge0 hC (addr_ge0 (mulr_ge0 hP hd0') (mulr_ge0 hK (addr_ge0 hf0 (mulr_ge0 (sqr_ge0 _) hg0)))).
Qed.
End BoundaryGradientLoadGeneralComparison.
