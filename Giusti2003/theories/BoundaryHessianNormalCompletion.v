(** Giusti (2003), section 10.2, equations (10.26)–(10.27).
    Recover the missing normal column from (10.18) and
    symmetry of the mixed partials. The integrated bound
    applies both to the Hessian and to its centred field. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions cardinality classical_sets reals constructive_ereal ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric Hom
  NormDifferentialUP EllipticIntegrationByParts EllipticSymbolOperator EuclideanRankOneInner EllipticSystemForms SymmetricForms SymmetricOperatorNorm
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralBounds MeasureIntegralComparison MeasurableFunctionUP SummableRealFunctionUP
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralAlmostEquality
  PartialFunctionBasic MeasurableTotalBasic BorelFunctionBasic EllipticFrozenProductMeasurable
  EllipticFiniteTestIntegrals SummableRealArithmetic TotalScalarMeasurability TotalScalarLpUP RealMetricBackground GradientKernelConvolution.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation SobolevDerivativeUniqueness.
From Giusti2003 Require Import BoundaryHalfCube BoundaryHalfCubeCutoff BoundaryHalfCubeRegularity
  BoundaryTangentialDerivativeIteration BoundaryHomogeneousNormalLayers BoundaryWeakDerivativeRestriction
  BoundaryNormalGradientEnergy.

Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHessianNormalCompletion.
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
Local Notation GH := (inner_norm_real_norm hH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation ST := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Local Notation E := (inner_metric_space hX).
Local Notation HT := (inner_metric_space hH).
Local Notation RT := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation QI s := (@giusti_10_7_half_cube_interior R n s).
Local Notation half := [set x : E | 0 < @coordinate_head R n x].
Local Notation e := (@coordinate_basis R m).
Local Notation coord F i j := (fun x : X => F x (e i) j).
Local Notation sq F := (fun x : X => (NH (F x))^+2).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hM W := (measure_restrict_is_measure hm W).
Local Notation I W f b := (is_measure_integral (mu W) (real_total_integrand f) b%:E).
Local Notation AE W P := (measure_almost_everywhere (mu W) P).
Local Notation M W F := (@is_measure_measurable_function R E HT (mu W) (partial_function_total (F : E -> HT))).
Local Notation L W f := (total_scalar_lp (mu W) (2:R)%:E f).
Variables (A : S_m H R^o 2) (M0 c : R).
Hypotheses (hMC : 0 <= M0)
  (hA : (symmetric_operator_norm GH.1 NS A <= M0%:E)%E)
  (hStrong : is_strong_ellipticity_bound A c).
Local Notation coeff := (elliptic_coefficient A).
Local Notation C := (c^-1*(k%:R*((((n*k+n* m*k)%N)%:R)*M0))).
Local Notation theta G x := (\sum_(i : 'I_m) sq (G i) x).
Variable U : set E.

Theorem giusti_10_26_complete_hessian_moment (G : 'I_m -> X -> H) (b : 'I_m -> R) :
  AE U [set x : E |
    (forall j, \sum_(i < m) \sum_(l < m) \sum_(z < k) coeff i j l z*(G i x (e l) z) = 0) /\
    (forall i j, G i x (e j) = G j x (e i))] ->
  (forall i, I U (sq (G i)) (b i)) ->
  I U (fun x => theta G x) (\sum_i b i) /\
  (\sum_i b i) <= (2*C^+2+2)*(\sum_(s < n) b (lift ord0 s)).
Proof.
move=> hEq hb.
have hI := @elliptic_finite_test_integrals_sum R E (mu U) (hM U) 'I_m (fun i => sq (G i)) b hb.
split; first exact: hI.
pose v x := \sum_(s < n) sq (G (lift ord0 s)) x.
have hv := @elliptic_finite_test_integrals_sum R E (mu U) (hM U) 'I_n
  (fun s => sq (G (lift ord0 s))) (fun s => b (lift ord0 s)) (fun s => hb (lift ord0 s)).
have hu := @real_total_integral_scale R E (mu U) (hM U) v _ (2*C^+2+2) hv.
rewrite -lee_fin.
apply: (@measure_integral_monotone R E (mu U) (hM U) _ _ _ _ hI hu).
apply: (@measure_almost_everywhere_mono R E (mu U) (hM U) _ _ _ hEq)=> x [hA0 hM0].
exists (theta G x)%:E,((2*C^+2+2)*v x)%:E.
rewrite !real_total_integrand_graph; split=> //; split=> //; rewrite lee_fin.
have h := @giusti_10_21_normal_gradient_square_control R E n k A c M0 hMC hA hStrong
  (G ord0) (fun s => G (lift ord0 s)) (fun i l x0 => G i x0 (e l)) x
  (fun _ => erefl) (fun _ _ => erefl) (fun s => hM0 ord0 (lift ord0 s)) hA0.
rewrite big_ord_recl -/v.
have e0 : (2*C^+2+1)*v x+v x=(2*C^+2+2)*v x by ring.
by rewrite -e0; exact: lerD h (lexx _).
Qed.
End BoundaryHessianNormalCompletion.
