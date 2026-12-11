(** Giusti (2003), section 10.2, equation (10.27).
    The means of the Hessian entries satisfy the same
    linear homogeneous relation and mixed symmetry.
    Both identities therefore hold for the centred field. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions cardinality classical_sets reals constructive_ereal ereal.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric Hom
  NormDifferentialUP EllipticIntegrationByParts EllipticSymbolOperator EuclideanRankOneInner EllipticSystemForms SymmetricForms SymmetricOperatorNorm
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralUniqueness MeasureIntegralBounds MeasurableFunctionUP SummableRealFunctionUP
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralAlmostEquality LatticeL1ApproximationLaws
  PartialFunctionBasic MeasurableTotalBasic BorelFunctionBasic EllipticFrozenProductMeasurable
  EllipticFiniteTestIntegrals SummableRealArithmetic TotalScalarMeasurability TotalScalarLpUP RealMetricBackground GradientKernelConvolution.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation SobolevDerivativeUniqueness.
From Giusti2003 Require Import BoundaryHalfCube BoundaryHalfCubeCutoff BoundaryHalfCubeRegularity
  BoundaryTangentialDerivativeIteration BoundaryHomogeneousNormalLayers BoundaryWeakDerivativeRestriction
  DirichletGradientAssembly.

Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHessianCentredEquation.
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
Variable A : S_m H R^o 2.
Variable U : set E.
Variable mass : R.
Hypothesis hMass : 0 < mass.
Local Notation coeff := (elliptic_coefficient A).
Local Notation eq0 G x := (forall j,
  \sum_(i < m) \sum_(l < m) \sum_(z < k) coeff i j l z*(G i x (e l) z) = 0).
Local Notation sym G x := (forall i j, G i x (e j) = G j x (e i)).
Local Notation build := (@giusti_10_61_assemble_gradient R m k).
Local Notation buildE := (@giusti_10_61_assembled_gradientE R m k).

Theorem giusti_10_27_centred_hessian_equation (G : 'I_m -> X -> H)
    (avg : 'I_m -> 'I_m -> 'I_k -> R) :
  AE U [set x : E | eq0 G x /\ sym G x] ->
  (forall i j l, I U (coord (G i) j l) (avg i j l* mass)) ->
  let G0 i x := G i x-build (avg i) in
  AE U [set x : E | eq0 G0 x /\ sym G0 x].
Proof.
move=> hEq hAvg G0.
have hMass0 : mass != 0 by rewrite gt_eqF.
have hMeanEq j : (\sum_(i < m) \sum_(l < m) \sum_(z < k) coeff i j l z*avg i l z) = 0.
  have hI : I U (fun x => \sum_(i < m) \sum_(l < m) \sum_(z < k) coeff i j l z*G i x (e l) z)
      (\sum_(i < m) \sum_(l < m) \sum_(z < k) coeff i j l z*(avg i l z* mass)).
    apply: (@elliptic_finite_test_integrals_sum R E (mu U) (hM U) 'I_m)=> i.
    apply: (@elliptic_finite_test_integrals_sum R E (mu U) (hM U) 'I_m)=> l.
    apply: (@elliptic_finite_test_integrals_sum R E (mu U) (hM U) 'I_k)=> z.
    exact: (@real_total_integral_scale R E (mu U) (hM U) _ _ (coeff i j l z) (hAvg i l z)).
  have hI0 : I U (fun _ => 0) (\sum_(i < m) \sum_(l < m) \sum_(z < k) coeff i j l z*(avg i l z* mass)).
    apply: (@measure_integral_almost_equal R E (mu U) (hM U) _ _ _ hI).
    apply: (@measure_almost_everywhere_mono R E (mu U) (hM U) _ _ _ hEq)=> x hx.
    by exists 0%E; rewrite !real_total_integrand_graph (hx.1 j).
  have h := EFin_inj (measure_integral_unique hI0 (@real_total_zero_integral R E (mu U) (hM U))).
  have e0 : (\sum_(i < m) \sum_(l < m) \sum_(z < k) coeff i j l z*(avg i l z* mass)) =
      (\sum_(i < m) \sum_(l < m) \sum_(z < k) coeff i j l z*avg i l z)* mass.
    rewrite !mulr_suml; apply: eq_bigr=> i _; rewrite mulr_suml; apply: eq_bigr=> l _.
    by rewrite mulr_suml; apply: eq_bigr=> z _; rewrite mulrA.
  have hEqMass : (\sum_(i < m) \sum_(l < m) \sum_(z < k) coeff i j l z*avg i l z)*mass=(0:R)*mass.
    by rewrite mul0r -e0.
  exact (@mulIf R mass hMass0 _ _ hEqMass).
have hMeanSym i j l : avg i j l=avg j i l.
  have hi : I U (coord (G j) i l) (avg i j l* mass).
    apply: (@measure_integral_almost_equal R E (mu U) (hM U) _ _ _ (hAvg i j l)).
    apply: (@measure_almost_everywhere_mono R E (mu U) (hM U) _ _ _ hEq)=> x hx.
    by exists ((coord (G i) j l x)%:E); rewrite !real_total_integrand_graph (hx.2 i j).
  exact (@mulIf R mass hMass0 _ _ (EFin_inj (measure_integral_unique hi (hAvg j i l)))).
have hEntry i j l x : G0 i x (e j) l = G i x (e j) l-avg i j l.
  have h := congr1 (fun v : Y => v l) (@hom_addE R X Y (G i x-build (avg i)) (build (avg i)) (e j)).
  rewrite subrK ffunE buildE in h.
  by rewrite h addrK.
apply: (@measure_almost_everywhere_mono R E (mu U) (hM U) _ _ _ hEq)=> x [hA0 hM0].
split; last by move=> i j; apply/ffunP=> l; rewrite !hEntry (hM0 i j) hMeanSym.
move=> j.
transitivity ((\sum_(i < m) \sum_(l < m) \sum_(z < k) coeff i j l z*G i x (e l) z) -
  (\sum_(i < m) \sum_(l < m) \sum_(z < k) coeff i j l z*avg i l z)).
- rewrite -sumrB; apply: eq_bigr=> i _; rewrite -sumrB; apply: eq_bigr=> l _.
  by rewrite -sumrB; apply: eq_bigr=> z _; rewrite hEntry mulrBr.
by rewrite hA0 hMeanEq subrr.
Qed.
End BoundaryHessianCentredEquation.
