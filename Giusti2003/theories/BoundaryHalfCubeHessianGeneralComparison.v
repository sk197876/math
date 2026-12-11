(** Giusti (2003), Theorem 10.7, p. 357, equation (10.31).
    Recover the normal–normal column of the centred Hessian
    after estimating the tangential columns against the
    arbitrary constants in the comparison. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions cardinality classical_sets reals constructive_ereal ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric Hom
  NormDifferentialUP EllipticLegendreSufficiency EllipticIntegrationByParts EllipticSymbolOperator EuclideanRankOneInner EllipticSystemForms SymmetricForms SymmetricOperatorNorm
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence MeasureIntegralBounds MeasurableFunctionUP SummableRealFunctionUP
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralAlmostEquality AdmissibleDeformationRectifiableRestriction
  FiniteBorelProductRestriction RestrictedFunctionMeasurability RadialHolderExtensionPolar PartialFunctionBasic MeasurableTotalBasic BorelFunctionBasic EllipticFrozenProductMeasurable
  EllipticFiniteTestIntegrals SummableRealArithmetic TotalScalarMeasurability TotalScalarLpUP RealMetricBackground GradientKernelConvolution HomSpaceNormTopology FiniteNormMetricPolish VectorDaniellHypotheses.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation SobolevDerivativeUniqueness.
From Giusti2003 Require Import BoundaryHalfCube BoundaryHalfCubeCutoff BoundaryHalfCubeRegularity
  BoundaryTangentialDerivativeIteration BoundaryHomogeneousNormalLayers BoundaryWeakDerivativeRestriction
  BoundarySquareRestriction BoundaryActualTraceErrors DirichletGradientAssembly.
From Giusti2003 Require Import BoundaryNormalAffineTests BoundaryHessianTangentialOscillation
  BoundaryGradientMeanComparison BoundaryHalfCubeHessianEquation BoundaryHessianCentredEquation BoundaryHessianNormalCompletion.

From Giusti2003 Require Import BoundaryHessianTangentialGeneralComparison.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHalfCubeHessianGeneralComparison.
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
Variables (A : S_m H R^o 2) (M0 c a : R).
Hypotheses (hMC : 0 < M0) (hc : 0 < c) (ha : 0 < a) (ha1 : a < 1)
  (hA : (symmetric_operator_norm GH.1 NS A <= M0%:E)%E)
  (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <=
    elliptic_form_value A (@euclidean_rank_one_hom R m k v w) (@euclidean_rank_one_hom R m k v w)).
Local Notation TD s u F := (@giusti_10_5_homogeneous_trace_data R n k A
  (fun j => @giusti_10_20_full_cube R n (a^+j*s)) 0%N u F).
Local Notation sqM W F b := (M W F /\ I W (sq F) b).
Local Notation Weak s i := (has_weak_derivative (QI s) (gt_one_coordinate_multiindex i)).
Local Notation C := (c^-1*(k%:R*((((n*k+n* m*k)%N)%:R)*M0))).
Local Notation coeff := (elliptic_coefficient A).

Local Notation build := (@giusti_10_61_assemble_gradient R m k).
Local Notation mass s := (s*(2*s)^+n).
Local Notation P xi := (@giusti_10_25_normal_affine_gradient R n k xi).
Local Notation Imean t F avg := (forall i j, I (Q t) (coord F i j) (avg i j*mass t)).
Local Notation nc := (m.+2).

Theorem giusti_10_31_half_cube_hessian_general_comparison :
  exists C0 : R, 0 <= C0 /\
  forall r t, 0 < r -> 0 < t -> t <= r ->
  forall (u : X -> Y) (F : X -> H) (G : 'I_m -> X -> H) bF (b : 'I_m -> R),
    TD r u F ->
    I (Q r) (sq F) bF ->
    (forall j i l, Weak r j (coord F i l) (coord (G j) i l)) ->
    (forall j, sqM (Q r) (G j) (b j)) ->
    forall (L : 'I_n -> H) (b0 : 'I_n -> R),
    (forall s, I (Q r) (sq (fun x => G (lift ord0 s) x-L s)) (b0 s)) ->
    exists avg d, (forall j, Imean t (G j) (avg j)) /\
      I (Q t) (fun x => \sum_j sq (fun y => G j y-build (avg j)) x) d /\
      d <= C0*(t/r)^+nc*(\sum_s b0 s).
Proof.
have [S [hS hOsc]] := @giusti_10_27_tangential_hessian_general_comparison R n k A M0 c a
  hMC hc ha ha1 hA hRank.
pose K := 2*C^+2+2.
have h2 : 0 <= (2:R) by rewrite ler0n.
have hK : 0 <= K := addr_ge0 (mulr_ge0 h2 (sqr_ge0 _)) h2.
exists (K*S); split; first exact: mulr_ge0 hK hS.
move=> r t hr ht htr u F G bF b hTrace hbF hG hGB L b0 hb0.
have hT := @giusti_10_7_half_cube_nested R n t r htr.
have [hMt eVol] := @giusti_10_7_half_cube_volume R n t ht.
have hmT : mu (Q t) setT = (mass t)%:E by rewrite /measure_restrict setIT eVol.
have hm0 : 0 < mass t := mulr_gt0 ht (exprn_gt0 n (mulr_gt0 (ltr0n R 2) ht)).
have hEvery j : exists p : (('I_m -> 'I_k -> R)*R)%type,
    Imean t (G j) p.1 /\
    I (Q t) (sq (fun x => G j x-build p.1)) p.2 /\
    (forall s, j=lift ord0 s -> p.2 <= S*(t/r)^+nc*b0 s).
  case: (unliftP ord0 j)=> [s ->|->].
  - have [avg [d [hMean [hI hCap]]]] :=
      @hOsc r t hr ht htr u F G b hTrace hG hGB s (L s) (b0 s) (hb0 s).
    exists (avg,d); split=> //; split=> // s0 hs0.
    have eS : s=s0 := lift_inj hs0.
    by subst s0.
  have [hMR [z [hz hBound]]] := @giusti_10_3_square_moment_restrict R E H _ hH Leb hm
    (Q r) (Q t) hT hMt (G ord0) (b ord0) (hGB ord0).1 (hGB ord0).2.
  have hz0 : I (Q t) (sq (fun x => G ord0 x-0)) z.
    by apply: (measure_integral_graph_equivalent _ hz)=> x a0; rewrite !real_total_integrand_graph subr0.
  have [avg [d [hMean [hI _]]]] := @giusti_10_27_gradient_mean_comparison R m k E (mu (Q t)) (hM (Q t))
    (G ord0) (mass t) z 0 hm0 hmT hMR hz0.
  by exists (avg,d); split=> //; split.
have [p hp] := choice hEvery.
pose avg j := (p j).1.
pose d j := (p j).2.
pose C0 j x := G j x-build (avg j).
have hR := @giusti_10_26_half_cube_hessian_equation R n k A M0 a r hMC hr hA u F G bF b hTrace hbF hG hGB.
have hStrong := @elliptic_legendre_hadamard_sufficiency R m k A c hc hRank.
have hEq := @measure_restrict_almost_everywhere R E (mu (Q r)) (hM (Q r)) (Q t) _ hR.
rewrite (@measure_restrict_nested_subset R E Leb (Q r) (Q t) hT) in hEq.
have hCEq := @giusti_10_27_centred_hessian_equation R n k A (Q t) (mass t) hm0 G avg hEq
  (fun i => (hp i).1).
have [hI hCap] := @giusti_10_26_complete_hessian_moment R n k A M0 c (ltW hMC) hA hStrong (Q t) C0 d hCEq
  (fun i => (hp i).2.1).
exists avg,(\sum_i d i); split; first by move=> i; exact: (hp i).1.
split; first exact: hI.
have hT0 : (\sum_(s < n) d (lift ord0 s)) <= (S*(t/r)^+nc)*(\sum_s b0 s).
  rewrite mulr_sumr; apply: ler_sum=> s _.
  exact: ((hp (lift ord0 s)).2.2 s erefl).
apply: le_trans hCap _.
have e0 : K*(S*(t/r)^+nc*(\sum_s b0 s))=K*S*(t/r)^+nc*(\sum_s b0 s) by ring.
by rewrite -e0; exact: (@ler_wpM2l R K hK _ _ hT0).
Qed.
End BoundaryHalfCubeHessianGeneralComparison.
