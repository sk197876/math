(** Giusti (2003), section 10.3, Lemma 10.2. The pointwise
    coefficient difference contracted with the weak Hessian
    contributes its squared modulus to (10.44) and (10.45). *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerNorm InnerProductUP
  HilbertFormCompactness RealNormUP NormDifferentialUP Hom CurrentMapDifferential
  EllipticSystemForms EllipticSymbolOperator SymmetricForms MeasureUP
  MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence AdmissibleDeformationRectifiableRestriction SummableRealFunctionUP
  PartialFunctionBasic MeasurableFunctionUP TotalScalarLpUP TotalScalarLpClosure
  RealPower EuclideanBallVolume TopologicalBorel TotalScalarCutoff Bilinear
  EuclideanRankOneInner EuclideanStiefelInnerSplitting InnerProductRestriction
  SymmetricOperatorNorm RealMetricBackground BorelFunctionUP BorelFunctionBasic NormRegularityOperations
  HomCompositionDeterminant FiniteNormMetricPolish RadialHolderExtensionPolar LatticeL1ApproximationLaws
  EllipticTestExtension EllipticFiniteTestIntegrals ClassOneWeakHarmonic MeasureAlmostUP MeasureAlmostBasic
  ExtendedRealOrderLimit EuclideanCoordinateMetric FieldCoordinateFunctional
  EllipticLegendreSufficiency MeasureIntegralUniqueness.
From Giusti2003 Require Import BoundaryHalfCube BoundaryHalfCubeCutoff BoundaryRoundPatchMeasure
  BoundaryZeroExtendedField BoundaryScalarProjectionMoment BoundaryChartZeroTraceTest.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative.
From Giusti2003 Require Import BoundaryNormalQuadratic.
From Federer Require Import BorelFunctionUP FiniteMeasureBoundedNorm MeasurableTotalBasic SummableRealArithmetic
  NormHigherCurveDerivativeUP EuclideanCoordinateTopology.
From Giusti2003 Require Import BoundaryLocalisedVolumeHessian BoundaryNormalSecondEstimate BoundaryHessianFullMoment.
From Giusti2003 Require Import BoundaryTangentialDerivativeIteration BoundarySquareRestriction
  DirichletGradientAssembly BoundaryWeakDerivativeRestriction.
From Giusti2003 Require Import BoundaryVariableHessianDecay BoundaryHessianCoefficientContraction BoundaryFreezeHessianEquation BoundaryFreezeDivergenceEquation
  BoundaryHessianVolumeMeanGeneralComparison BoundaryInhomogeneousHessianDecay BoundaryHalfCubeVolumeHessian BoundaryDirichletZeroExtension
  BoundaryMatchingTraceSubtraction
  BoundaryNormalQuadraticEquation BoundaryNormalQuadraticWeakHessian BoundaryFlatTraceSubtraction
  BoundaryNormalAffineTests BoundaryGradientMeanComparison BoundaryTraceDifferenceMoment
  BoundaryWeakComparisonSubtraction BoundaryHessianCentredComparison.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryVariableHessianEstimates.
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
Variables (A : X -> S_m H R^o 2) (A0 : S_m H R^o 2) (c : R).
Hypothesis hB : forall p0 q0, is_borel_function (fun x : E => (elliptic_form_value (A x) p0 q0 : real_line_metric R)).
Hypotheses (hc : 0 < c) (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <= elliptic_form_value A0 (rank v w) (rank v w)).
Local Notation a := (elliptic_form_value A0).


Local Notation NS := (fun z : R^o => Num.norm z).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation RT := (real_line_metric R).
Local Notation op := (symmetric_operator_norm GH.1 NS).
Local Notation e := (@coordinate_basis R m).
Local Notation W0 r := (r/2).
Local Notation Wsq W x := (\sum_(i < m) \sum_(l < m) \sum_(j < k) (W i l j x)^+2).
Variable M0 : R.
Hypotheses (hM0 : 0 < M0) (hA : (op A0 <= M0%:E)%E).


Variable eta : R.
Local Notation TD s u F := (@giusti_10_5_homogeneous_trace_data R n k A
  (fun j => cube (eta^+j*s)) 0%N u F).
Local Notation Trace u F := (@giusti_10_32_flat_trace R n k u F).
Local Notation col Z i x := (@giusti_10_61_assemble_gradient R m k (fun l j => Z i l j x)).
Local Notation Full G x := (\sum_(i < m) (NH (G i x))^+2).
Local Notation weak r i := (has_weak_derivative (Qi r) (gt_one_coordinate_multiindex i)).
Local Notation entry F l j := (fun x => F x (e l) j).


Hypotheses (hEta : 0 < eta) (hEta1 : eta < 1).
Local Notation sq F := (fun x => (NH (F x))^+2).
Local Notation p := (m.+2).
Local Notation hp := ((2:R)^+p).
Local Notation sub F L := (fun x : X => F x-L).
Local Notation MP s := (s*(2*s)^+n).
Local Notation cen F avg := (fun i => sub (F i) (@giusti_10_61_assemble_gradient R m k (avg i))).
Local Notation mean s F avg := (forall i l j, I (Q s) (entry (F i) l j) (avg i l j*MP s)).
Local Notation normal := (@giusti_10_25_normal_affine_gradient R n k).



Local Notation qgrad b := (@giusti_10_9_normal_gradient R n k b).
Local Notation build := (@giusti_10_61_assemble_gradient R m k).
Local Notation coord V i j := (V (e i) j).

Local Notation delta := (fun x => A0-A x).
Local Notation contract := (@giusti_10_44_hessian_contraction R m k).
Local Notation Z G := (fun x => contract (delta x) (fun i => G i x)).
Local Notation load g G := (fun x => g x-Z G x).
Local Notation varEq r g G := (measure_almost_everywhere (mu (Q r)) [set x : E |
  g x = -contract (A x) (fun i => G i x)]).
Local Notation sizeB := ((m*k)%:R).

Theorem giusti_10_45_half_cube_variable_hessian_oscillation :
  exists C : R, 0 <= C /\ forall r t omega, 0 < r -> 0 < t -> t <= r -> 0 <= omega ->
  (forall x, Q r x -> (op (delta x) <= omega%:E)%E) ->
  forall (u g : X -> Y) (F : X -> H) (G : 'I_m -> X -> H) (gavg : Y) g0 (b : 'I_m -> R),
    Trace u F -> MY (Q r) (fun x => g x-gavg) g0 -> varEq r g G ->
    (forall i l j, weak r i (entry F l j) (entry (G i) l j)) ->
    (forall i, MH (Q r) (G i) (b i)) ->
    forall (L : 'I_m -> H) (d0 : 'I_m -> R),
      (forall i, I (Q r) (sq (sub (G i) (L i))) (d0 i)) ->
      exists avg d, mean t G avg /\ I (Q t) (fun x => Full (cen G avg) x) d /\
      d <= C*((t/r)^+p*(\sum_i d0 i)+omega^+2*(\sum_i b i)+g0).
Proof.
have [C [hC hOsc0]] := @giusti_10_39_half_cube_inhomogeneous_hessian_general_comparison R n k
  A0 c hc hRank M0 hM0 hA eta hEta hEta1.
pose K := (2*(1+sizeB):R).
have hK0 : 0 <= K by rewrite /K mulr_ge0 ?ler0n ?addr_ge0 ?ler01.
exists (K*C); split; first exact: mulr_ge0 hK0 hC.
move=> r t omega hr ht htr hOm hOsc u g F G gavg g0 b hTrace hg hEq hW hG L d0 hd0.
have [q [hq hQ]] := @giusti_10_44_hessian_load_budget R n k A A0 hB r omega (fun x => g x-gavg) G g0 b hOm hOsc hg hG.
have e0 : load (fun x => g x-gavg) G = fun x => load g G x-gavg.
  by apply: funext=> x; rewrite addrAC.
rewrite e0 in hq.
have hQ0 : MY (Q r) (fun x => load g G x-gavg) q.
  split; first exact hq.1.
  by apply: (measure_integral_graph_equivalent _ hq.2)=> x z;
    rewrite !real_total_integrand_graph addrAC.
have hWeak := @giusti_10_44_frozen_hessian_weak_equation R n k A A0 r F G g hr hW hEq.
have [avg [v [hMean [hv hvB]]]] := @hOsc0 r t hr ht htr u (load g G) F G gavg q b
  hTrace hQ0 hWeak hW hG L d0 hd0.
exists avg,v; split; first exact hMean.
split; first exact hv.
have h := ler_wpM2l hC (lerD (lexx ((t/r)^+p*(\sum_i d0 i))) hQ).
apply: le_trans (le_trans hvB h) _.
have hb i : 0 <= b i.
  have hi := @total_integral_nonnegative R E (mu (Q r)) _ _ (hm (Q r))
    (fun x => sqr_ge0 (NH (G i x))) (hG i).2.
  by rewrite lee_fin in hi.
have h0 i : 0 <= d0 i.
  have hi := @total_integral_nonnegative R E (mu (Q r)) _ _ (hm (Q r))
    (fun x => sqr_ge0 (NH (G i x-L i))) (hd0 i).
  by rewrite lee_fin in hi.
have hg0 := @total_integral_nonnegative R E (mu (Q r)) _ _ (hm (Q r))
  (fun x => sqr_ge0 (NY (g x-gavg))) hg.2.
rewrite lee_fin in hg0.
pose P0 := (t/r)^+p.
pose B0 := (\sum_i b i).
pose D0 := (\sum_i d0 i).
have hP0 : 0 <= P0 by rewrite /P0 exprn_ge0 ?divr_ge0 ?ltW.
have hB1 : 0 <= B0 by apply: sumr_ge0=> i _; exact: hb.
have hD1 : 0 <= D0 by apply: sumr_ge0=> i _; exact: h0.
have hK1 : 0 <= K-1.
  rewrite /K; have hSize := ler0n R (m*k); lra.
have hK2 : 0 <= K-2 by rewrite /K; have hSize := ler0n R (m*k); lra.
rewrite -subr_ge0.
have e1 : K*C*(P0*D0+omega^+2*B0+g0) - C*(P0*D0+2*(g0+sizeB*omega^+2*B0)) =
    C*((K-1)*P0*D0+2*omega^+2*B0+(K-2)*g0) by rewrite /K; ring.
rewrite e1.
exact: mulr_ge0 hC (addr_ge0
  (addr_ge0 (mulr_ge0 (mulr_ge0 hK1 hP0) hD1) (mulr_ge0 (mulr_ge0 (ler0n R 2) (sqr_ge0 _)) hB1))
  (mulr_ge0 hK2 hg0)).
Qed.
End BoundaryVariableHessianEstimates.
