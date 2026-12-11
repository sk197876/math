(** Giusti (2003), section 10.2, equations (10.26) and
    (10.30). Apply the first gradient estimate to the
    tangential derivatives, recover the normal second
    derivative, and include the remaining inner radii by
    the uncentred moment on the comparison cube. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions cardinality classical_sets reals constructive_ereal ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric Hom
  NormDifferentialUP EllipticLegendreSufficiency EllipticIntegrationByParts EllipticSymbolOperator EuclideanRankOneInner EllipticSystemForms SymmetricForms SymmetricOperatorNorm
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralBounds MeasurableFunctionUP SummableRealFunctionUP
  MeasureAlmostUP MeasureAlmostBasic RadialHolderExtensionPolar FiniteBorelProductRestriction MeasureIntegralAlmostEquality AdmissibleDeformationRectifiableRestriction
  PartialFunctionBasic MeasurableTotalBasic BorelFunctionBasic EllipticFrozenProductMeasurable
  EllipticFiniteTestIntegrals SummableRealArithmetic TotalScalarMeasurability TotalScalarLpUP RealMetricBackground GradientKernelConvolution.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation SobolevDerivativeUniqueness.
From Giusti2003 Require Import BoundaryHalfCube BoundaryHalfCubeCutoff BoundaryHalfCubeRegularity
  BoundaryTangentialDerivativeIteration BoundaryHomogeneousNormalLayers BoundaryWeakDerivativeRestriction
  BoundarySquareRestriction.
From Giusti2003 Require Import BoundaryHalfCubeGradientDecay BoundaryHalfCubeHessianEquation
  BoundaryHessianTangentialTrace BoundaryHessianNormalCompletion.

Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHalfCubeHessianDecay.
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

Theorem giusti_10_30_half_cube_hessian_decay :
  exists C0 : R, 0 <= C0 /\
  forall r t, 0 < r -> 0 < t -> t <= r ->
  forall (u : X -> Y) (F : X -> H) (G : 'I_m -> X -> H) bF (b : 'I_m -> R),
    TD r u F ->
    I (Q r) (sq F) bF ->
    (forall j i l, Weak r j (coord F i l) (coord (G j) i l)) ->
    (forall j, sqM (Q r) (G j) (b j)) ->
    exists d, I (Q t) (fun x => \sum_i sq (G i) x) d /\
      d <= C0*(t/r)^+m*(\sum_i b i).
Proof.
have [S [T [hS [_ hDecay]]]] := @giusti_10_28_half_cube_gradient_decay R n k A M0 c a
  hMC hc ha ha1 hA hRank.
pose K := 2*C^+2+2.
have h2 : 0 <= (2:R) by rewrite ler0n.
have hK : 0 <= K := addr_ge0 (mulr_ge0 h2 (sqr_ge0 _)) h2.
have hai : 0 < a^-1 by rewrite invr_gt0.
have hAi : 0 <= (a^-1)^+m := exprn_ge0 _ (ltW hai).
exists ((1+K*S)*(a^-1)^+m); split.
- exact: mulr_ge0 (addr_ge0 ler01 (mulr_ge0 hK hS)) hAi.
move=> r t hr ht htr u F G bF b hTrace hbF hG hGB.
have hT := @giusti_10_7_half_cube_nested R n t r htr.
have hMt := (@giusti_10_7_half_cube_volume R n t ht).1.
have hRestrict i : exists d, I (Q t) (sq (G i)) d /\ d <= b i.
  exact: (@giusti_10_3_square_moment_restrict R E H _ hH Leb hm
    (Q r) (Q t) hT hMt (G i) (b i) (hGB i).1 (hGB i).2).2.
have hR0 i : 0 <= b i.
  by move: (@total_integral_nonnegative R E (mu (Q r)) _ _ (hM (Q r))
    (fun x => sqr_ge0 (NH (G i x))) (hGB i).2); rewrite lee_fin.
have hPB : 0 <= \sum_i b i by apply: sumr_ge0=> i _; exact: hR0.
case: (leP t (a*r))=> htA.
- have hR := @giusti_10_26_half_cube_hessian_equation R n k A M0 a r hMC hr hA u F G bF b hTrace hbF hG hGB.
  have hStrong := @elliptic_legendre_hadamard_sufficiency R m k A c hc hRank.
  have hEq := @measure_restrict_almost_everywhere R E (mu (Q r)) (hM (Q r)) (Q t) _ hR.
  rewrite (@measure_restrict_nested_subset R E Leb (Q r) (Q t) hT) in hEq.
  have hEach s : exists dx, I (Q t) (sq (G (lift ord0 s))) dx /\ dx <= S*(t/(a*r))^+m*b (lift ord0 s).
    have [v [F0 [d [hV [hAgree [hD0 hD1]]]]]] := @giusti_10_26_tangential_hessian_trace R n k A M0 c a r
      hMC hc ha ha1 hr hA hRank u F G b hTrace hG hGB s.
    have [mean [dz [d1 [_ [hD2 [_ [hE _]]]]]]] :=
      @hDecay (a*r) t (mulr_gt0 ha hr) ht htA v F0 d hV hD0.
    have hC := @measure_restrict_almost_everywhere R E (mu (Q (a*r))) (hM (Q (a*r))) (Q t) _ hAgree.
    rewrite (@measure_restrict_nested_subset R E Leb (Q (a*r)) (Q t)
      (@giusti_10_7_half_cube_nested R n _ _ htA)) in hC.
    exists dz; split.
    + apply: (@measure_integral_almost_equal R E (mu (Q t)) (hM (Q t)) _ _ _ hD2).
      apply: (@measure_almost_everywhere_mono R E (mu (Q t)) (hM (Q t)) _ _ _ hC)=> x hx.
      by exists ((NH (F0 x))^+2)%:E; rewrite !real_total_integrand_graph hx.
    exact: le_trans hE (@ler_wpM2l R (S*(t/(a*r))^+m)
      (mulr_ge0 hS (exprn_ge0 _ (ltW (divr_gt0 ht (mulr_gt0 ha hr))))) _ _ hD1).
  have hEvery i : exists dx, I (Q t) (sq (G i)) dx /\
      (forall s, i=lift ord0 s -> dx <= S*(t/(a*r))^+m*b i).
    case: (unliftP ord0 i)=> [s ->|->].
    + have [dx [hx hB]] := hEach s.
      by exists dx; split.
    have [dx [hx _]] := hRestrict ord0.
    exists dx; split=> // s.
  have [d hd] := choice hEvery.
  have [hI hD] := @giusti_10_26_complete_hessian_moment R n k A M0 c (ltW hMC) hA hStrong (Q t) G d hEq
    (fun i => (hd i).1).
  exists (\sum_i d i); split=> //.
  have hD0 : \sum_(s < n) d (lift ord0 s) <= (S*(t/(a*r))^+m)*(\sum_(s < n) b (lift ord0 s)).
    rewrite mulr_sumr; apply: ler_sum=> s _.
    exact: ((hd (lift ord0 s)).2 s erefl).
  have hD1 : (\sum_(s < n) b (lift ord0 s)) <= \sum_i b i.
    by rewrite big_ord_recl -{1}[\sum_(_ < n) _]add0r; exact: lerD (hR0 ord0) (lexx _).
  have hScale : t/(a*r)=(t/r)*a^-1.
    by rewrite invfM [a^-1*r^-1]mulrC mulrA.
  have hF0 : 0 <= S*(t/(a*r))^+m := mulr_ge0 hS (exprn_ge0 _ (ltW (divr_gt0 ht (mulr_gt0 ha hr)))).
  have hD2 := @ler_wpM2l R (S*(t/(a*r))^+m) hF0 _ _ hD1.
  have hD3 := @ler_wpM2l R K hK _ _ (le_trans hD0 hD2).
  apply: le_trans (le_trans hD hD3) _.
  rewrite hScale exprMn.
  have e0 : K*(S*((t/r)^+m*(a^-1)^+m)*(\sum_i b i)) =
    K*S*(a^-1)^+m*(t/r)^+m*(\sum_i b i) by ring.
  rewrite e0.
  have h1 : K*S <= 1+K*S by rewrite lerDr.
  have hP0 := exprn_ge0 m (ltW (divr_gt0 ht hr)).
  exact: (@ler_wpM2r R _ hPB _ _ (@ler_wpM2r R _ hP0 _ _ (@ler_wpM2r R _ hAi _ _ h1))).
have [d hd] := choice hRestrict.
have hI := @elliptic_finite_test_integrals_sum R E (mu (Q t)) (hM (Q t)) 'I_m
  (fun i => sq (G i)) d (fun i => (hd i).1).
exists (\sum_i d i); split=> //.
have hLE : (\sum_i d i) <= \sum_i b i by apply: ler_sum=> i _; exact: (hd i).2.
apply: le_trans hLE _.
have hAt : a <= t/r by rewrite (@ler_pdivlMr R _ _ _ hr); exact: ltW htA.
have hp : a^+m <= (t/r)^+m := lerXn2r m (ltW ha) (ltW (divr_gt0 ht hr)) hAt.
have hL := @ler_wpM2l R ((a^-1)^+m) hAi _ _ hp.
have e0 : (a^-1)^+m*a^+m = 1 by rewrite -exprMn mulVf ?gt_eqF // expr1n.
rewrite e0 in hL.
have h1 : 1 <= 1+K*S by rewrite lerDl; exact: mulr_ge0 hK hS.
have hPos : 0 <= (a^-1)^+m*(t/r)^+m := mulr_ge0 hAi (exprn_ge0 _ (ltW (divr_gt0 ht hr))).
have hL0 := @ler_wpM2r R _ hPos _ _ h1.
rewrite mul1r mulrA in hL0.
have hh := @ler_wpM2r R _ hPB _ _ (le_trans hL hL0).
by rewrite mul1r in hh.
Qed.
End BoundaryHalfCubeHessianDecay.
