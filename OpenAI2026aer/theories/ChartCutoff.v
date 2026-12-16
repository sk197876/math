(** OpenAI (2026), Lemma 2.9. Smooth cut-offs for concentric balls
    with a prescribed width of transition. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal ereal topology lra ring realfun normedtype.
From Federer Require Import Bilinear Hom RealNormUP NormDifferentialUP
  NormHigherCurveDerivativeUP NormDifferentialLinear NormDifferentialLocal
  NormDifferentialDirectional NormClassOneUP NormRegularity NormRegularityOperations
  NormDifferentialArithmetic ContinuousMultilinearUP ContinuousMultilinearSealed
  ScalarUnitCutoffUP ScalarUnitCutoffSealed ScalarUnitCutoffSmooth
  ScalarClassZeroMeasurable RealCurveDerivativeUP RealCurveDerivativeLaws
  RealCurvePolynomialDerivatives RealCurveDerivativeAlgebra RealMetricBackground
  NormMetric NormMetricScaleContinuity RealOpenIntervals NormDifferentialLocalMaximum
  ScalarCoefficients TensorUP ProductInnerDifferential NormBilinearDifferentialAlgebra
  InnerMetric InnerNorm InnerNormInequalities GrassmannAbbreviations
  EuclideanInnerProduct HilbertFormCompactness InnerProductUP InnerProductLaws
  NormDifferentialBilinearProduct NormDifferentialSubtraction
  NormDifferentialFiniteCalculus NormRegularityBilinear NormBoundedBilinearUP
  NormDifferentialScalarProduct NormBoundedLinearTopology MetricClosedBalls
  CoveringFamilyUP EuclideanClosedBallCompact InnerCauchy TraceDefinition TraceCyclic
  HomInnerCoordinates HomInnerTrace OrthonormalFamilies FiniteCoordinates
  EuclideanHomOperator HomSpaceTopology HomNormBound.
From Allard Require Import AllardRadialScalarRegularity AllardSliceProfile AllardImageVarifoldMaps
  AllardHomInnerProduct AllardOrthogonalProjectors.
From OpenAI2026aer Require Import InwardCalculus MeanCutoff GaussianKernel
  GaussianDifferentiation GaussianField GaussianTrace GaussianCutoff ScalarOrder
  SmoothHalfline ChartTransition RadiusSquare BundleCut GaussianProbes.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports numFieldNormedType.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.


Section ChartCutoff.
Variables (R : realType) (m : nat).
Local Notation V := (R_n R m).
Local Notation B := (@euclidean_inner_product R m).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation hb := (inner_bilinear hB).
Local Notation basis := (@coordinate_basisP R m).
Local Notation N := (inner_norm hB).
Local Notation GN := (inner_norm_real_norm hB).
Local Notation X := (inner_metric_space hB).
Local Notation H := (Hom V V).
Local Notation ON := (@euclidean_operator_norm R m m).
Local Notation abs := (fun t : R^o => `|t|).
Local Notation line := (real_line_metric R).
Local Notation GA := (scalar_absolute_value_norm R).
Section AtCentre.
Variable x : X.
Local Notation u := (fun y : X => N (y-x)^+2).

(** Source for [aer_transition_continuous]: blueprint lt:new-chart-tail.
    Evaluate the scalar derivative on the squared radius. *)
Lemma aer_transition_continuous (f df : R -> R) (t : R) :
  allard_slice_smooth f df ->
  continuous (fun y : X => (2 * `|df (u y)| * t : line)).
Proof.
move=> sf.
have cd := @allard_radial_scalar_derivative_regular R f df sf.1 sf.2.
have ct : continuous (fun z : line => (`|df z| : R^o)).
  exact (continuous_function_composition cd norm_continuous).
have cu : continuous (u : X -> line).
  move=> y; exact (@aer_scalar_continuous_at R m setT _ y
    (norm_class_continuous ((aer_radius_square_smooth x).1 0%N)) I).
have cr := continuous_function_composition cu ct.
move=> y; change ((fun z => 2 * `|df (u z)| * t) @ nbhs y -->
  (2 * `|df (u y)| * t : R^o)).
apply: cvgM; last exact: cvg_cst.
by apply: cvgM; [exact: cvg_cst | exact (cr y)].
Qed.

End AtCentre.
Local Notation K x r := (@metric_closed_ball R X x r).

(** Source for [aer_chart_cutoff_uniform]: blueprint lt:new-chart-tail.
    The derivative bound is uniform in the centre and the radius.
    The function and the majorant vanish at and beyond r+h. *)
Theorem aer_chart_cutoff_uniform :
  exists C : R, 0 < C /\
    forall (x : X) (r h : R), 0 <= r -> 0 < h -> exists f eta df,
      [ /\ norm_class_all_orders GN GA setT f,
        aer_chart_cutoff x (K x (r+h)) r f eta df,
        forall y, mdist x y <= r -> f y = 1 /\ eta y = 0,
        forall y, r+h <= mdist x y -> f y = 0 /\ eta y = 0 &
        forall y, eta y <= C/h ].
Proof.
have [C [cp prof]] := @aer_smooth_halfline_exists R.
exists (2*C); split; first by rewrite mulr_gt0.
move=> x r h rn hp.
pose u (y : X) := N (y-x)^+2.
have rp : 0 < r+h by lra.
have [wp width] := aer_transition_width rn hp.
have [g [dg [sg valid left right bound]]] := aer_transition_profile prof (r^+2) wp.
have [smooth [df [reg rule]]] := aer_radius_profile x sg.
pose f y := g (u y).
pose eta y := 2 * `|dg (u y)| * (r+h).
have dist y : mdist x y = N (y-x) by rewrite inner_metric_distanceE -opprB inner_normN.
have inside y : mdist x y <= r -> f y = 1 /\ eta y = 0.
  rewrite dist=> le.
  have [one zero] := left _ (lerXn2r 2 (inner_norm_nonnegative hB _) rn le).
  by rewrite /f /eta one zero normr0 mulr0 mul0r.
have outer y : r+h <= mdist x y -> f y = 0 /\ eta y = 0.
  rewrite dist=> le.
  have high := lerXn2r 2 (ltW rp) (inner_norm_nonnegative hB _) le.
  rewrite addrC subrK in right.
  have [off zero] := right _ high.
  by rewrite /f /eta off zero normr0 mulr0 mul0r.
exists f,eta,df; split=> //.
- constructor=> //.
  + exact (@aer_transition_continuous x g dg (r+h) sg).
  + exact (fun y => valid (u y)).
  + exact (fun y => mulr_ge0 (mulr_ge0 (ler0n R 2) (normr_ge0 _)) (ltW rp)).
  + move=> y v; rewrite rule !normrM normr_nat.
    case: (leP (N (y-x)) (r+h))=> ny.
    * rewrite /eta -[leRHS]mulrA.
      apply: (ler_wpM2l (mulr_ge0 (ler0n R 2) (normr_ge0 _))).
      exact (le_trans (inner_cauchy hB _ _) (ler_wpM2r (inner_norm_nonnegative hB v) ny)).
    have high := lerXn2r 2 (ltW rp) (inner_norm_nonnegative hB _) (ltW ny).
    rewrite addrC subrK in right.
    by rewrite /eta (right _ high).2 normr0 mulr0 !mul0r.
  + exact (fun y le => inside y (ltW le)).
  move=> y out; apply: outer; rewrite leNgt; apply/negP=> low.
  exact (out (ltW low)).
move=> y; exact (aer_transition_derivative (ltW cp) rn hp (ltW rp) (lexx _) (bound _)).
Qed.

(** Source for [aer_chart_cutoff_exists]: blueprint lt:new-chart-tail.
    The chosen cut-off is one on the closed ball of radius r.
    The function and the majorant vanish at and beyond r+h. *)
Theorem aer_chart_cutoff_exists (x : X) :
  exists C : R, 0 < C /\
    forall r h : R, 0 <= r -> 0 < h -> exists f eta df,
      [ /\ norm_class_all_orders GN GA setT f,
        aer_chart_cutoff x (K x (r+h)) r f eta df,
        forall y, mdist x y <= r -> f y = 1 /\ eta y = 0,
        forall y, r+h <= mdist x y -> f y = 0 /\ eta y = 0 &
        forall y, eta y <= C/h ].
Proof.
have [C [cp cut]] := aer_chart_cutoff_uniform.
by exists C; split=> //; exact (cut x).
Qed.
End ChartCutoff.
