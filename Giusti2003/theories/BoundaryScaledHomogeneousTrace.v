(** Giusti (2003), section 10.2, p. 357. Normalize a
    homogeneous half-cube solution by the homothety.  Scale
    the solution by the inverse radius to leave the gradient
    unchanged under the change of variables.  Transfer the
    equation and the strong trace approximation as well. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerNorm InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric Hom NormDifferentialUP
  EllipticSystemForms SymmetricForms CurrentMapDifferential
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence SummableRealFunctionUP
  SummableRealArithmetic MeasurableFunctionUP PartialFunctionBasic MeasurableTotalBasic BorelFunctionBasic
  NormMetricScaleContinuity RealScalarOrderLimits ExtendedRealOrderLimit.
From Giusti2003 Require Import BoundaryHalfCube BoundaryHalfCubeCutoff BoundaryHalfCubeDilation
  BoundaryTangentialDerivativeIteration BoundaryChartZeroTraceTest.
From Giusti2003 Require Import BoundaryHomothetyMeasure BoundaryHomothetyTest.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryScaledHomogeneousTrace.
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
Local Notation hm := (@euclidean_lebesgue_is_measure R m).
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation half := [set x : E | 0 < @coordinate_head R n x].
Local Notation mu W := (measure_restrict Leb W).
Local Notation hM W := (measure_restrict_is_measure hm W).
Local Notation I W f b := (is_measure_integral (mu W) (real_total_integrand f) b%:E).
Local Notation M W T f := (is_measure_measurable_function (mu W) (partial_function_total (f : E -> T))).
Local Notation D f := (@current_map_differential R m k setT f).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Variables (A : S_m H R^o 2) (a r : R).
Hypothesis hr : 0 < r.
Local Lemma giusti_10_7_inverse_radius_positive : 0 < r^-1.
Proof. by rewrite invr_gt0. Qed.
Local Notation hRi := giusti_10_7_inverse_radius_positive.
Local Notation TD s u F := (@giusti_10_5_homogeneous_trace_data R n k A
  (fun j => @giusti_10_20_full_cube R n (a^+j*s)) 0%N u F).
Local Notation T := (fun x : E => (r*:x : E)).
Local Notation S := (fun x : E => (r^-1*:x : E)).
Local Notation c := ((r^-1)^+m).

Lemma giusti_10_7_normalization_integral (W : set E) (f : E -> R) b :
  I W f b -> I (T @^-1` W) (fun x => f (T x)) (c*b).
Proof.
move=> hb.
have h := @giusti_10_7_dilation_integral R n r^-1 hRi W f b hb.
by rewrite invrK in h.
Qed.

Lemma giusti_10_7_normalization_half_space_value (f : X -> Y) b :
  M half YT f -> I half (fun x => (NY (f x))^+2) b ->
  M half YT (fun x => r^-1*:f (T x)) /\
  I half (fun x => (NY (r^-1*:f (T x)))^+2) ((r^-1)^+2*c*b).
Proof.
move=> hf hI.
have eH : T @^-1` half = half.
  by move: (@giusti_10_7_inverse_dilation_half_space R n r^-1 hRi); rewrite invrK.
have hF := @giusti_10_7_dilation_measurable R n r^-1 hRi half YT f hf.
rewrite invrK eH in hF.
split.
- pose sc (y : YT) : YT := r^-1*:y.
  have hC : continuous sc.
    apply: (@metric_fixed_lipschitz_continuous R YT YT sc r^-1 (ltW hRi))=> x y.
    by rewrite !inner_metric_distanceE /sc -scalerBr inner_normZ (ger0_norm (ltW hRi)).
  exact: (@measurable_total_borel_postcomposition R E YT YT (mu half) (hM half)
    (fun x => f (T x)) sc hF (continuous_borel_function hC)).
have h := @giusti_10_7_normalization_integral half _ b hI.
rewrite eH in h.
have h0 := @real_total_integral_scale R E (mu half) (hM half) _ _ ((r^-1)^+2) h.
rewrite mulrA in h0.
apply: (measure_integral_graph_equivalent _ h0)=> x z.
by rewrite !real_total_integrand_graph inner_normZ (ger0_norm (ltW hRi)) exprMn.
Qed.

Theorem giusti_10_7_normalize_homogeneous_trace (u : X -> Y) (F : X -> H) b :
  TD r u F -> I (Q r) (fun x => (NH (F x))^+2) b ->
  TD 1 (fun x => r^-1*:u (T x)) (fun x => F (T x)) /\
  I (Q 1) (fun x => (NH (F (T x)))^+2) (c*b).
Proof.
move=> [hWeak [psi [a0 [b0 [a_j [b_j [hU [hF [hPsi [hVA [hFA [hLA hLB]]]]]]]]]]]] hb.
have eH : T @^-1` half = half.
  by move: (@giusti_10_7_inverse_dilation_half_space R n r^-1 hRi); rewrite invrK.
have eQ : T @^-1` (Q r)=Q 1.
  by move: (@giusti_10_7_inverse_dilation_half_cube R n r^-1 hRi r); rewrite invrK mulVf ?gt_eqF.
have eQ0 : S @^-1` (Q 1)=Q r.
  by rewrite (@giusti_10_7_inverse_dilation_half_cube R n r hr 1) mulr1.
have eP s (hs : 0 < s) : half `&` @giusti_10_20_full_cube R n (a^+0*s)=Q s.
  by rewrite expr0 mul1r; exact: giusti_10_20_full_cube_half hs.
rewrite (eP _ hr) in hWeak.
split; last by move: (@giusti_10_7_normalization_integral (Q r) _ b hb); rewrite eQ.
split.
- rewrite (eP _ ltr01); move=> phi hPhi.
  have hOpen x : (S @^-1` (Q 1)) x -> norm_domain_interior NX (S @^-1` (Q 1)) x.
    by rewrite eQ0; exact: giusti_10_7_half_cube_interior.
  have [hPhi0 hD] := @giusti_10_7_dilation_test R m k r^-1 hRi (Q 1) phi
    hOpen hPhi.
  rewrite eQ0 in hPhi0.
  have hE := @hWeak _ hPhi0.
  have h := @giusti_10_7_normalization_integral half _ 0 hE.
  rewrite eH mulr0 in h.
  apply: (measure_integral_graph_equivalent _ h)=> x z.
  by rewrite !real_total_integrand_graph hD scalerA mulVf ?gt_eqF // scale1r.
pose v_j j x := r^-1*:psi j (T x).
have hOpenH x : (T @^-1` half) x -> norm_domain_interior NX (T @^-1` half) x.
  by rewrite eH; exact: giusti_8_5_flat_half_space_interior.
have hV_j j := @giusti_10_7_dilation_test R m k r hr half (psi j) hOpenH (hPsi j).
have hC : 0 < c by rewrite exprn_gt0 ?invr_gt0.
have hGrad (G : X -> H) d0 : M half HT G -> I half (fun x => (NH (G x))^+2) d0 ->
    M half HT (fun x => G (T x)) /\ I half (fun x => (NH (G (T x)))^+2) (c*d0).
  move=> hG hI; split.
  - by move: (@giusti_10_7_dilation_measurable R n r^-1 hRi half HT G hG); rewrite invrK eH.
  by move: (@giusti_10_7_normalization_integral half _ d0 hI); rewrite eH.
exists v_j,((r^-1)^+2*c*a0),(c*b0),(fun j => (r^-1)^+2*c*a_j j),(fun j => c*b_j j).
split; first exact: (@giusti_10_7_normalization_half_space_value u a0 hU.1 hU.2).
split; first exact: (@hGrad F b0 hF.1 hF.2).
split; first by move=> j; move: (hV_j j).1; rewrite eH.
split.
- move=> j.
  have h := @giusti_10_7_normalization_half_space_value (fun x => psi j x-u x) (a_j j)
    (hVA j).1 (hVA j).2.
  have e : (fun x => v_j j x-r^-1*:u (T x))=(fun x => r^-1*:(psi j (T x)-u (T x))).
    by apply: funext=> x; rewrite /v_j scalerBr.
  split; [by rewrite e; exact: h.1|].
  apply: (measure_integral_graph_equivalent _ h.2)=> x z.
  by rewrite !real_total_integrand_graph /v_j scalerBr.
split.
- move=> j.
  have e : (fun x => D (v_j j) x-F (T x))=(fun x => D (psi j) (T x)-F (T x)).
    by apply: funext=> x; rewrite (hV_j j).2.
  have h := @hGrad (fun x => D (psi j) x-F x) (b_j j) (hFA j).1 (hFA j).2.
  split; [by rewrite e; exact: h.1|].
  apply: (measure_integral_graph_equivalent _ h.2)=> x z.
  by rewrite !real_total_integrand_graph (hV_j j).2.
split.
- by move: (@real_scalar_order_limit R a_j 0 ((r^-1)^+2*c) hLA); rewrite mulr0.
by move: (@real_scalar_order_limit R b_j 0 c hLB); rewrite mulr0.
Qed.
End BoundaryScaledHomogeneousTrace.
