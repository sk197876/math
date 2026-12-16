(** MK2, Corollary 3.17, equation (reach:energy).
    In a fixed coordinate direction the weak graph
    equation tests the corresponding momentum
    component against an endpoint-vanishing variation. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerNormInequalities InnerProductUP HilbertFormCompactness RealNormUP NormMetric
  EuclideanCoordinateMetric CoordinateProjection FiniteCoordinates
  NormedCurveDerivativeUP NormedCurveLinearMap NormedDerivativeBounds NormHigherCurveDerivativeUP
  NormedPrimitiveCell RealCurveDerivativeUP RealMetricBackground SegmentAverage
  LebesgueScalarMeasure EuclideanLebesgueBoxes MeasureUP MeasureAlmostUP MeasureAlmostBasic
  NormMetricScaleContinuity MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  RestrictedFunctionMeasurability MeasurableFunctionUP SummableRealFunctionUP TotalScalarLpUP
  FiniteMeasureEssentialBoundIntegrable.
From MK2 Require Import ReachMomentumMeasurable.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ReachGraphCoordinateTest.
Variables (R : realType) (m : nat).
Local Notation U := (real_line_metric R).
Local Notation V := (R_n R m).
Local Notation B := (Hom V V).
Local Notation hV := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hV).
Local Notation hN := (inner_norm_real_norm hV).
Local Notation IP := (@euclidean_inner_product R m).
Local Notation e := (@coordinate_basis R m).
Local Notation mu := (@lebesgue_scalar_measure R).
Local Notation hm := (@lebesgue_scalar_is_measure R).
Local Notation I := (`[0,1] : set U).
Local Notation nu := (measure_restrict mu I).
Local Notation hn := (measure_restrict_is_measure hm I).
Local Notation AE F := (measure_almost_everywhere_on mu I F).
Local Notation Integral F z := (is_measure_integral nu (real_total_integrand F) z%:E).
Local Notation S := (real_norm_metric_space (@scalar_absolute_value_norm R)).
Local Notation Meas f := (@is_measure_measurable_function R U [the topologicalType of S]
  mu (total_scalar_function f)).
Local Notation Lip f C := (forall s t : U, `|f s-f t|<=C*`|s-t|).

Theorem mk2_graph_momentum_coordinate_test
    (g : U -> B) (Dg : U -> Hom V B) (v : U -> V) i (M : R) :
  let P_i t := g t (v t) i in
  let H_i t := IP (v t) (Dg t (e i) (v t))/2 in
  0<=M -> Meas P_i -> Meas H_i ->
  AE [set t | `|P_i t|<=M] -> AE [set t | `|H_i t|<=M] ->
  (forall eta w : U->V, forall C : R, 0<=C ->
    eta 0=0 -> eta 1=0 -> (forall t, N (eta t)<=C) ->
    (forall s t, N (eta s-eta t)<=C*`|s-t|) ->
    AE [set t | has_normed_curve_derivative N eta t (w t) /\ N (w t)<=C] ->
    (exists b, Integral (fun t=>IP (w t) (g t (v t))+IP (v t) (Dg t (eta t) (v t))/2) b) ->
    Integral (fun t=>IP (w t) (g t (v t))+IP (v t) (Dg t (eta t) (v t))/2) 0) ->
  forall (phi dPhi : U->R) (C : R), 0<=C -> Lip phi C ->
    phi 0=0 -> phi 1=0 -> (forall t, phi (segment_clamp t)=phi t) -> Meas dPhi ->
    AE [set t | has_real_curve_derivative phi t (dPhi t)] ->
    Integral (fun t=>P_i t*dPhi t+H_i t*phi t) 0.
Proof.
move=> P H hM hP hH hPBound hHBound hWeak phi dPhi C hC hLip h0 h1 hClip hDPhi hDer.
pose eta t := phi t*:e i.
pose w t := dPhi t*:e i.
have hEta0 : eta 0=0 by rewrite /eta h0 scale0r.
have hEta1 : eta 1=0 by rewrite /eta h1 scale0r.
have hNphi t : `|phi t|<=C.
  have /andP [hs0 hs1] := segment_clamp_range t.
  have h := hLip (segment_clamp t) 0.
  rewrite hClip h0 !subr0 (ger0_norm hs0) in h.
  apply: le_trans h _.
  by rewrite -{2}(mulr1 C) (ler_wpM2l hC).
have hNeta t : N (eta t)<=C.
  by rewrite /eta (real_seminorm_scale hN.1) euclidean_coordinate_unit_norm mulr1.
have hLeta s t : N (eta s-eta t)<=C*`|s-t|.
  by rewrite /eta -scalerBl (real_seminorm_scale hN.1) euclidean_coordinate_unit_norm mulr1.
have hDphi : AE [set t | `|dPhi t|<=C].
  apply: (measure_almost_everywhere_mono hn _ hDer)=> t ht.
  have hD := (scalar_normed_curve_derivative phi t (dPhi t)).2 ht.
  exact (@normed_curve_derivative_lipschitz_bound R R^o (fun z=>`|z|)
    (@scalar_absolute_value_norm R) phi C t (dPhi t) hLip hD).
have hDeta : AE [set t | has_normed_curve_derivative N eta t (w t) /\ N (w t)<=C].
  have hBoth := measure_almost_everywhere_and hn hDer hDphi.
  apply: (measure_almost_everywhere_mono hn _ hBoth)=> t [ht hb].
  split.
  - have hD := (scalar_normed_curve_derivative phi t (dPhi t)).2 ht.
    exact: (@normed_curve_derivative_linear_image R R^o V (fun z=>`|z|) N
      (@scalar_absolute_value_norm R) (scalar_coefficient_linear_map (e i)) phi t (dPhi t)
      (scalar_coefficient_linear_bound hN (e i)) hD).
  - by rewrite /w (real_seminorm_scale hN.1) euclidean_coordinate_unit_norm mulr1.
have hPhi : Meas phi.
  apply: (@mk2_measurable_scalar_of_continuous R phi).
  exact: (@metric_fixed_lipschitz_continuous R U U phi C hC hLip).
pose T t := P t*dPhi t+H t*phi t.
have hT : Meas T.
  exact: mk2_measurable_scalar_add (mk2_measurable_scalar_mul hP hDPhi)
    (mk2_measurable_scalar_mul hH hPhi).
have hTBound : AE [set t | `|T t|<=M*C+M*C].
  have hBoth := measure_almost_everywhere_and hn hPBound
    (measure_almost_everywhere_and hn hHBound hDphi).
  apply: (measure_almost_everywhere_mono hn _ hBoth)=> t [hPt [hHt hdt]].
  change (`|T t|<=M*C+M*C).
  rewrite /T; apply: le_trans (ler_normD _ _) _.
  rewrite (normrM (P t) (dPhi t)) (normrM (H t) (phi t)).
  have hPt' : `|P t|<=M := hPt.
  have hHt' : `|H t|<=M := hHt.
  have hdt' : `|dPhi t|<=C := hdt.
  exact (lerD (ler_pM (normr_ge0 _) (normr_ge0 _) hPt' hdt')
    (ler_pM (normr_ge0 _) (normr_ge0 _) hHt' (hNphi t))).
have hMass : (nu setT < +oo)%E.
  rewrite /measure_restrict setIT (@lebesgue_scalar_segment R 0 1 (@ler01 R)) subr0.
  exact: ltry.
have hMC : 0<=M*C+M*C by rewrite addr_ge0 ?mulr_ge0.
have [b hb] := @finite_measure_essentially_bounded_summable R U nu T (M*C+M*C)
  hn hMass hMC (measurable_function_for_restricted_measure hm I hT) hTBound.
have hEq : (fun t=> IP (w t) (g t (v t))+IP (v t) (Dg t (eta t) (v t))/2)=T.
  apply: funext=> t.
  rewrite /T /P /H /w /eta (bilZl (inner_bilinear hV))
    (inner_symmetric hV (e i)) euclidean_inner_basis.
  rewrite (linZ (hom_linear (Dg t))) hom_scaleE (bilZr (inner_bilinear hV)).
  change (dPhi t * g t (v t) i+(phi t * IP (v t) (Dg t (e i) (v t)))/2 =
    g t (v t) i*dPhi t+(IP (v t) (Dg t (e i) (v t))/2)*phi t).
  ring.
have hW := hWeak eta w C hC hEta0 hEta1 hNeta hLeta hDeta.
rewrite hEq in hW.
exact: hW (ex_intro _ b hb).
Qed.
End ReachGraphCoordinateTest.
