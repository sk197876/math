(** Federer (1969), 4.3.17(1), p. 458. The a.e. tangent
    statement passes from the approximating class by arbitrarily
    small ordinary mass error, with the original pointwise
    tangent and local flat conclusions unchanged. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal lra topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws InnerNorm
  InnerMetric HilbertFormCompactness CurrentSpaces CurrentMassSealed
  CurrentSliceFlatLength CurrentIntegrationCriterion CurrentRepresentableLinear
  CurrentOpenAmbientVariationSealed IntegralCurrentClassesUP
  FlatChainsModNuSlice
  ExteriorGrading PartialFunctionUP CurrentOrientationSealed
  EuclideanFullDomainMeasure
  HausdorffMeasure MetricDensities MeasureUP MeasureBasic MeasureAlmostUP
  MeasureAlmostBasic CurrentTangentStatement CurrentTangentResidualDensity
  CurrentTangentPositiveDensityCarrier CurrentTangentApproximationPoint
  MeasureSplit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentTangentApproximationPassage.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation IT := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation Rep := (@is_integration_representable_current R h2 n m
  Full hFull).
Local Notation Rect := (@is_rectifiable_current R h2 n Full hFull m).
Local Notation M := (@CurrentMass.value R h2 n m Full hFull).
Local Notation H := (@hausdorff_measure R IT m).
Local Notation G T hT := (@CurrentOpenAmbientVariation.value
  R h2 n m Full hFull T hT).
Local Notation E T hT := [set x : XT |
  (0 < @upper_metric_density R XT m (G T hT) x)%E].
Local Notation Tangent T hT := (@current_has_original_tangent_limit
  R h2 n m T hT).
Local Notation Almost T hT := (@current_has_original_tangent_limit_almost
  R h2 n m T hT).

(** Source for [current_tangent_compact_approximation_passage]:
    final passage in Federer 4.3.17(1), p. 458, from the C¹
    images of polyhedral currents to the compact rectifiable
    current. The caller supplies the proven dense-class theorem. *)
Theorem current_tangent_compact_approximation_passage (hm : (0 < m)%N)
    (T : C) (hT : Rep T) :
  Rect T ->
  (forall delta : R, 0 < delta -> exists (S : C) (hS : Rep S),
    Rect S /\ (M (T - S) < delta%:E)%E /\ Almost S hS) ->
  Almost T hT.
Proof.
move=> hTR hApprox.
pose B := (E T hT) `\` Tangent T hT.
change (H B = 0%E).
have hH := @hausdorff_measure_is_measure R IT m.
pose A := [set x : X | exists q : nat, exists v : exterior_power X m,
  (0 < q)%N /\
  partial_function_graph (@metric_density R XT m (G T hT)) x (q%:R)%:E /\
  partial_function_graph
    (@CurrentOrientation.value R h2 n m Full hFull T hT)
    (@euclidean_full_domain_point R n x) v].
have hDens : measure_almost_everywhere_on H (E T hT) A :=
  @current_tangent_positive_density_defined R h2 n m T hT hm hTR.
have hBound delta (hDelta : 0 < delta) : (H B < (4 * delta)%:E)%E.
  have [S [hS [hSR [hMass hTangent]]]] := hApprox delta hDelta.
  pose hD := @represented_current_difference R h2 n m Full hFull T S hT hS.
  pose hD' := @represented_current_difference R h2 n m Full hFull S T hS hT.
  have hDR := @nu_flat_global_rect_sub R h2 n Full hFull m T S hTR hSR.
  have hDR' := @nu_flat_global_rect_sub R h2 n Full hFull m S T hSR hTR.
  have eMass : M (S - T) = M (T - S) by rewrite -opprB current_mass_negate.
  pose F := E (T - S) hD `|` E (S - T) hD'.
  have hF : (H F <= (4%:E : \bar R) * M (T - S))%E.
    have hp := @current_tangent_positive_density_hausdorff_bound R h2 n m
      (T - S) hD hm hDR.
    have hq := @current_tangent_positive_density_hausdorff_bound R h2 n m
      (S - T) hD' hm hDR'.
    have hu := @measure_binary_cover R IT H hH F (E (T - S) hD)
      (E (S - T) hD') (fun x hx => hx).
    rewrite eMass in hq.
    apply: le_trans hu (le_trans (leeD hp hq) _).
    have h2e : (0 <= (2%:E : \bar R))%E by rewrite lee_fin ler0n.
    rewrite -(ge0_muleDl (M (T - S)) h2e h2e) -EFinD.
    by have -> : (2 + 2 : R) = 4 by lra.
  have hZ : H (B `\` F) = 0%E.
    apply: (measure_null_subset hH _ (measure_null_union hH hDens hTangent)).
    move=> x [[hE hBad] hNoF].
    have hD0 : ~ E (T - S) hD x by move=> hx; apply: hNoF; left.
    have hD0' : ~ E (S - T) hD' x by move=> hx; apply: hNoF; right.
    have hSE := @current_tangent_positive_density_after_approximation
      R h2 n m T S hT hS hD x hE hD0.
    case: (pselect (Tangent S hS x))=> hAt; last by right; split.
    case: (pselect (A x))=> [[q [v [hq [hQ hV]]]]|hNoA]; last by left; split.
    exfalso.
    have hqR : 0 < (q%:R : R) by rewrite ltr0n.
    apply: hBad.
    exact: (@current_tangent_point_from_approximation R h2 n m T S
      hT hS hD hD' x q%:R v hDR hD0 hD0' hqR hQ hV hAt).
  have hCover : B `<=` F `|` (B `\` F).
    move=> x hx; have [hxF|hxF] := pselect (F x); by [left|right; split].
  have hBF := @measure_binary_cover R IT H hH B F (B `\` F) hCover.
  rewrite hZ adde0 in hBF.
  apply: le_lt_trans (le_trans hBF hF) _.
  by rewrite EFinM lte_pmul2l ?fin_numE ?lte_fin ?ltr0n.
have hNonnegative := measure_nonnegative hH B.
case eB : (H B) hNonnegative => [s| |].
- rewrite lee_fin => hs.
  case: (eqVneq s 0) => [->//|hS].
  have hs0 : 0 < s by rewrite lt_neqAle eq_sym hS hs.
  have h := hBound (s / 4) ltac:(by rewrite divr_gt0 ?ltr0n).
  have hFour : (4 : R) != 0 by rewrite pnatr_eq0.
  have hh : (4 * (s / 4) : R) = s by rewrite mulrC divfK.
  by move: h; rewrite eB hh lte_fin ltxx.
- move=> _; by have := hBound 1 ltr01; rewrite eB ltNge leey.
by rewrite leNgt ltNyr.
Qed.
End CurrentTangentApproximationPassage.
