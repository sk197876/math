(** Federer (1969), 5.2.3, p. 534, referring to 5.1.10:
    apply the constant-coefficient inequality to the thin
    pullbacks and return to the reference test by the original
    Lebesgue change-of-variables law of 2.7.16. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct EuclideanHomInnerCharts InnerNorm HilbertFormCompactness InnerMetric
  HomSpaceTopology EuclideanHomOperator EuclideanLinearMaps EuclideanLinearMeasureTransport
  NormDifferentialUP NormDifferentialChain NormDifferentialLinear NormDifferentialLocal NormOpenDomainLaws
  NormRegularity NormRegularityOperations CurrentMapDifferential
  EuclideanLebesgueDimensions MeasureIntegralUP MeasureScaleIntegral
  MeasureIntegralGraphEquivalence InjectivePushforwardIntegral PartialFunctionUP
  RealSubsetIntegralGraph SummableRealFunctionUP SummableRealArithmetic
  SymmetricForms EllipticSystemForms.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ThinPullback.
Variable R : realType.
Variables m k : nat.
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation N := (inner_norm (@euclidean_hom_inner_productP R m k)).
Local Notation T := (inner_metric_space hX).
Local Notation mu := (@euclidean_lebesgue_measure R m).
Variable theta : X -> Y.
Variable L I : Hom X X.
Hypothesis hLI : cancel L I.
Hypothesis hIL : cancel I L.
Local Notation thetaL := (fun x => theta (L x)).
Local Notation D := (@current_map_differential R m k setT theta).
Local Notation DL := (@current_map_differential R m k setT thetaL).

(** Source for [elliptic_linear_pullback_test]: the squeezed
    test in the proof referred to by Federer 5.2.3, p. 534,
    is a smooth test on the whole space, with gradient given
    by the chain rule of 3.1.1. *)
Lemma elliptic_linear_pullback_test :
  is_elliptic_system_test setT theta ->
  is_elliptic_system_test setT thetaL /\
  forall x, DL x = hom_comp (D (L x)) L.
Proof.
move=> [hTheta [K [hK [_ hOff]]]].
have hBound : norm_bounded_linear NX NX L.
  exists (@euclidean_operator_norm R m m L); split.
  - exact: hom_operator_norm_nonnegative.
  - exact: hom_operator_norm_bound.
have hInterior (x : X) (_ : True) := @norm_full_domain_interior R X NX x.
have hClassL j := @norm_class_linear R X X NX NX GX GX setT L j hInterior hBound.
split.
- split.
  + move=> j.
    exact: (@norm_class_compose_on R X X Y NX NX NY GX GX GY setT setT
      L theta j (fun _ _ => Logic.I) (hClassL j) (hTheta j)).
  + pose J := (fun x : T => (I x : T)) @` [set x : T | K x].
    have hContinuous : continuous (fun x : T => (I x : T)).
      change (continuous (fun x : T => (hom_as_linear I x : T))).
      exact: euclidean_linear_continuous.
    exists J; split.
    * exact: continuous_compact (continuous_subspaceT hContinuous) hK.
    * split; first by [].
      move=> x hx; apply: hOff=> hKx; apply: hx.
      by exists (L x); rewrite ?hLI.
move=> x; apply: current_map_differential_unique.
have hL := @norm_differential_linear R X X NX NX GX GX setT x L (hInterior x Logic.I) hBound.
have hD := @current_map_differential_actual R m k setT theta hTheta (L x) Logic.I.
have hChain := @norm_differential_chain R X X Y NX NX NY GX GX GY
  setT setT L theta x L (D (L x)) hL hD.
apply: (@norm_differential_restrict R X Y NX NY (fun z => setT z /\ setT (L z)) setT thetaL
  x (hom_comp (D (L x)) L) _ (hInterior x Logic.I) hChain).
by [].
Qed.

(** Source for [elliptic_linear_pullback_nonnegative_energy]:
    the original strong ellipticity inequality on the thin
    test, expressed on the reference domain by the positive
    Lebesgue change-of-variables factor, Federer 5.2.3,
    p. 534, using 2.7.16, pp. 134–135. *)
Theorem elliptic_linear_pullback_nonnegative_energy (A : S_m H R^o 2) (c : R) :
  is_elliptic_system_test setT theta -> is_strong_ellipticity_bound A c ->
  exists s : R,
    is_measure_integral mu (real_total_integrand (fun x =>
      let P := hom_comp (D x) L in elliptic_form_value A P P - c * (N P) ^+ 2)) s%:E /\
    0 <= s.
Proof.
move=> hTest [_ hStrong].
have [hTestL hD] := elliptic_linear_pullback_test hTest.
have [a [s [ha [hs hBound]]]] := hStrong thetaL hTestL.
pose hm := euclidean_lebesgue_is_measure R m.
pose u (x : T) := elliptic_form_value A (DL x) (DL x).
pose v (x : T) := (N (DL x)) ^+ 2.
have hU : is_measure_integral mu (real_total_integrand u) a%:E.
  exact: (@real_subset_integral_total R T mu setT u u a%:E
    (fun _ _ => erefl _) (fun _ h => False_rect _ (h Logic.I))).1 ha.
have hV : is_measure_integral mu (real_total_integrand v) s%:E.
  exact: (@real_subset_integral_total R T mu setT v v s%:E
    (fun _ _ => erefl _) (fun _ h => False_rect _ (h Logic.I))).1 hs.
have hDifference := real_total_integral_subtract hm hU (real_total_integral_scale hm c hV).
pose g (x : T) := u x - c * v x.
pose L0 := hom_as_linear L.
pose I0 := hom_as_linear I.
have hLI0 : cancel L0 I0 by move=> x; rewrite /L0 /I0 !hom_as_linearE hLI.
have hIL0 : cancel I0 L0 by move=> x; rewrite /L0 /I0 !hom_as_linearE hIL.
pose q := `|euclidean_det L0|.
have hq : 0 < q.
  rewrite /q normr_gt0; exact: (euclidean_det_injective L0).2 (can_inj hLI0).
have hScale := @measure_scale_integral R T mu hm q hq _ _ hDifference.
rewrite -(@euclidean_linear_inverse_pushforward R m L0 I0 hLI0 hIL0) -EFinM in hScale.
have hTransform := (@injective_pushforward_integral_iff R T T mu hm (I0 : T -> T)
  (real_total_integrand g) (can_inj hIL0) (q * (a - c * s))%:E).2 hScale.
exists (q * (a - c * s)); split.
- apply: (@measure_integral_graph_equivalent R T mu _ _ _ _ hTransform)=> x w.
  change (partial_function_graph (real_total_integrand g) (I0 x) w <->
    partial_function_graph
      (real_total_integrand (fun y =>
        let P := hom_comp (D y) L in elliptic_form_value A P P - c * (N P)^+2)) x w).
  rewrite !real_total_integrand_graph /g /u /v (hD (I0 x)).
  by rewrite /I0 hom_as_linearE hIL.
apply: mulr_ge0 (ltW hq) _.
by rewrite subr_ge0.
Qed.
End ThinPullback.
