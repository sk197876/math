(** Federer (1969), 4.3.11, p. 449: the coordinate fibre
    current is transported by the restriction of the chart to
    that fibre. Use composition in 4.1.14, p. 371, and the
    ambient integration formula of 4.1.25, p. 383. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormClassOneUP NormDifferentialChain NormDifferentialDirectional NormAffineFibreConstant
  NormFiniteLinearBound HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric FiniteCoordinates ExteriorGrading FiniteExteriorPowers ExteriorMaps
  ExteriorMapNormContinuity AlternatingPairing EuclideanBlockCoordinates EuclideanBlockLinearMaps
  EuclideanLebesgueDimensions RealMetricBackground LipschitzUP LipschitzBasic
  MetricLocalLipschitzComposition CurrentFlatLipschitzComposition CurrentFlatLipschitzPushforwardBasic
  CurrentFlatLipschitzProofIndependence
  CurrentFlatLipschitzPushforwardSealed CurrentSpaces CurrentPointEvaluation CurrentEvaluation
  FlatCurrentsUP SmoothCompactSet CompactSummableMultivectors CompactSummableMultivectorAmbient
  CompactSummableMultivectorDensity CurrentLipschitzLebesgueAction CurrentLipschitzLebesgueActionDensity
  CurrentLipschitzLebesgueActionIntegrand MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureIntegralUniqueness MeasurableFunctionUP SummableRealFunctionUP PartialFunctionBasic
  SliceTransverseVerticalCurrent.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section VerticalTransport.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n k N : nat.
Local Notation m := (n+k)%N.
Local Notation E a := (R_n R a).
Local Notation NX a := (inner_norm (@euclidean_inner_productP R a)).
Local Notation hNX a := (inner_norm_real_norm (@euclidean_inner_productP R a)).
Local Notation XT a := (real_norm_metric_space (hNX a)).
Local Notation Full a := (fun _ : E a=>True).
Local Notation hFull a := (fun (x : E a) (_:True)=>@norm_full_domain_interior R (E a) (NX a) x).
Local Notation C a := (@current_space R h2 a (Full a) (hFull a) k).
Local Notation F a := (@is_flat_current R h2 a k (Full a) (hFull a)).
Local Notation D a := (@current_test_space R h2 a (Full a) (hFull a) k).
Local Notation ev a := (@current_value R h2 a (Full a) (hFull a) k).
Local Notation tv a := (@current_test_value R h2 a (Full a) (hFull a) k).
Local Notation Leb := (@euclidean_lebesgue_measure R k).
Local Notation i := (@euclidean_first_injection_map R n k).
Local Notation j := (@euclidean_last_injection_map R n k).
Local Notation join := (@euclidean_block_join R n k).
Local Notation split := (@euclidean_block_split R n k).
Local Notation top := (e_lambda (@coordinate_basis R k) (ord_tuple k)).
Local Notation vertical := (exterior_power_map (hom_as_linear j) k top).
Variables (rho : E k->R) (z : E n).
Local Notation G := (fun w : E k=>join (z,w)).
Variable K : smooth_compact_set (hNX k) (Full k).
Hypotheses (hMeas : is_measure_measurable_function Leb
  (partial_function_total (fun w : XT k => (rho w : real_line_metric R))))
  (hSum : is_measure_summable Leb (real_total_integrand rho))
  (hOff : forall w, ~smooth_compact_carrier K w -> rho w=0).
Variables (Psi : E m->E N) (J : E m->Hom (E m) (E N)).
Hypotheses (hLip : @is_metric_lipschitz R (XT m) (XT N) (Full m) Psi)
  (hJ : is_norm_class_one_field (NX m) (NX N) (Full m) Psi J).
Local Notation hLocal := (@metric_lipschitz_is_local R (XT m) (XT N) (Full m) Psi hLip).
Local Notation Push := (@CurrentFlatLipschitzPushforward.value R h2 m N k
  (Full m) (Full N) (hFull m) (hFull N) Psi (fun _ _=>Logic.I) hLocal).
Variable S : C m.
Hypothesis hS : F m S.
Hypothesis hAction : forall psi : D m,
  is_measure_integral Leb (real_total_integrand (fun w=>rho w * pairing vertical (tv m psi (G w)))) (ev m S psi)%:E.

(** Source for [slice_transverse_vertical_transport]: the chart
    action before conversion to Hausdorff measure in Federer 4.3.11,
    p. 449. Here J is the actual class-one differential. *)
Theorem slice_transverse_vertical_transport (psi : D N) :
  is_measure_integral Leb (real_total_integrand
    (fun w=>rho w*pairing (exterior_power_map (hom_as_linear (hom_comp (J (G w)) j)) k top)
      (tv N psi (Psi (G w))))) (ev N (Push S hS) psi)%:E.
Proof.
have [xi [hG [hXi hI]]] := @slice_transverse_vertical_current_image R h2 n k rho z K hMeas hSum hOff.
pose T := @compact_summable_multivector_current R h2 k k (Full k) (hFull k) xi.
pose hT := @current_lipschitz_lebesgue_action_density_flat R h2 k k (Full k) (hFull k) xi.
pose hG0 := @metric_lipschitz_is_local R (XT k) (XT m) (Full k) G hG.
pose V := @CurrentFlatLipschitzPushforward.value R h2 k m k (Full k) (Full m) (hFull k) (hFull m)
  G (fun _ _=>Logic.I) hG0 T hT.
pose hV := (@CurrentFlatLipschitzPushforward.laws R h2 k m k (Full k) (Full m) (hFull k) (hFull m)
  G (fun _ _=>Logic.I) hG0 T hT).1.
have eS : S=V.
  apply: (@current_values_extensional R h2 m k (Full m) (hFull m))=> chi.
  exact: (EFin_inj (measure_integral_unique (hAction chi) (hI chi))).
pose F0 w := Psi (G w).
have hF : @is_metric_lipschitz R (XT k) (XT N) (Full k) F0.
  have [a [ha hA]] := hG.
  have [b [hb hB]] := hLip.
  exists (b*a); split; first exact: mulr_gt0 hb ha.
  split; first exact: ltW (mulr_gt0 hb ha).
  move=> u v _ _.
  have h := le_trans (hB.2 (G u) (G v) Logic.I Logic.I)
    (ler_wpM2l (ltW hb) (hA.2 u v Logic.I Logic.I)).
  by move: h; rewrite mulrA.
pose hF0 := @metric_lipschitz_is_local R (XT k) (XT N) (Full k) F0 hF.
have ePush : Push S hS = @CurrentFlatLipschitzPushforward.value R h2 k N k (Full k) (Full N) (hFull k) (hFull N)
    F0 (fun _ _=>Logic.I) hF0 T hT.
  rewrite (@current_flat_lipschitz_pushforward_congruence R h2 m N k (Full m) (Full N) (hFull m) (hFull N)
    Psi (fun _ _=>Logic.I) hLocal S V hS hV eS).
  have e := @current_flat_lipschitz_pushforward_composition R h2 k m N k (Full k) (Full m) (Full N)
    (hFull k) (hFull m) (hFull N) G Psi (fun _ _=>Logic.I) (fun _ _=>Logic.I) hG0 hLocal T hT.
  rewrite -e.
  exact: (@current_flat_lipschitz_pushforward_data_independent R h2 k N k (Full k) (Full N) (hFull k) (hFull N)
    F0 _ _ _ _ T hT hT).
have eG : G=(fun w : E k=>i z+j w).
  apply: funext=> w.
  have h := @euclidean_block_linear_decomposition R n k (G w).
  change (G w = i (split (G w)).1+j (split (G w)).2) in h.
  by rewrite euclidean_block_joinK in h.
have hJb := @norm_finite_linear_bounded R (E k) (E m) (NX k) (NX m) (hNX k) (hNX m)
  k (@coordinate_basis R k) (@coordinate_basisP R k) j.
have hGdiff w : has_norm_differential (NX k) (NX m) (Full k) G w j.
  rewrite eG; exact: (@norm_differential_affine_left R (E k) (E m) (NX k) (NX m) (hNX k) (hNX m)
    (Full k) j (i z) w (hFull k w Logic.I) hJb).
have hDiff w : has_norm_differential (NX k) (NX N) (Full k) F0 w (hom_comp (J (G w)) j).
  have h := @norm_differential_chain R (E k) (E m) (E N) (NX k) (NX m) (NX N) (hNX k) (hNX m) (hNX N)
    (Full k) (Full m) G Psi w j (J (G w)) (hGdiff w) (norm_class_one_differential hJ Logic.I).
  have e : (fun v=>Full k v /\ Full m (G v))=Full k by apply/seteqP; split=> // v _; split.
  by rewrite e in h.
rewrite ePush.
have h := @current_lipschitz_lebesgue_action R h2 k N k xi F0 hF psi.
apply: (measure_integral_graph_equivalent _ h)=> w t.
rewrite current_lipschitz_lebesgue_action_integrand_graph real_total_integrand_graph.
pose A := hom_comp (J (G w)) j.
have eA : pairing (exterior_power_map (hom_as_linear A) k
    (@compact_summable_multivector_ambient_value R h2 k k (Full k) (hFull k) xi w))
    (tv N psi (F0 w))=rho w*pairing (exterior_power_map (hom_as_linear A) k top) (tv N psi (F0 w)).
  by rewrite hXi linearZ (bilZl (@pairing_bilinear R (E N) R^o k)).
split.
- move=> [B [hB hVal]].
  have e := @norm_differential_unique R (E k) (E N) (NX k) (NX N) (hNX k) (hNX N)
    (Full k) F0 w B A hB (hDiff w).
  by rewrite e eA in hVal.
move=> hVal; exists A; split; first exact: hDiff w.
by rewrite eA.
Qed.
End VerticalTransport.
