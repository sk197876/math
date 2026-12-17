(** Federer (1969), 4.3.11, p. 449: the weighted current on one
    vertical level in the coordinate case. Its action is the integral
    transported by the affine inclusion, as in 4.1.25, p. 383. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormFiniteLinearBound NormAffineFibreConstant NormDifferentialDirectional
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct InnerNorm FiniteCoordinates
  ExteriorGrading ExteriorMaps FiniteExteriorPowers AlternatingPairing EuclideanBlockCoordinates EuclideanBlockLinearMaps
  EuclideanLebesgueDimensions RealMetricBackground LipschitzUP LipschitzBasic
  CurrentSpaces CurrentDensityUP CurrentPointEvaluation FlatCurrentsUP SmoothCompactSet CompactSummableMultivectors
  CompactSummableMultivectorAmbient CompactSummableMultivectorDensity CurrentFlatLipschitzPushforwardSealed
  CurrentLipschitzLebesgueAction CurrentLipschitzLebesgueActionDensity CurrentLipschitzLebesgueActionIntegrand
  MeasureIntegralUP MeasureIntegralGraphEquivalence MeasurableFunctionUP SummableRealFunctionUP
  PartialFunctionUP PartialFunctionBasic SliceTopScalarDensity.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section VerticalCurrent.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variables n k : nat.
Local Notation m := (n+k)%N.
Local Notation E d := (R_n R d).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation M d := (real_norm_metric_space (hN d)).
Local Notation Full d := (fun _ : E d=>True).
Local Notation hFull d := (fun (x : E d) (_:True)=>norm_full_domain_interior (N d) x).
Local Notation Leb := (@euclidean_lebesgue_measure R k).
Local Notation D := (@current_test_space R h2 m (Full m) (hFull m) k).
Local Notation ev := (@current_value R h2 m (Full m) (hFull m) k).
Local Notation tv := (@current_test_value R h2 m (Full m) (hFull m) k).
Local Notation C := (@full_current_space R h2 m k).
Local Notation i := (@euclidean_first_injection_map R n k).
Local Notation j := (@euclidean_last_injection_map R n k).
Local Notation join := (@euclidean_block_join R n k).
Local Notation split := (@euclidean_block_split R n k).
Local Notation top := (e_lambda (@coordinate_basis R k) (ord_tuple k)).
Local Notation vertical := (exterior_power_map (hom_as_linear j) k top).
Variables (rho : E k -> R) (z : E n).
Local Notation G := (fun w : E k=>join (z,w)).
Local Notation A := (@compact_summable_multivector_space R h2 k k (Full k) (hFull k)).
Local Notation raw := (@compact_summable_multivector_ambient_value R h2 k k (Full k) (hFull k)).
Local Notation T xi := (@compact_summable_multivector_current R h2 k k (Full k) (hFull k) xi).
Local Notation hFlat xi := (@current_lipschitz_lebesgue_action_density_flat R h2 k k (Full k) (hFull k) xi).
Local Notation hLoc hG := (@metric_lipschitz_is_local R (M k) (M m) setT G hG).
Local Notation S xi hG := (@CurrentFlatLipschitzPushforward.value R h2 k m k
  (Full k) (Full m) (hFull k) (hFull m) G (fun _ _=>Logic.I) (hLoc hG) (T xi) (hFlat xi)).
Variable K : smooth_compact_set (hN k) (Full k).
Hypotheses (hMeas : is_measure_measurable_function Leb
  (partial_function_total (fun w : M k => (rho w : real_line_metric R))))
  (hSum : is_measure_summable Leb (real_total_integrand rho))
  (hOff : forall w, ~smooth_compact_carrier K w -> rho w=0).

(** Source for [slice_transverse_vertical_current_image]: the right
    side of Federer 4.3.11, p. 449, on the coordinate plane.
    The source is the compactly supported scalar current before
    applying the affine inclusion of the last coordinate block. *)
Theorem slice_transverse_vertical_current_image :
  exists (xi : A) (hG : @is_metric_lipschitz R (M k) (M m) setT G),
    raw xi=(fun w=>rho w*:top) /\
    forall psi : D, is_measure_integral Leb (real_total_integrand
      (fun w => rho w * pairing vertical (tv psi (join (z,w))))) (ev (S xi hG) psi)%:E.
Proof.
have [xi [hXi _]] := @slice_top_scalar_density R h2 k (Full k) (hFull k) K rho hMeas hSum hOff.
have hG : G = (fun w : E k=>i z+j w).
  apply: funext=> w.
  have h := @euclidean_block_linear_decomposition R n k (join (z,w)).
  change (join (z,w) = i (split (join (z,w))).1+j (split (join (z,w))).2) in h.
  by rewrite euclidean_block_joinK in h.
have hJ := @norm_finite_linear_bounded R (E k) (E m) (N k) (N m) (hN k) (hN m)
  k (@coordinate_basis R k) (@coordinate_basisP R k) j.
have hDiff w : has_norm_differential (N k) (N m) (Full k) G w j.
  rewrite hG; exact: (@norm_differential_affine_left R (E k) (E m) (N k) (N m) (hN k) (hN m)
    (Full k) j (i z) w (hFull k w Logic.I) hJ).
have hLip : @is_metric_lipschitz R (M k) (M m) setT G.
  have [L [hL hBound]] := hJ.
  exists (L+1); split; first exact: (ltr_wpDl hL ltr01).
  split; first exact: (addr_ge0 hL ler01).
  move=> a b _ _; rewrite !real_norm_metric_distanceE.
  have ea := congr1 (fun F : E k->E m=>F a) hG.
  have eb := congr1 (fun F : E k->E m=>F b) hG.
  have e : G a-G b=j (a-b).
    apply: (etrans (congr2 (fun (x y:E m)=>x-y) ea eb)).
    by rewrite opprD addrACA subrr add0r (linB (hom_linear j)).
  have hB : N m (j (a-b)) <= (L+1)*N k (a-b).
    apply: le_trans (hBound (a-b)) _.
    by rewrite mulrDl mul1r lerDl; exact: (real_seminorm_nonnegative (hN k).1 (a-b)).
  exact: (eq_ind_r (fun v=>is_true (N m v<=(L+1)*N k (a-b))) hB e).
exists xi,hLip; split=> //.
move=> psi.
have h := @current_lipschitz_lebesgue_action R h2 k m k xi G hLip psi.
apply: (measure_integral_graph_equivalent _ h)=> w t.
rewrite current_lipschitz_lebesgue_action_integrand_graph real_total_integrand_graph.
have hR : (pairing (exterior_power_map (hom_as_linear j) k
    (@compact_summable_multivector_ambient_value R h2 k k (Full k) (hFull k) xi w))
    (tv psi (G w))) = rho w*pairing vertical (tv psi (join (z,w))).
  by rewrite hXi linearZ (bilZl (@pairing_bilinear R (E m) R^o k)).
split.
- move=> [B [hB hT]].
  have e := @norm_differential_unique R (E k) (E m) (N k) (N m) (hN k) (hN m)
    (Full k) G w B j hB (hDiff w).
  by rewrite e hR in hT.
- move=> hT; exists j; split; first exact: hDiff w.
  by rewrite hR.
Qed.

(** Source for [slice_transverse_vertical_current]: the original
    flat current on a coordinate fibre of Federer 4.3.11, p. 449. *)
Theorem slice_transverse_vertical_current :
  exists W : C, @is_flat_current R h2 m k (Full m) (hFull m) W /\
    forall psi : D, is_measure_integral Leb (real_total_integrand
      (fun w => rho w * pairing vertical (tv psi (join (z,w))))) (ev W psi)%:E.
Proof.
have [xi [hG [_ hAction]]] := slice_transverse_vertical_current_image.
exists (S xi hG); split=> //.
exact: (@CurrentFlatLipschitzPushforward.laws R h2 k m k (Full k) (Full m) (hFull k) (hFull m)
  G (fun _ _=>Logic.I) (hLoc hG) (T xi) (hFlat xi)).1.
Qed.
End VerticalCurrent.
