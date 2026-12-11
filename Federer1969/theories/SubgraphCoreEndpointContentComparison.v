(** Federer (1969), 4.5.9(5), pp. 492–493. The selected projected
    boundary mass bound controls the ambient content, hence the
    positive upper content density implies positive upper variation. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology ring lra.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric NormOpenDomainLaws NormalTopSlab
  EuclideanLebesgueDimensions EuclideanClosedBallVolume
  EuclideanProductCoefficient EuclideanCharacteristicCurrent
  CurrentBoundary CurrentMassSealed MetricClosedBalls MetricDensities
  MeasureRestriction MeasureUP MeasureBasic MeasureSplit
  MeasurableFunctionUP SummableRealFunctionUP NonnegativeSum RealPower
  HausdorffMeasure HausdorffLengthUP HausdorffDiameterCost
  HausdorffSubcriticalMetricDensity MetricScaleEnvelope
  GaussGreenExteriorNormal SubgraphCurrentHead SubgraphCoreRelativeBallGeometry
  SubgraphCoreEndpointProjectionSet SubgraphCoreEndpointDensity
  SubgraphCorePerimeterFivefold SubgraphCorePerimeterCover
  SubgraphCoreEndpointCylinderGeometry SubgraphCoreEndpointContentDensity.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [subgraph_core_endpoint_projected_ball]: the literal
    set p[D intersect U(a,s)] minus N in Federer 4.5.9(5), p. 492. *)
Definition subgraph_core_endpoint_projected_ball (R : realType) n
    (f : R_n R n -> R)
    (N : set (inner_metric_space (@euclidean_inner_productP R n)))
    (a : R_n R (n+1)) (s : R) :=
  ((@normal_top_projection R n) @`
    ((@subgraph_core_endpoint_set R n f) `&`
      [set y | inner_norm (@euclidean_inner_productP R (n+1)) (y-a) < s]))
    `\` N.

Section SubgraphCoreEndpointContentComparison.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable k : nat.
Local Notation m := k.+1.
Local Notation n := k.+2.
Local Notation H d := (@euclidean_inner_productP R d).
Local Notation X := (inner_metric_space (H (n+1))).
Local Notation Z := (inner_metric_space (H n)).
Local Notation p := (@normal_top_projection R n).
Local Notation NX := (inner_norm (H (n+1))).
Local Notation L := (@euclidean_lebesgue_measure R n).
Local Notation hL := (euclidean_lebesgue_is_measure R n).
Local Notation Full := (fun _ : Z => True).
Local Notation hFull := (fun (x : Z) (_ : True) =>
  @norm_full_domain_interior R (R_n R n) (inner_norm (H n)) x).
Local Notation Char V hV := (@euclidean_characteristic_current R h2 n V hV).
Local Notation bd := (@current_boundary R h2 n m Full hFull).
Local Notation M := (@CurrentMass.value R h2 n m Full hFull).
Local Notation phi := (@hausdorff_scale_measure R X n +oo).
Variable f : R_n R n -> R.
Variable N : set Z.
Local Notation E := (subgraph_current_jump f).
Local Notation D := (@subgraph_core_endpoint_set R n f).
Local Notation lo := (subgraph_current_lower f).
Local Notation hi := (subgraph_current_upper f).
Local Notation Q s := ([set x : Z | s <= f x]).
Local Notation P a s := (@subgraph_core_endpoint_projected_ball R n f N a s).
Hypothesis hF : is_measure_measurable_function L (real_total_integrand f).
Hypothesis hN : N `<=` E.
Hypothesis hHN : hausdorff_measure m N = 0%E.
Hypothesis hNormals : forall b, (E `\` N) b -> exists u : Z,
  forall s : R, (lo b < s%:E < hi b)%E ->
    @is_gauss_green_exterior_normal R n (Q s) b u.

(** Source for [subgraph_core_endpoint_content_ball_bound]: the
    bound by a dimension-dependent multiple of the selected
    projected perimeter times the radius, before using 4.2.1
    in the last display on p. 493. *)
Theorem subgraph_core_endpoint_content_ball_bound :
  exists C : R, 0 < C /\ forall (a : X) (r s : R),
  0 < r -> r < s < 2 * r -> forall hP : measure_measurable L (P a s),
  (phi (D `&` metric_closed_ball a r) <= C%:E *
    (r%:E * M (bd (Char (P a s) hP))))%E.
Proof.
pose t := (1/3:R).
have ht : 0 < t by rewrite /t divr_gt0 ?ltr0n.
have htHalf : t < 1 / 2 by rewrite /t; lra.
pose q := real_power (t^-1) ((n%:R)^-1).
have hq : 0 < q.
  apply: real_power_strictly_positive; by rewrite invr_gt0.
pose b := 10 * q.
have hb : 0 < b by rewrite /b mulr_gt0 ?ltr0n.
pose A := euclidean_product_upper_coefficient R 1 m * (2 + 2 * b) *
  (hausdorff_normalisation R m * 2^+m).
have hA : 0 < A.
  have hTwo : 0 < (2:R) by rewrite ltr0n.
  have hSum := addr_gt0 hTwo (mulr_gt0 hTwo hb).
  exact: mulr_gt0
    (mulr_gt0 (euclidean_product_upper_coefficient_positive R 1 m) hSum)
    (mulr_gt0 (hausdorff_normalisation_positive R m) (exprn_gt0 m hTwo)).
pose K := @subgraph_core_perimeter_fivefold_constant R k t.
have hK : 0 < K := @subgraph_core_perimeter_fivefold_constant_positive R k t ht.
exists (A * K); split; first exact: mulr_gt0 hA hK.
move=> a r s hr /andP [hrs hs2] hP.
pose V := P a s.
pose U := [set y : X | NX (y-a) < s].
have hOpen := @subgraph_core_norm_ball_open R (n+1) a s.
have hUpper x : V x ->
    (t%:E < upper_metric_density n (measure_restrict L V) x)%E.
  move=> hx.
  have h := @subgraph_core_endpoint_projected_upper_density R m f U N
    hF hOpen hN hNormals x hx.
  apply: lt_le_trans _ h; by rewrite lte_fin.
have eDist y : mdist a y = NX (y-a).
  by rewrite inner_metric_distanceE -[a-y]opprB inner_normN.
have hBase : V `<=` metric_closed_ball (p a : Z) (2 * r).
  move=> x [[y [_ hy] <-] _].
  have hD := (@subgraph_core_endpoint_projection_distance R n a y).1.
  change (is_true (NX (y-a) < s)) in hy.
  rewrite eDist in hD.
  exact: le_trans hD (ltW (lt_trans hy hs2)).
have hFinite : (L V < +oo)%E.
  apply: le_lt_trans (@measure_mono R Z L hL _ _ hBase) _.
  by rewrite euclidean_closed_ball_normalized_volume
    ?mulr_ge0 ?ler0n ?ltW // ltry.
have [I [rho [hCount [hIV [hCross [hCover hCost]]]]]] :=
  @subgraph_core_perimeter_level_cover R h2 k V hP t hFinite ht htHalf hUpper.
have hR i : I i -> 0 < 5 * rho i <= b * r.
  move=> hi; have [hiR hFrac] := hCross i hi.
  have h2r : 0 < 2 * r by rewrite mulr_gt0 ?ltr0n.
  have h := @subgraph_core_perimeter_level_radius_bound R k V (p a) i
    (2*r) (rho i) t h2r hiR ht hBase hFrac.
  have e : 5 * (q * (2 * r)) = b * r by rewrite /b; ring.
  apply/andP; split; first by rewrite mulr_gt0 ?ltr0n.
  by rewrite -e.
have hContent := @subgraph_core_endpoint_vertical_ball_content R n m
  a V r b I (fun i => 5 * rho i) hr hb hCount hR hCover.
have eDeg : (m+1)%N = n by rewrite addn1.
rewrite eDeg in hContent.
have eCoeff : euclidean_product_upper_coefficient R 1 m * ((2 + 2 * b) * r) *
    (hausdorff_normalisation R m * 2^+m) = A * r by rewrite /A; ring.
rewrite eCoeff in hContent.
have hNull := @subgraph_core_endpoint_vertical_preimage_null R n m N hHN.
rewrite eDeg in hNull.
have hSub : D `&` metric_closed_ball a r `<=`
    ((p @^-1` V) `&` metric_closed_ball a r) `|` (p @^-1` N).
  move=> y [hy hyB].
  case: (pselect (N (p y)))=> hyN; first by right.
  have hY : U y.
    change (is_true (mdist a y <= r)) in hyB.
    rewrite eDist in hyB; exact: le_lt_trans hyB hrs.
  left; split; last exact hyB.
  split; last exact hyN.
  by exists y; split.
have hmPhi : is_measure phi := @metric_scale_envelope_measure R X
  (@nonempty_metric_sets R X) (fun z => val z)
  (fun z => hausdorff_diameter_cost n (val z)) +oo%E
  (fun z => hausdorff_diameter_cost_nonnegative _ _).
have hD := @measure_binary_cover R X phi hmPhi _ _ _ hSub.
rewrite hNull adde0 in hD.
have hAr : (0 <= (A * r)%:E)%E by rewrite lee_fin mulr_ge0 ?ltW.
apply: le_trans hD _; apply: le_trans hContent _.
have hMass := lee_wpmul2l hAr hCost.
fold K in hMass.
rewrite (EFinM A r) -!muleA [(r%:E * (K%:E * _))%E]muleCA in hMass.
rewrite (EFinM A r) (EFinM A K) -!muleA.
exact hMass.
Qed.

(** Source for [subgraph_core_endpoint_content_zero_density]: L is
    contained in M in Federer 4.5.9(5), p. 493, in n>1. A selected
    radius bound with vanishing normalized slack is sufficient. *)
Theorem subgraph_core_endpoint_content_zero_density (a : X)
    (mu : set X -> \bar R) :
  is_measure mu ->
  (forall r : R, 0 < r -> exists s : R, r < s < 2*r /\
    exists hP : measure_measurable L (P a s),
      (r%:E * M (bd (Char (P a s) hP)) <=
       mu (metric_closed_ball a (2*r)) + (r^+n.+1)%:E)%E) ->
  upper_metric_density n mu a = 0%E ->
  upper_metric_density n (measure_restrict phi D) a = 0%E.
Proof.
move=> hm hSelect hZero.
have [C [hC hBound]] := subgraph_core_endpoint_content_ball_bound.
have hmPhi : is_measure phi := @metric_scale_envelope_measure R X
  (@nonempty_metric_sets R X) (fun z => val z)
  (fun z => hausdorff_diameter_cost n (val z)) +oo%E
  (fun z => hausdorff_diameter_cost_nonnegative _ _).
have hmD := measure_restrict_is_measure hmPhi D.
apply: (@subgraph_core_zero_density_of_ball_comparison_slack R X n
  (measure_restrict phi D) mu a C 2 hmD hm hC _ _ hZero).
- by rewrite ltr0n.
move=> r hr; have [s [hs [hP hS]]] := hSelect r hr.
have hNonneg : (0 <= C%:E)%E by rewrite lee_fin ltW.
exact: le_trans (hBound a r s hr hs hP) (lee_wpmul2l hNonneg hS).
Qed.
End SubgraphCoreEndpointContentComparison.
