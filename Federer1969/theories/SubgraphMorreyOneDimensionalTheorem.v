(** Federer (1969), 4.5.15, p. 511, in dimension one.
    The absolutely continuous form of 4.5.9(30),
    p. 486, supplies the height in Lp. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness InnerNorm InnerMetric
  FiniteCoordinates ExteriorGrading FiniteExteriorPowers ExteriorDeterminant
  CurrentSpaces CurrentBoundary CurrentDensityAction SmoothCompactSet
  RealMetricBackground LocallyAbsolutelyContinuousCurve RealDerivativeRepresentative
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext EuclideanBallVolume
  EuclideanOneCoordinate EuclideanOneNormDifferential EuclideanClosedSupportTubeNorm
  ProjectedThickeningBounds ScalarEuclideanApproximateLimits LebesgueScalarMeasure
  MeasureUP MeasureBasic MeasurePushforward MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasureIntegralBounds MeasureIntegralUniqueness MeasureNonnegativeLowerIntegral
  RealTotalCharacteristicBounds InjectivePushforwardIntegral CovariantMeasureImage MeasureAlmostUP
  MeasurableFunctionUP SummableRealFunctionUP TopologicalBorel TotalScalarLpUP
  PartialFunctionUP PartialFunctionBasic RealPower SubgraphCurrentHead SubgraphMorreyWeakGradient
  SubgraphMorreyCompactLp SubgraphMorreyOneDimensionalLp SubgraphMorreyWeakTheorem.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphMorreyOneDimensionalTheorem.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Local Notation X := (R_n R 1).
Local Notation ip := (@euclidean_inner_productP R 1).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation XT := (real_norm_metric_space hN).
Local Notation XI := (inner_metric_space ip).
Local Notation Leb := (@euclidean_lebesgue_measure R 1).
Local Notation hm := (@euclidean_lebesgue_is_measure R 1).
Local Notation L := (real_line_metric R).
Local Notation mL := (@lebesgue_scalar_measure R).
Local Notation hL := (@lebesgue_scalar_is_measure R).
Local Notation alpha := (@euclidean_unit_ball_volume R 1).
Local Notation Full := (fun _ : X => True).
Local Notation hU := (fun (x : X) (_ : True) => @norm_full_domain_interior R X N x).
Local Notation C := (@current_space R h2 1 Full hU 1).
Local Notation bd := (@current_boundary R h2 1 0 Full hU).
Local Notation top := (e_lambda (@coordinate_basis R 1) (ord_tuple 1)).
Variable K : smooth_compact_set hN Full.
Variable f : X -> R.
Variable G : X -> X.
Local Notation fTop := (fun x : X => f x *: top).
Local Notation w := (fun x : X => @subgraph_morrey_boundary_gradient R h2 0 (G x)).
Local Notation q := (fun x : X => N (G x)).
Local Notation g := (fun x : X => `|f x| + q x).
Local Notation embed := (@euclidean_one_embed R).
Local Notation G1 := (fun t : R => G (embed t) ord0).

(** Source for [federer_4_5_15_one_dimensional_height_powers]:
    the finite height powers for n=1 in Federer
    4.5.15, p. 511. Use the absolutely continuous form of
    4.5.9(30), p. 486, and the oscillation estimate
    of 4.5.9(23), p. 484. The change to a scalar
    coordinate uses 2.6.5, pp. 119–120. *)
Theorem federer_4_5_15_one_dimensional_height_powers (u : R -> R) (M : R) :
  (forall x, ~ smooth_compact_carrier K x -> f x = 0) ->
  is_measure_measurable_function Leb (total_scalar_function f) ->
  is_locally_absolutely_continuous_curve (u : R -> L) ->
  measure_almost_everywhere mL [set t : L | f (embed t) = u t] ->
  measure_almost_everywhere mL [set t : L | real_derivative_representative u t = G1 t] ->
  is_measure_integral Leb (real_total_integrand q) M%:E ->
  forall p, 1 <= p -> total_scalar_lp Leb p%:E f.
Proof.
move=> hOff hf hAC hFu hDer hM p hp.
have hNonneg := @real_total_nonnegative_almost R XI Leb hm q
  (fun x => inner_norm_nonnegative ip (G x)).
have hM0 := @measure_lower_integral_nonnegative R XI Leb hm _ hNonneg.
have eM := measure_lower_integral_unique (measure_lower_integral_specification Leb _) hM.2.2.
rewrite eM lee_fin in hM0.
have hPush : measure_pushforward embed mL = Leb.
  by apply: funext=> A; exact: esym (euclidean_one_embed_measure_preimage A).
have hE := @injective_pushforward_integral_iff R L XI mL hL embed (real_total_integrand q)
  (can_inj (@euclidean_one_embedK R)) M%:E.
rewrite hPush in hE.
have hG1 : is_measure_integral mL (real_total_integrand (fun t => `|G1 t|)) M%:E.
  apply: (measure_integral_graph_equivalent _ (hE.2 hM))=> t z.
  by rewrite precompose_total_integrand_graph !real_total_integrand_graph /comp euclidean_one_norm_coordinate.
have hKC : @compact XI (smooth_compact_carrier K) :=
  (@inner_norm_compact_topology_iff R X (@euclidean_inner_product R 1) ip _).2
    (smooth_compact_is_compact K).
have [c [_ hBound]] := @euclidean_compact_inner_norm_bound R 1 _ hKC.
have hRight t : c < t -> f (embed t) = 0.
  move=> ht; apply: hOff=> hIn.
  have h := hBound (embed t) hIn.
  have e : embed t ord0 = t := @euclidean_one_embedK R t.
  rewrite euclidean_one_norm_coordinate e in h.
  by move: (lt_le_trans (lt_le_trans ht (ler_norm t)) h); rewrite ltxx.
exact: (@subgraph_morrey_one_dimensional_lp R f u G1 K c M p
  hp hf hOff hRight hAC hFu hDer hM0 hG1).
Qed.

Variable p : R.
Hypothesis hp : 1 < p.
Local Notation delta := (1-1/p).

(** Source for [federer_4_5_15_morrey_one_dimensional]:
    the p>1 case of Federer 4.5.15, p. 511.
    The finite height power in dimension one follows
    from 4.5.9(23), p. 484, and (30), p. 486. *)
Theorem federer_4_5_15_morrey_one_dimensional (T : C) (u : R -> R) :
  (forall x, ~ smooth_compact_carrier K x -> f x = 0) ->
  (forall x, ~ smooth_compact_carrier K x -> G x = 0) ->
  @is_current_density_action R h2 1 1 Leb fTop T ->
  @is_current_density_action R h2 1 0 Leb w (bd T) ->
  is_measure_measurable_function Leb (total_scalar_function f) ->
  is_measure_measurable_function Leb (partial_function_total (fun x : XT => (G x : XT))) ->
  is_locally_absolutely_continuous_curve (u : R -> L) ->
  measure_almost_everywhere mL [set t : L | f (embed t) = u t] ->
  measure_almost_everywhere mL [set t : L | real_derivative_representative u t = G1 t] ->
  total_scalar_lp Leb p%:E q ->
  exists (D : R) (F : X -> R), 0 <= D /\
    is_measure_integral Leb (real_total_integrand (fun x => real_power (g x) p)) D%:E /\
    (forall x, partial_function_graph (subgraph_current_mean f) x (F x)%:E) /\
    (forall a b, `|F a-F b| <=
      real_power 2 (2-delta) * real_power (D/alpha) p^-1 / delta *
        real_power (N (a-b)) delta).
Proof.
move=> hOff hGoff hAct hBd hf hGMeas hAC hFu hDer hGp.
have hKc := smooth_compact_is_compact K.
have hK := @euclidean_distribution_measure_borel R 1 _
  (closed_borel_set (compact_closed (@metric_hausdorff R XT) hKc)).
have hFin : (Leb (smooth_compact_carrier K) \is a fin_num)%E.
  rewrite (ge0_fin_numE (measure_nonnegative hm _)).
  exact: (@euclidean_distribution_measure_compact_finite R 1 _ hKc).
have hVal := esym (fineK hFin).
have hQoff x : ~ smooth_compact_carrier K x -> q x = 0.
  by move=> hx; rewrite hGoff // inner_norm0.
have [M hM] := @subgraph_morrey_summable_supported_lp R XI Leb hm p q _ _
  hp hGp hK hVal hQoff.
have hFp := @federer_4_5_15_one_dimensional_height_powers u M
  hOff hf hAC hFu hDer hM p (ltW hp).
have hp' : (1%:R : R) < p := hp.
have h := @federer_4_5_15_morrey_weak_gradient R h2 0 K f G p hp' T
  hOff hGoff hAct hBd hGMeas hFp hGp.
exact h.
Qed.
End SubgraphMorreyOneDimensionalTheorem.
