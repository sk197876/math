(** Federer (1969), 4.5.15, p. 511. The supercritical
    result with the weak gradient supplied as the
    actual Lebesgue density of the boundary. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness InnerNorm InnerMetric
  FiniteCoordinates ExteriorGrading FiniteExteriorPowers ExteriorDeterminant
  CurrentSpaces CurrentBoundary CurrentDensityAction CurrentOpenDensityActionUP
  CurrentCoefficientNorms NormalCurrentsUP SmoothCompactSet
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext EuclideanBallVolume
  MeasureUP MeasureBasic MeasureIntegralUP MeasureDensity MeasurableFunctionUP SummableRealFunctionUP
  ScalarCountableEmbedding RealMetricBackground TotalScalarMeasurability
  TotalScalarLpUP TotalScalarLpClosure LinfinitySequenceEnvelope RealPower
  PartialFunctionUP PartialFunctionBasic TopologicalBorel NormalTopCoefficient SubgraphCurrentHead
  SliceHolderNormalVariation SubgraphMorreyVariation SubgraphMorreyWeakGradient
  SubgraphMorreyCompactLp SubgraphMorreyPowerIntegral SubgraphMorreyTheorem.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphMorreyWeakTheorem.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable j : nat.
Local Notation n := j.+1.
Local Notation X := (R_n R n).
Local Notation ip := (@euclidean_inner_productP R n).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation XT := (real_norm_metric_space hN).
Local Notation XI := (inner_metric_space ip).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation hm := (@euclidean_lebesgue_is_measure R n).
Local Notation alpha := (@euclidean_unit_ball_volume R n).
Local Notation Full := (fun _ : X => True).
Local Notation hU := (fun (x : X) (_ : True) => @norm_full_domain_interior R X N x).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation C := (@current_space R h2 n Full hU n).
Local Notation bd := (@current_boundary R h2 n j Full hU).
Local Notation VN d := (@current_vector_mass R h2 n d).
Local Notation top := (e_lambda (@coordinate_basis R n) (ord_tuple n)).
Variable K : smooth_compact_set hN Full.
Variable f : X -> R.
Variable G : X -> X.
Local Notation fTop := (fun x : X => f x *: top).
Local Notation w := (fun x : X => @subgraph_morrey_boundary_gradient R h2 j (G x)).
Local Notation q := (fun x : X => N (G x)).
Local Notation g := (fun x : X => `|f x| + q x).
Variable p : R.
Hypothesis hp : (n%:R : R) < p.
Local Notation delta := (1-n%:R/p).

(** Source for [federer_4_5_15_morrey_weak_gradient]:
    the p>n estimate in Federer 4.5.15, p. 511,
    with the weak boundary formula of 4.5.9(26), (30),
    pp. 484–486. Compact support gives summability
    by 2.4.14, p. 88. The calculation of gamma uses
    the original Lp triangle law in 2.4.12, p. 87. *)
Theorem federer_4_5_15_morrey_weak_gradient (T : C) :
  (forall x, ~ smooth_compact_carrier K x -> f x = 0) ->
  (forall x, ~ smooth_compact_carrier K x -> G x = 0) ->
  @is_current_density_action R h2 n n Leb fTop T ->
  @is_current_density_action R h2 n j Leb w (bd T) ->
  is_measure_measurable_function Leb (partial_function_total (fun x : XT => (G x : XT))) ->
  total_scalar_lp Leb p%:E f ->
  total_scalar_lp Leb p%:E q ->
  exists (D : R) (F : X -> R), 0 <= D /\
    is_measure_integral Leb (real_total_integrand (fun x => real_power (g x) p)) D%:E /\
    (forall x, partial_function_graph (subgraph_current_mean f) x (F x)%:E) /\
    (forall a b, `|F a-F b| <=
      real_power 2 (2-delta) * real_power (D/alpha) p^-1 / delta *
        real_power (N (a-b)) delta).
Proof.
move=> hOff hGoff hAct hBd hGMeas hFp hGp.
have hp1 : 1 < p.
  apply: (le_lt_trans _ hp).
  by change ((1%:R : R) <= n%:R); rewrite ler_nat.
have hKc := smooth_compact_is_compact K.
have hKf := @euclidean_distribution_measure_compact_finite R n _ hKc.
have hK := @euclidean_distribution_measure_borel R n _
  (closed_borel_set (compact_closed (@metric_hausdorff R XT) hKc)).
have hFin : (Leb (smooth_compact_carrier K) \is a fin_num)%E.
  by rewrite (ge0_fin_numE (measure_nonnegative hm _)).
have hVal := esym (fineK hFin).
have hQoff x : ~ smooth_compact_carrier K x -> q x = 0.
  by move=> hx; rewrite hGoff // inner_norm0.
have hSum := @subgraph_morrey_summable_supported_lp R XI Leb hm p f _ _
  hp1 hFp hK hVal hOff.
have hQsum := @subgraph_morrey_summable_supported_lp R XI Leb hm p q _ _
  hp1 hGp hK hVal hQoff.
have hF := @total_scalar_real_measurable R XI Leb hm f hFp.2.1.
have hTop := @subgraph_morrey_height_density_integrable R h2 j f hF hSum.
have hW := @subgraph_morrey_gradient_density_integrable R h2 j G hGMeas hQsum.
have hFabs := @total_scalar_lp_absolute R XI Leb hm p%:E f hFp.
have hGpAll := @total_scalar_lp_add R XI Leb hm p%:E (fun x => `|f x|) q hFabs hGp.
have hGAll : is_measure_measurable_function Leb (total_scalar_function g) := hGpAll.2.1.
have hGint := scalar_real_integrand_measurable hm hGAll.
have hGpos x : 0 <= g x := addr_ge0 (normr_ge0 _) (inner_norm_nonnegative ip (G x)).
have [D [hD hDInt]] := @subgraph_morrey_power_integral_of_lp R XI Leb hm p g hGpos hGpAll.
have eW : (fun x => `|f x| + VN j (w x)) = g.
  by apply: funext=> x; rewrite subgraph_morrey_boundary_gradient_mass.
have hVar (P : C) :
    @is_open_current_density_action R h2 n n Full hU Leb fTop P ->
    @is_open_current_density_action R h2 n j Full hU Leb w (bd P) ->
    exists hP : @normal_currents_supported_in R h2 n Full hU n K P,
      @slice_holder_normal_variation R h2 n n j Full hU P hP.1 id =
        measure_with_density Leb (real_total_integrand g).
  have eU : hU = hV := Prop_irrelevance _ _.
  move: P; rewrite eU=> P hTP hBP.
  have h := @subgraph_morrey_variation_from_densities R h2 j K P f w hOff hTop hTP hW hBP.
  rewrite eW in h.
  exact: (h hGint).
have [hT hDensity] := hVar T hAct hBd.
have [F [hMean [hHolder _]]] := @subgraph_morrey_supercritical_from_variation
  R h2 j K T hT p hp f hF hSum hOff hAct G hGAll hDensity D hD hDInt.
by exists D,F.
Qed.
End SubgraphMorreyWeakTheorem.
