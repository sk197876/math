(** Menne (2010), proof of Lemma 3.15(3), p. 393.
    Differentiate the tilt averages at good points. The resulting
    bound on the tangent planes gives the lower bound on the
    projection Jacobian from 3.13. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets functions reals constructive_ereal topology normedtype.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  FiniteCoordinates InnerMetric InnerNorm HilbertFormCompactness NormMetric
  Hom EuclideanHomOperator EuclideanRectangularAdjoint
  EuclideanProjectionMetric EuclideanProjectionSpace OrthogonalInjectionSpaces
  MetricSubsetBackground MetricClosedBalls EuclideanClosedBallCompact
  RealMetricBackground TopologicalProductMaps CompactSupportFunctionUP
  MetricDensities AdmissibleDeformationRectifiableLocal
  MeasureUP MeasureBasic MeasureAlmostUP MeasureAlmostBasic
  MeasureDensity MeasurePushforward RadonMeasureUP SummableRealFunctionUP
  MeasureCountableAdditivity NonnegativeSum NonnegativeSumScale TopologicalBorel.
From Allard Require Import AllardGrassmann AllardVarifolds AllardRectifiableSeries
  AllardRectifiableStructure AllardDisintegration
  AllardLocalVarifolds AllardLocalVarifoldOpenRestriction AllardCompactnessStatement
  AllardLocalIntegralCut AllardLocalWeightRegularity AllardRectifiableDisintegration
  AllardHomInnerProduct.
From Menne2010 Require Import MultilayerStatements ApproximationStatement.
From Menne2012 Require Import Approximation315Borel DefectGoodPlaneTilt
  DefectGoodSetTilt DefectGoodJacobianBound DefectProjectionJacobian
  Approximation315CoareaCompact.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory numFieldTopology.Exports.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section Approximation315JacobianBound.
Variables (R : realType) (n m : nat).
Local Notation E := (R_n R (n+m)).
Local Notation IP := (@euclidean_inner_productP R (n+m)).
Local Notation X := (inner_metric_space IP).
Local Notation XN := (real_norm_metric_space (inner_norm_real_norm IP)).
Local Notation GB := (grassmann_bundle R (n+m) n).
Local Notation GA := (projection_grassmann R (n+m) n).
Local Notation point := (@grassmann_bundle_point R (n+m) n).
Local Notation Ball := (@metric_closed_ball R X).
Variable p : orthogonal_projection_metric_space R (n+m) n.
Local Notation P := (hom_of_linear (euclidean_projection_linear p)).
Variable T : GA.
Hypothesis projection_T :
  hom_comp (euclidean_rectangular_adjoint P) P = (set_val T : Hom E E).
Variable U : set X.
Local Notation G := (@metric_subset R GB (point @^-1` U)).
Variable V : set G -> \bar R.
Local Notation mu := (@local_varifold_weight R (n+m) n U V).
Local Notation nu := (@menne_3_15_local_jacobian_measure R (n+m) n p U V).
Local Notation cut K := (@allard_local_base_cut R (n+m) n U V K).
Local Notation tilt := (@menne_local_tilt R n m T U V).
Local Notation beta := (fun S : GA => menne_tilt_weight T ((0 : X),S)).
Variables (eps : R).
Local Notation c := (1-n%:R*eps^+2).

(** Source for [menne_3_15_jacobian_compact_lower]: Menne (2010),
    proof of Lemma 3.15(3), p. 393. An upper bound on the tilt averages
    at each point of positive upper density gives c μ ≤ ν on the
    inside of the compact cut. *)
Theorem menne_3_15_jacobian_compact_lower (K O B : set X) :
  open U -> is_local_integral_varifold V -> compact K -> K `<=` U ->
  open O -> O `<=` K -> B `<=` O -> 0 <= eps -> 0 < c ->
  (forall x, B x -> (0 < upper_metric_density n mu x)%E ->
    exists d : R, 0 < d /\ forall t, 0 < t < d ->
      (tilt (Ball x t) <= eps%:E * mu (Ball x t))%E) ->
  (c%:E * mu B <= nu B)%E.
Proof.
move=> open_U integral_V compact_K K_U open_O O_K B_O eps0 c0 small_tilt.
have varifold_V := integral_V.1.
pose VK := cut K.
pose muK := varifold_weight VK.
have integral_K := allard_local_integral_cut open_U compact_K K_U integral_V.
have rectifiable_K := integral_varifold_rectifiable integral_K.
have [measure_K radon_K] := allard_3_1 integral_K.1.
have B_K : B `<=` K := subset_trans B_O O_K.
have weight_cut S : S `<=` K -> muK S = mu S.
  move=> S_K; rewrite /muK /VK allard_local_base_cut_weight.
  by rewrite (setIidl S_K).
have tilt_cut S : S `<=` K -> menne_tilt_measure T VK S = tilt S.
  move=> S_K.
  rewrite /VK /menne_local_tilt /menne_tilt_measure /measure_pushforward.
  apply: (@allard_local_base_cut_density_agreement R (n+m) n U V K
    (point @^-1` S) (real_total_integrand (menne_tilt_weight T))
    varifold_V compact_K K_U).
  by move=> z hz; exact: S_K _ hz.
have beta_test : compactly_supported_continuous_functions beta.
  split.
  - have pairing : continuous (fun S : GA => ((0 : X), S) : GB).
      have identity : continuous (fun S : GA => S) by move=> S; exact: cvg_id.
      exact: (@topological_pair_continuous GA X GA _ _ (@cst_continuous GA X 0) identity).
    move=> S.
    exact: (continuous_comp (@pairing S) (@menne_tilt_weight_continuous R n m T _)).
  - exact: (@subclosed_compact GA (@real_function_support R GA beta) setT
      (@real_function_support_closed R GA beta) (@projection_grassmann_compact R (n+m) n)
      (subsetT _)).
have beta_nonnegative S : 0 <= beta S by exact: inner_norm_nonnegative.
pose positive_density := [set x : X | (0 < upper_metric_density n muK x)%E].
have positive_ae : measure_almost_everywhere muK positive_density.
  have density := allard_3_5_1_a_only_if rectifiable_K.
  apply: (measure_almost_everywhere_mono measure_K _ density).
  move=> x [[a [a0 graph]] _].
  have [upper _] := (@metric_density_graph R XN n muK x a%:E).1 graph.
  change ((0 < @upper_metric_density R XN n muK x)%E).
  by rewrite upper lte_fin.
have comparison x : (B `&` positive_density) x -> exists d : R, 0 < d /\
    forall t, 0 < t < d ->
      varifold_ball_integral VK x t (fun z : GB => beta z.2)
        <= eps * fine (muK (Ball x t)).
  move=> [Bx posx].
  have [d [d0 ball_O]] := open_set_small_closed_balls open_O (B_O x Bx).
  have [upper _] := @metric_densities_local_congr R X n muK mu x d d0
    (fun s hs => weight_cut _ (subset_trans (ball_O s (andP hs).2) O_K)).
  have pos_mu : (0 < upper_metric_density n mu x)%E by rewrite -upper.
  have [b [b0 bound]] := small_tilt x Bx pos_mu.
  exists (Num.min d b); split; first by rewrite lt_min d0 b0.
  move=> t; rewrite lt_min=> /andP [t0 /andP [td tb]].
  have ball_K := subset_trans (ball_O t td) O_K.
  have h := bound t (introT andP (conj t0 tb)).
  rewrite -(weight_cut _ ball_K) -(tilt_cut _ ball_K) in h.
  have integral := @allard_tilt_weight_ballE R n (n+m) VK beta x t
    integral_K.1 beta_test beta_nonnegative.
  change (fine (menne_tilt_measure T VK (Ball x t)) =
    varifold_ball_integral VK x t (fun z : GB => beta z.2)) in integral.
  rewrite -integral.
  have finite : muK (Ball x t) \is a fin_num.
    rewrite (ge0_fin_numE (measure_nonnegative measure_K _)).
    exact: (@radon_compact_finite R X muK radon_K (Ball x t)
      (@euclidean_closed_metric_ball_compact R (n+m) x t)).
  rewrite -(fineK finite) -EFinM in h.
  have rhs0 : 0 <= eps * fine (muK (Ball x t)).
    exact: mulr_ge0 eps0 (fine_ge0 (measure_nonnegative measure_K _)).
  by case: (menne_tilt_measure T VK (Ball x t)) h=> [y||] //=; rewrite lee_fin.
have good := @menne_good_plane_tilt R n (n+m) VK (B `&` positive_density)
  beta eps (leq_addr m n) rectifiable_K beta_test comparison.
have no_density : VK (point @^-1` (~` positive_density)) = 0%E := positive_ae.
have operator_good : measure_almost_everywhere_on VK (point @^-1` B)
    [set z | euclidean_operator_norm ((set_val z.2 : Hom E E) -
        hom_comp (euclidean_rectangular_adjoint P) P) <= eps].
  apply: (measure_null_subset (varifold_measure integral_K.1) _
    (measure_null_union (varifold_measure integral_K.1) good no_density)).
  move=> z [Bz not_good]; case: (pselect (positive_density z.1))=> hz.
  - left; split; first by split.
    move=> beta_bound; apply: not_good.
    rewrite /= projection_T.
    exact: le_trans (allard_2_2_norm_comparison IP IP
      (@coordinate_basisP R (n+m)) _).1 beta_bound.
  - by right.
have lower := @menne_defect_jacobian_good_lower R n (n+m) P
  (orthogonal_projection_map_projection p) VK B eps integral_K.1 eps0 c0
  operator_good B (@subset_refl X B).
change (is_true (c%:E * muK B <= menne_defect_jacobian_measure P VK B)%E) in lower.
rewrite (weight_cut B B_K) /VK in lower.
by rewrite (@menne_3_15_local_jacobian_cut R (n+m) n p U V K B varifold_V compact_K K_U B_K) in lower.
Qed.

(** Source for [menne_3_15_jacobian_lower]: Menne (2010), proof of
    Lemma 3.15(3), p. 393. The compact bounds sum to the same
    comparison on Borel subsets of the original good set. *)
Theorem menne_3_15_jacobian_lower (B : set X) :
  open U -> is_local_integral_varifold V -> borel_set B -> B `<=` U ->
  0 <= eps -> 0 < c ->
  (forall x, B x -> (0 < upper_metric_density n mu x)%E ->
    exists d : R, 0 < d /\ forall t, 0 < t < d ->
      (tilt (Ball x t) <= eps%:E * mu (Ball x t))%E) ->
  (c%:E * mu B <= nu B)%E.
Proof.
move=> open_U integral_V borel_B B_U eps0 c0 small_tilt.
have [K [O [F [K_laws O_laws F_laws disjoint_F cover_B]]]] :=
  @menne_3_15_compact_partition R (n+m) U B open_U borel_B B_U.
have measure_mu := allard_local_weight_is_measure integral_V.1.
have [measure_nu borel_nu] := @menne_3_15_local_jacobian_measure_laws
  R (n+m) n p U V integral_V.1.
have sum_mu : mu B = nonnegative_sum setT (fun i => mu (F i)).
  rewrite cover_B.
  apply: (measure_sequence_disjoint_additivity measure_mu _ disjoint_F)=> i.
  exact: (allard_local_weight_borel_measurable integral_V.1 (F_laws i).1).
have sum_nu : nu B = nonnegative_sum setT (fun i => nu (F i)).
  rewrite cover_B.
  exact: (measure_sequence_disjoint_additivity measure_nu
    (fun i => borel_nu (F i) (F_laws i).1) disjoint_F).
have scaled_sum := @nonnegative_sum_scale R nat setT (fun i => mu (F i)) c
  (ltW c0) (fun i _ => measure_nonnegative measure_mu (F i)).
rewrite sum_mu sum_nu -scaled_sum.
apply: nonnegative_sum_mono=> i _.
apply: (@menne_3_15_jacobian_compact_lower (K i) (O i) (F i) open_U integral_V
  (K_laws i).1 (K_laws i).2 (O_laws i).1 (O_laws i).2 (F_laws i).2.1 eps0 c0).
by move=> x Fx; exact: small_tilt x ((F_laws i).2.2 x Fx).
Qed.

End Approximation315JacobianBound.
