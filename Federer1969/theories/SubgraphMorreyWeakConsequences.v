(** Federer (1969), 4.5.15, pp. 510–511. Use the
    sharp weak Sobolev inequality at the lower exponent
    specified there. The weak derivative is the boundary
    density of 4.5.9(30)(III), p. 485. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP NormOpenDomainLaws
  GrassmannAbbreviations EuclideanInnerProduct HilbertFormCompactness InnerNorm InnerMetric
  FiniteCoordinates ExteriorGrading FiniteExteriorPowers ExteriorDeterminant
  CurrentSpaces CurrentBoundary CurrentDensityAction CurrentOpenDensityActionUP
  CurrentDomainTransport CurrentDomainTransportDensityAction
  CurrentCoefficientNorms SmoothCompactSet NormalTopCoefficient SubgraphCurrentStatement
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext EuclideanBallVolume
  MeasureUP MeasureBasic MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasurableFunctionUP SummableRealFunctionUP SummableRealNormed
  ScalarCountableEmbedding TotalScalarLpUP TotalScalarMeasurability PartialFunctionUP PartialFunctionBasic
  RealPower RealPowerContinuity RealMetricBackground MeasurableFiniteRealParts TopologicalBorel
  SubgraphCurrentHead SubgraphWeakSubcritical SubgraphMorreyWeakGradient
  SubgraphMorreyHigherDimensionalTheorem SubgraphMorreyCriticalPowers
  SubgraphMorreySobolevExponent SubgraphMorreyLpFromPower SubgraphSmoothingFunction.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SubgraphMorreyWeakConsequences.
Variables (R : realType) (h2 : (1+1:R)!=0) (k : nat).
Local Notation n := (k.+2).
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
Local Notation hB := (@normal_top_base_interior R n).
Local Notation hU := (fun (x : X) (_ : True) => @norm_full_domain_interior R X N x).
Local Notation C := (@current_space R h2 n Full hB n).
Local Notation bd := (@current_boundary R h2 n k.+1 Full hB).
Local Notation VN := (@current_vector_mass R h2 n k.+1).
Local Notation top := (e_lambda (@coordinate_basis R n) (ord_tuple n)).

Variables (K : smooth_compact_set hN Full) (T : C) (f : X -> R) (G : X -> X).
Local Notation KC := (smooth_compact_carrier K).
Local Notation w := (fun x : X => @subgraph_morrey_boundary_gradient R h2 k.+1 (G x)).
Local Notation q := (fun x : X => N (G x)).
Local Notation g := (fun x : X => `|f x| + q x).
Local Notation d := (n%:R : R).
Local Notation eta s := (d * s/(d-s)).
Local Notation coefficient s := (real_power alpha (-d^-1) * s * (d-1)/(d * (d-s))).

Hypotheses (hFoff : forall x, ~ KC x -> f x=0)
  (hGoff : forall x, ~ KC x -> G x=0)
  (hT : @subgraph_current_hypotheses R h2 n T f)
  (hBdry : @is_open_current_density_action R h2 n k.+1 Full hB Leb w (bd T)).

Local Lemma compact_carrier_measure :
  measure_measurable Leb KC /\ Leb KC=(fine (Leb KC))%:E.
Proof.
have hC := smooth_compact_is_compact K.
split.
- exact: (@euclidean_distribution_measure_borel R n _
    (closed_borel_set (compact_closed (@metric_hausdorff R XT) hC))).
- apply/esym/fineK; rewrite (ge0_fin_numE (measure_nonnegative hm _)).
  exact: (@euclidean_distribution_measure_compact_finite R n _ hC).
Qed.

Local Lemma gradient_norm_nonnegative x : 0 <= q x.
Proof. exact: inner_norm_nonnegative. Qed.

Local Lemma supported_gradient_off x : ~ KC x -> q x=0.
Proof.
move=> hx; change (N (G x)=0).
by rewrite (@hGoff x hx) inner_norm0.
Qed.

(** Source for [subgraph_morrey_apply_weak_sobolev]:
    Federer 4.5.15, p. 510, applied to the gradient
    norm as identified in 4.5.9(30)(III), p. 485. *)
Local Lemma subgraph_morrey_apply_weak_sobolev r :
  1 <= r -> total_scalar_lp Leb r%:E q ->
  forall s A, 1 <= s -> s<d ->
    is_measure_integral Leb (real_total_integrand (fun x => real_power (q x) s)) A%:E ->
    exists B : R, 0 <= B /\
      is_measure_integral Leb (real_total_integrand (fun x => real_power `|f x| (eta s))) B%:E /\
      real_power B (eta s)^-1 <= coefficient s * real_power A s^-1.
Proof.
move=> hr hLp s A hs hsn hD.
have [hK hKf] := compact_carrier_measure.
have [a [_ hI]] := @subgraph_morrey_supported_lower_power R XI Leb hm KC _
  1 r q hK hKf ltr01 hr gradient_norm_nonnegative supported_gradient_off hLp.
have eB : (fun x => VN (w x)) = q.
  by apply: funext=> x; rewrite subgraph_morrey_boundary_gradient_mass.
have eP : (fun x => real_power (q x) 1) = q.
  by apply: funext=> x; rewrite real_power_one_exponent ?gradient_norm_nonnegative.
rewrite eP in hI.
have hW : is_measure_summable Leb (real_total_integrand (fun x => VN (w x))).
  by exists a; rewrite eB.
have hP : is_measure_integral Leb (real_total_integrand (fun x => real_power (VN (w x)) s)) A%:E.
  have eS : (fun x => real_power (VN (w x)) s) = (fun x => real_power (q x) s).
    by apply: funext=> x; rewrite subgraph_morrey_boundary_gradient_mass.
  by rewrite eS.
exact: (@federer_4_5_15_subcritical R h2 k K T f w s A hs hsn hFoff hT hBdry hW hP).
Qed.

Local Lemma subgraph_morrey_sobolev_height_power r :
  1 <= r -> total_scalar_lp Leb r%:E q ->
  forall s A, 1 <= s -> s<d -> 0<=A ->
    is_measure_integral Leb (real_total_integrand (fun x => real_power (q x) s)) A%:E ->
    exists B : R, is_measure_integral Leb
      (real_total_integrand (fun x => real_power `|f x| (eta s))) B%:E.
Proof.
move=> hr hLp s A hs hsn _ hD.
have [B [_ [hB' _]]] := @subgraph_morrey_apply_weak_sobolev r hr hLp s A hs hsn hD.
by exists B.
Qed.

(** Source for [federer_4_5_15_subcritical_gradient]:
    the sharp estimate of Federer 4.5.15, p. 510,
    with the vector weak gradient from 4.5.9(30)(III),
    p. 485. Recover the gradient norm from its finite
    positive power by measurable composition,
    2.3.2(4), p. 73. *)
Theorem federer_4_5_15_subcritical_gradient p A :
  1 <= p -> p<d ->
  is_measure_integral Leb (real_total_integrand (fun x => real_power (q x) p)) A%:E ->
  exists B : R, 0 <= B /\
    is_measure_integral Leb (real_total_integrand (fun x => real_power `|f x| (eta p))) B%:E /\
    real_power B (eta p)^-1 <= coefficient p * real_power A p^-1.
Proof.
move=> hp hpn hD.
have hp0 : 0<p := lt_le_trans ltr01 hp.
have hpi : 0 < p^-1 by rewrite invr_gt0.
have hpMeas := real_integrand_measurable_scalar_norm hm hD.1.
have hMax (t : real_line_metric R) : 0 <= Num.max t 0 by rewrite le_max lexx orbT.
have hRoot := @real_power_continuous_comp R (real_line_metric R)
  (fun t => Num.max t 0) p^-1 (@finite_real_positive_part_continuous R) hMax hpi.
have hqMeas := @total_scalar_continuous_operation R XI Leb hm
  (fun x => real_power (q x) p) (fun t => real_power (Num.max t 0) p^-1) hRoot hpMeas.
have eQ : (fun x => real_power (Num.max (real_power (q x) p) 0) p^-1) = q.
  by apply: funext=> x; rewrite (max_l (real_power_nonnegative _ _))
    (@real_power_root_cancel R (q x) p (gradient_norm_nonnegative x) hp0).
change (is_measure_measurable_function Leb
  (total_scalar_function (fun x => real_power (Num.max (real_power (q x) p) 0) p^-1))) in hqMeas.
rewrite eQ in hqMeas.
have [hK hKf] := compact_carrier_measure.
have hFinite : (Leb KC < +oo)%E by rewrite hKf ltry.
have hAbs : is_measure_integral Leb (real_total_integrand (fun x => real_power `|q x| p)) A%:E.
  apply: (measure_integral_graph_equivalent _ hD)=> x z.
  by rewrite !real_total_integrand_graph (ger0_norm (gradient_norm_nonnegative x)).
have hLp := @subgraph_morrey_supported_lp_from_power R XI Leb hm p q KC A
  hp hqMeas hK hFinite supported_gradient_off hAbs.
exact: (@subgraph_morrey_apply_weak_sobolev p hp hLp p A hp hpn hD).
Qed.

(** Source for [federer_4_5_15_critical_height_powers]:
    the first paragraph on p. 511, using the
    subcritical estimate of Federer 4.5.15, p. 510. *)
Theorem federer_4_5_15_critical_height_powers :
  total_scalar_lp Leb d%:E q -> forall p, 1 <= p -> total_scalar_lp Leb p%:E f.
Proof.
move=> hLp.
have hn : 2 <= d by change ((2%:R:R) <= n%:R); rewrite ler_nat.
have hN1 : 1 <= d by change ((1%:R:R) <= n%:R); rewrite ler_nat.
have [hK hKf] := compact_carrier_measure.
have [hF _ _] := hT.
have hf := real_integrand_measurable_scalar_norm hm hF.
exact: (@subgraph_morrey_critical_height_powers R XI Leb hm KC _ d f q hn hK hKf
  hf hFoff supported_gradient_off gradient_norm_nonnegative hLp
  (@subgraph_morrey_sobolev_height_power d hN1 hLp)).
Qed.

(** Source for [federer_4_5_15_supercritical]:
    Federer 4.5.15, p. 511, including his application
    of the subcritical inequality at np/(n+p). *)
Theorem federer_4_5_15_supercritical p :
  d<p -> is_measure_measurable_function Leb (partial_function_total (fun x : XT => (G x : XT))) ->
  total_scalar_lp Leb p%:E q ->
  exists (D : R) (F : X -> R), 0 <= D /\
    is_measure_integral Leb (real_total_integrand (fun x => real_power (g x) p)) D%:E /\
    (forall x, partial_function_graph (subgraph_current_mean f) x (F x)%:E) /\
    (forall a b, `|F a-F b| <=
      real_power 2 (2-(1-d/p)) * real_power (D/alpha) p^-1 / (1-d/p) *
        real_power (N (a-b)) (1-d/p)).
Proof.
move=> hp hMeas hLp.
have hn : 1 <= d by change ((1%:R:R) <= n%:R); rewrite ler_nat.
have [hF hRes _] := hT.
have hf := real_integrand_measurable_scalar_norm hm hF.
have hAct := (subgraph_restriction_density_action T f).1 hRes.
pose P := @current_domain_transport R h2 n Full hB Full (erefl Full) hU n T.
have hA := @current_domain_transport_density_action R h2 n n Full Full hB hU
  (erefl Full) Leb (fun x => f x*:top) T hAct.
have hBd := @current_domain_transport_density_action R h2 n k.+1 Full Full hB hU
  (erefl Full) Leb w (bd T) hBdry.
rewrite current_domain_transport_boundary in hBd.
have hSob := @subgraph_morrey_sobolev_height_power p (le_trans hn (ltW hp)) hLp.
exact: (@subgraph_morrey_from_sobolev R h2 k K f G p hp P
  hFoff hGoff hA hBd hf hMeas hLp hSob).
Qed.
End SubgraphMorreyWeakConsequences.
