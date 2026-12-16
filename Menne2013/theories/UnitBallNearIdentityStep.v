(** Menne (2013), Theorem 3.2, p. 722. Compute one iterate of
    the near-identity Dirichlet equation using Giusti's Laplace
    solution operator for the original divergence load. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions InnerMetric InnerNorm InnerNormTopologyAdapters InnerNormedTopology
  HilbertFormCompactness RealNormUP NormMetric RealMetricBackground CoveringFamilyUP MetricClosedBalls
  CurrentMapDifferential SymmetricForms SymmetricOperatorNorm EllipticSystemForms EllipticTestExtension
  NormOpenDomainLaws BorelFunctionUP MeasureUP MeasureRestriction MeasureIntegralUP
  PartialFunctionBasic MeasurableFunctionUP SummableRealFunctionUP EllipticL2 ExtendedPositivePower
  MeasureIntegralGraphEquivalence FiniteLpLowerLimitFiniteness
  MeasurableGraphEquivalence MeasurableNormSuperlevels PartialFunctionPostcomposition TotalScalarMeasurability
  TotalScalarLpUP TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP RealPower.
From GT2001 Require Import PotentialLpHolder.
From Giusti2003 Require Import StampacchiaClosedBallRestriction BoundaryDivergenceCoefficientFlux
  DirichletDivergenceData DirichletBallDivergenceInterpolation.
From Menne2013 Require Import NearIdentityLoadNorm.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section UnitBallNearIdentityStep.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation op := (symmetric_operator_norm GH.1 (fun t : R^o => `|t|)).
Local Notation E := (inner_metric_space hX).
Local Notation HT := (inner_metric_space hH).
Local Notation HN := (real_norm_metric_space GH).
Local Notation RT := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation ball := [set x : E | NX (x-(0:E)) < 1].
Local Notation nu := (measure_restrict Leb ball).
Local Notation hm := (measure_restrict_is_measure hLeb ball).
Local Notation Closed := (@metric_closed_ball R E (0:E) 1).
Local Notation Mu := (measure_restrict Leb Closed).
Local Notation M f := (is_measure_measurable_function nu (partial_function_total (f : E -> HT))).
Local Notation Int f a := (is_measure_integral nu (real_total_integrand f) a%:E).
Local Notation D U f := (@current_map_differential R m k U f).
Local Notation Len f := (fun x : E => NH (f x)).
Local Notation Sq f := (fun x : E => (NH (f x))^+2).
Local Notation power f p := (fun x : E => real_power (NH (f x)) p).
Local Notation N p := (finite_total_scalar_lp_norm nu p%:E).
Local Notation L p := (total_scalar_lp nu p%:E).

Local Notation packet g := (@giusti_10_57_divergence_data R n k (0:E) 1 g).

Theorem menne_3_2_unit_ball_dirichlet_iteration p : 2 <= p ->
  exists K : R, 0 < K /\
  forall (A0 : A) (a : X -> A) (F g : X -> H) b delta,
    0 <= delta -> (forall x, ball x -> (op (A0-a x)%R <= delta%:E)%E) ->
    (forall v w, is_borel_function (fun x : E => (elliptic_form_value (a x) v w : RT))) ->
    M F -> Int (Sq F) b -> M g -> L p (Len F) -> L p (Len g) ->
    let load x := g x + @giusti_10_42_divergence_flux R m k (A0-a x) (F x) in
    exists P : packet load,
      L p (Len (divergence_gradient P)) /\
      N p (Len (divergence_gradient P)) <= K*(N p (Len g)+delta*N p (Len F)).
Proof.
move=> hp.
have [J [hJ hSolve]] := @giusti_10_15_unit_ball_laplace_divergence_gradient R n k p hp.
pose K := 1+real_power J p^-1.
exists K; split; first by rewrite /K ltr_pwDl ?real_power_nonnegative.
move=> A0 a F g b delta hDelta hA hB hF hb hG hFp hGp load.
have [hLoad [hLp hBound]] := @menne_3_2_corrected_load_norm R n k ball p delta A0 a F g b
  hDelta hA hB hF hb hG hFp hGp.
have eB : ball = metric_open_ball (0:E) 1.
  apply/seteqP; split=> x; by rewrite /metric_open_ball /= metric_sym inner_metric_distanceE.
have eMu : Mu=nu by rewrite eB; exact: (@giusti_10_63_closed_ball_restricted_measure R m (0:E) 1 ltr01).
have hLoadM : is_measure_measurable_function Mu (partial_function_total (load : E -> HN)).
  rewrite eMu.
  exact: (@elliptic_inner_norm_measurable R E nu H dot hH _ hm hLoad).
have hPower : is_measure_integral Mu (real_total_integrand (power load p))
    (real_power (N p (Len load)) p)%:E.
  rewrite eMu.
  have h := @nonnegative_total_lp_power_integral R E nu hm p _ hLp (fun x => inner_norm_nonnegative hH _).
  apply: (measure_integral_graph_equivalent _ h)=> x z.
  by rewrite real_total_integrand_graph /extended_positive_power.
have [P [u [hu /andP [hu0 huB]]]] := hSolve load _ hLoadM hPower.
pose H1 := divergence_gradient P.
have hM1 : is_measure_measurable_function nu (total_scalar_function (Len H1)).
  have hM := (divergence_gradient_quadratic P).1.
  have hN := @elliptic_inner_norm_measurable R E nu H dot hH _ hm hM.
  apply: (@real_total_scalar_measurable R E nu hm).
  have h := @measurable_norm_function R E H NH GH nu hm (partial_function_total (H1 : E -> HN)) hN.
  apply: (measurable_function_graph_equivalent _ h)=> x z.
  rewrite /partial_function_postcompose /=; split.
  - by move=> [y [hy hz]]; change (H1 x=y) in hy; rewrite -hy in hz.
  by move=> hz; exists (H1 x).
have ePow : (fun x => real_power `|NH (H1 x)| p) = power H1 p.
  by apply: funext=> x; rewrite ger0_norm ?inner_norm_nonnegative.
have hp1 : 1 <= p := le_trans (ler1n R 2) hp.
have [hHH hNorm] := @gt_scalar_lp_of_power R E nu hm p (Len H1) u hp1 hu0 hM1 ltac:(by rewrite ePow).
exists P; split; first exact hHH.
rewrite hNorm.
have hp0 : 0 < p := lt_le_trans ltr01 hp1.
have hpInv : 0 < p^-1 by rewrite invr_gt0.
have hN0 : 0 <= N p (Len load) := function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws hm p%:E) hLp.
have h := real_power_monotone hu0 huB hpInv.
rewrite real_power_product ?real_power_nonnegative // (real_power_root_cancel hN0 hp0) in h.
apply: le_trans h _.
have hK : real_power J p^-1 <= K := ler_wpDl ler01 (lexx _).
exact: ler_pM (real_power_nonnegative _ _) hN0 hK hBound.
Qed.
End UnitBallNearIdentityStep.
