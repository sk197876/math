(** Menne (2013), Theorem 3.2, p. 722. Combine the
    near-identity Dirichlet iteration, the tested limit equation
    and the zero-trace primitive on the original unit ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions Hom InnerMetric InnerNorm HilbertFormCompactness RealMetricBackground BorelFunctionUP
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms MeasureUP MeasureRestriction MeasureIntegralUP
  MeasureIntegralUniqueness LatticeL1ApproximationLaws MeasurableFunctionUP MeasurableTotalBasic PartialFunctionBasic SummableRealFunctionUP
  TotalScalarLpUP TotalScalarLpClosure TotalScalarLpNormLaws TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP.
From Giusti2003 Require Import DirichletDivergenceData BoundaryDivergenceCoefficientFlux.
From Menne2013 Require Import UnitBallDirichletGradientClosure DirichletGradientClosureLimit.
From Federer Require Import EllipticInnerTwoForm CoveringFamilyUP MetricClosedBalls TopologicalBorel
  EuclideanLebesgueHaar EuclideanBallVolume InnerNormedTopology NormOpenDomainLaws CurrentMapDifferential.
From Giusti2003 Require Import DirichletTestPoincare BoundaryEnergyPassage.
From GT2001 Require Import SobolevSpaces WeakDerivative SobolevTraceGradientApproximation PotentialMorreyMollification.
From Federer Require Import NormMetric BorelFunctionBasic NormMetricScaleContinuity
  FiniteCoordinates EuclideanRankOneInner EuclideanCoordinateHom HomCompositionDeterminant EllipticL2
  FiniteNormMetricPolish SeparableTargetNormedMeasurability MeasurableNormedFunctionUP
  MeasureLpConvergence MeasureLpNorm MeasureIntegralGraphEquivalence MeasureAlmostUP
  PartialFunctionUP PartialFunctionLimitUP PartialNormPower ExtendedPositivePower
  FiniteLpLowerLimitFiniteness RadialHolderExtensionPolar RealPower RealPowerContinuity.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section UnitBallNearIdentitySolution.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation H := (Hom X (R_n R k)).
Local Notation A := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation HT := (inner_metric_space hH).
Local Notation T := (inner_metric_space hX).
Local Notation RT := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation B := [set x : T | inner_norm hX (x-(0:T)) < 1].
Local Notation mu := (measure_restrict Leb B).
Local Notation hm := (measure_restrict_is_measure hLeb B).
Local Notation M f := (is_measure_measurable_function mu (partial_function_total (f : T -> HT))).
Local Notation Int f a := (is_measure_integral mu (real_total_integrand f) a%:E).
Local Notation op := (@symmetric_operator_norm R H R^o NH GH.1 (fun t : R^o => `|t|) 2).
Local Notation flux := (@giusti_10_42_divergence_flux R m k).
Local Notation P f := (@giusti_10_57_divergence_data R n k (0:T) 1 f).
Local Notation dQ Q := (divergence_gradient Q).
Local Notation Sq f := (fun x : T => (NH (f x))^+2).

Variable p : R.
Hypothesis hp : 2 <= p.
Local Notation len f := (fun x : T => NH (f x)).
Local Notation L f := (total_scalar_lp mu p%:E (len f)).
Local Notation N f := (finite_total_scalar_lp_norm mu p%:E (len f)).
Local Notation good F := (M F /\ (exists b, Int (Sq F) b) /\ L F).

Local Notation HN := (real_norm_metric_space GH).
Local Notation tot f := (partial_function_total (f : T -> HN)).
Local Notation Lp q f := (measure_lp_norm mu NH q (tot f)).
Local Notation d2 f g := (measure_lp_distance mu NH 2 (tot f) (tot g)).
Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation rank := (@euclidean_rank_one_hom R m k).
Local Notation ex := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).

Local Notation Y := (R_n R k).
Local Notation hU := (@norm_open_ball_domain_interior R X (inner_norm hX)
  (inner_norm_real_norm hX) (0:T) 1).
Local Notation W0 := (@in_zero_trace_sobolev_space R m B hU 1%N 2).
Local Notation L2 := (total_scalar_lp mu (2:R)%:E).
Local Notation d phi := (@current_map_differential R m k B phi).

Theorem menne_3_2_unit_ball_near_identity_dirichlet_solution :
  exists (A0 : A) (eps K : R),
    (forall v w, elliptic_form_value A0 v w = dot v w) /\ 0 < eps <= 1/2 /\ 0 < K /\
    forall (a : X -> A) (g : X -> H), (forall x, B x -> (op (A0-a x)%R <= eps%:E)%E) ->
    (forall v w, is_borel_function (fun x : T => (elliptic_form_value (a x) v w : RT))) ->
    M g -> L g ->
    exists (u : X -> Y) (F : X -> H),
      M F /\ (Lp p F <= (2*K*N g)%:E)%E /\
      (forall j, L2 (fun x => u x j) /\ W0 (fun x => u x j)) /\
      (forall i j, L2 (fun x => F x (ex i) j) /\
        has_weak_derivative hU (gt_one_coordinate_multiindex i) (fun x => u x j) (fun x => F x (ex i) j)) /\
      forall phi, is_elliptic_system_test B phi ->
        exists v : R, Int (fun x => elliptic_form_value (a x) (F x) (d phi x)) v /\
          Int (fun x => dot (g x) (d phi x)) v.
Proof.
have [A0 [eps [K [hRef [he [hK hSolve]]]]]] :=
  @menne_3_2_unit_ball_gradient_solution_with_compact_tests R n k p hp.
exists A0,eps,K; split; first exact hRef.
split; first exact he.
split; first exact hK.
move=> a g hA hB hg hgLp.
have [G [b [hG [hGp [hb [hApprox hWeak]]]]]] := hSolve a g hA hB hg hgLp.
pose mass := @euclidean_unit_ball_volume R m.
have hMass : 0 < mass := (euclidean_unit_ball_volumeE R m).2.
have eB : B = metric_open_ball (0:T) 1.
  by apply/seteqP; split=> x; rewrite /metric_open_ball /= metric_sym inner_metric_distanceE.
have hBorel : borel_set B by rewrite eB; exact: open_borel_set (metric_open_ball_open (0:T) 1).
have hBM : measure_measurable Leb B := @gt_ball_lebesgue_measurable R m (0:T) 1.
have hVol : Leb B=mass%:E.
  have eB0 : B=[set x : T | `|x-(0:T)| < 1].
    by apply/seteqP; split=> x; rewrite /= inner_norm_topologyE.
  by rewrite eB0 euclidean_ball_measure ?ltr01 // expr1n mulr1.
have hMassE : mu setT=mass%:E by rewrite /measure_restrict setIT.
pose rho := real_power (mass / @euclidean_unit_ball_volume R m) (m%:R)^-1.
have hR : 0 <= rho := real_power_nonnegative _ _.
have hP := @giusti_10_62_poincare_on_actual_tests R m k B hU hBorel mass (ltn0Sn n) hMass hVol.
have [u [hu hU1]] := @menne_3_2_zero_trace_primitive_of_gradient_limit R m k B hU
    mass rho hBM (ltW hMass) hMassE hR hP G b hG hb hApprox.
exists u,G; split; first exact hG.
split; first exact hGp.
split; first exact hu.
split; last exact hWeak.
by move=> i j; exact: (hU1 (i,j)).
Qed.
End UnitBallNearIdentitySolution.
