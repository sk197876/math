(** Menne (2013), Theorem 3.2, p. 722. Keep the compact
    vector approximants of the quadratic gradient limit for
    transport to a general ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions Hom InnerMetric InnerNorm HilbertFormCompactness RealMetricBackground BorelFunctionUP
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms MeasureUP MeasureRestriction MeasureIntegralUP
  MeasureIntegralUniqueness LatticeL1ApproximationLaws MeasurableFunctionUP MeasurableTotalBasic PartialFunctionBasic SummableRealFunctionUP
  TotalScalarLpUP TotalScalarLpClosure TotalScalarLpNormLaws TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP.
From Giusti2003 Require Import DirichletDivergenceData BoundaryDivergenceCoefficientFlux.
From Menne2013 Require Import UnitBallNearIdentityLimit QuadraticGradientLimit UnitBallNearIdentityEquation.
From Menne2013 Require Import DirichletGradientClosureLimit UnitBallGradientApproximants.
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

Section UnitBallDirichletGradientClosure.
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
Local Notation d phi := (@current_map_differential R m k B phi).
Local Notation dFull phi := (@current_map_differential R m k setT phi).

Theorem menne_3_2_unit_ball_gradient_solution_with_compact_tests :
  exists (A0 : A) (eps K : R),
    (forall v w, elliptic_form_value A0 v w = dot v w) /\ 0 < eps <= 1/2 /\ 0 < K /\
    forall (a : X -> A) (g : X -> H), (forall x, B x -> (op (A0-a x)%R <= eps%:E)%E) ->
    (forall v w, is_borel_function (fun x : T => (elliptic_form_value (a x) v w : RT))) ->
    M g -> L g ->
    exists (F : X -> H) b,
      M F /\ (Lp p F <= (2*K*N g)%:E)%E /\ Int (Sq F) b /\
      (forall e : R, 0 < e -> exists (theta : X -> Y) (v : R),
        is_elliptic_system_test B theta /\ Int (Sq (fun x => dFull theta x-F x)) v /\ v < e^+2) /\
      forall phi, is_elliptic_system_test B phi ->
        exists v : R, Int (fun x => elliptic_form_value (a x) (F x) (d phi x)) v /\
          Int (fun x => dot (g x) (d phi x)) v.
Proof.
have [A0 [hRef _]] := @elliptic_inner_two_form_exists R H dot hH.
have [eps [K [he [hK hSolve]]]] := @menne_3_2_unit_ball_dirichlet_gradient_limit R n k p hp.
exists A0,eps,K; split; first exact hRef.
split; first exact he.
split; first exact hK.
move=> a g hA hB hg hgLp.
have he0 : 0 <= eps <= eps by rewrite (ltW (andP he).1) lexx.
have [F [Q [G [s [hF0 [hF1 [hF [hG [hGp [hConv [hs hAe]]]]]]]]]]] :=
  hSolve A0 a g eps he0 hA hB hg hgLp.
have hBase := @hom_rank_one_baseP R X Y m k ex
  (@coordinate_basisP R m) ey (@coordinate_basisP R k).
have [D [hCount hDense]] := @finite_norm_metric_separable R H NH GH _ _ hBase.
have hN (W : X -> H) : M W -> is_measurable_normed_function mu (tot W).
  move=> hW; apply: (@separable_target_measurable_normed R T H NH GH D mu hm _ hCount hDense).
  exact: (@elliptic_inner_norm_measurable R T mu H dot hH _ hm hW).
have hF2 j : (Lp 2 (F j) < +oo)%E.
  have [c hc] := (hF j).2.1.
  have hc0 : 0 <= c.
    have h := @total_integral_nonnegative R T mu _ (c%:E) hm (fun x => sqr_ge0 _) hc.
    by move: h; rewrite lee_fin.
  have eN := @giusti_quadratic_mean_norm R T H dot hH mu hm (F j) c hc0 (hF j).1 hc.
  change ((Lp 2 (F j))=(Num.sqrt c)%:E) in eN.
  by rewrite eN ltry.
have [[b hb] [err [hErr hLim]]] := @menne_3_2_quadratic_moments_of_gradient_limit
  R T H NH GH mu hm F G (fun j => hN _ (hF j).1) (hN _ hG) hF2 hConv.
have hId : continuous (fun p : HN => (p : HT)).
  apply: (@metric_fixed_lipschitz_continuous R HN HT _ 1 ler01)=> u v.
  by rewrite inner_metric_distanceE real_norm_metric_distanceE mul1r.
have hErrors j : M (fun x => F j x-G x) /\ Int (Sq (fun x => F j x-G x)) (err j).
  split; last exact: (hErr j).2.
  exact: (@measurable_total_borel_postcomposition R T HN HT mu hm _ _
    (hErr j).1.1 (continuous_borel_function hId)).
have hApprox := @menne_3_2_iterate_gradient_compact_approximation R n k F G err _ Q hF1 hErrors hLim.
have hWeak := @menne_3_2_dirichlet_gradient_limit_equation R n k A0 a g G F err eps
  (andP he0).1 hA hB hRef Q hF0 hF1 hErrors hLim.
exists G,b; split; first exact hG.
split; first exact hGp.
split; first exact hb.
by split; [exact hApprox|exact hWeak].
Qed.
End UnitBallDirichletGradientClosure.
