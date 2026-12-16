(** Menne (2013), Theorem 3.2, p. 722. Take the limit of
    the Neumann iteration with the Giusti Laplace solutions. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions Hom InnerMetric InnerNorm HilbertFormCompactness RealMetricBackground BorelFunctionUP
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms MeasureUP MeasureRestriction MeasureIntegralUP
  MeasureIntegralUniqueness LatticeL1ApproximationLaws MeasurableFunctionUP MeasurableTotalBasic PartialFunctionBasic SummableRealFunctionUP
  TotalScalarLpUP TotalScalarLpClosure TotalScalarLpNormLaws TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP.
From Giusti2003 Require Import DirichletDivergenceData BoundaryDivergenceCoefficientFlux.
From Menne2013 Require Import UnitBallNearIdentitySequence.
From Menne2013 Require Import GeometricLpGradientLimit.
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

Section UnitBallNearIdentityLimit.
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

Theorem menne_3_2_unit_ball_dirichlet_gradient_limit :
  exists eps K : R, 0 < eps <= 1/2 /\ 0 < K /\
  forall (A0 : A) (a : X -> A) (g : X -> H) delta,
    0 <= delta <= eps -> (forall x, B x -> (op (A0-a x)%R <= delta%:E)%E) ->
    (forall v w, is_borel_function (fun x : T => (elliptic_form_value (a x) v w : RT))) ->
    M g -> L g ->
    let load (W : X -> H) x := g x + flux (A0-a x) (W x) in
    exists (F : nat -> X -> H) (Q : forall j : nat, P (load (F j))) (G : X -> H) (s : nat -> nat),
      F 0%N=(fun _=>0) /\
      (forall j, F j.+1=dQ (Q j)) /\
      (forall j, good (F j)) /\
      M G /\ (Lp p G <= (2*K*N g)%:E)%E /\
      converges_in_lp_norm mu NH 2 (fun j => tot (F j)) (tot G) /\
      (forall j, (s j < s j.+1)%N) /\
      measure_almost_everywhere mu
        (partial_function_limit_locus (fun j => tot (F (s j))) (tot G)).
Proof.
have [eps [K [he [hK hSequence]]]] := @menne_3_2_dirichlet_iteration_sequence R n k p hp.
exists eps,K; split; first exact he.
split; first exact hK.
move=> A0 a g delta hDelta hA hB hg hgLp load.
have [F [Q [b [h0 [hStep [hF hRec]]]]]] := hSequence A0 a g delta hDelta hA hB hg hgLp.
have hBase := @hom_rank_one_baseP R X (R_n R k) m k ex
  (@coordinate_basisP R m) ey (@coordinate_basisP R k).
have hComplete := @finite_norm_metric_complete R H NH GH _ _ hBase.
have [D [hCount hDense]] := @finite_norm_metric_separable R H NH GH _ _ hBase.
have hNF j : is_measurable_normed_function mu (tot (F j)).
  apply: (@separable_target_measurable_normed R T H NH GH D mu hm _ hCount hDense).
  exact: (@elliptic_inner_norm_measurable R T mu H dot hH _ hm (hF j).1.1).
have hp1 : 1 <= p := le_trans (ler1n R 2) hp.
have hp0 : 0 < p := lt_le_trans ltr01 hp1.
have hCap j : (Lp p (F j) <= (2*K*N g)%:E)%E.
  have hL := (hF j).1.2.2.
  have hPos : 0 <= N (F j) := function_seminorm_nonnegative (finite_total_scalar_lp_norm_laws hm p%:E) hL.
  have h := @nonnegative_total_lp_power_integral R T mu hm p (len (F j)) hL
    (fun x => inner_norm_nonnegative hH _).
  have hInt : is_measure_integral mu (partial_norm_power NH p (tot (F j)))
      (real_power (N (F j)) p)%:E.
    apply: (@measure_integral_graph_equivalent R T mu _ _ _ _ h)=> x z.
    change (((real_power (NH (F j x)) p)%:E=z) <->
      exists v : HN, F j x=v /\ (real_power (NH v) p)%:E=z).
    split; first by move=> hz; exists (F j x : HN).
    by move=> [v [<- hv]].
  by rewrite (@measure_lp_norm_of_integral R T H NH GH mu p _ _ hm hp1 (hNF j).1 hInt)
    /extended_positive_power /= (real_power_root_cancel hPos hp0) lee_fin; exact: (hF j).2.
have hb j : 0 <= b j.
  have h := @total_integral_nonnegative R T mu _ (b j)%:E hm
    (fun x => sqr_ge0 _) (hRec j).1.
  by move: h; rewrite lee_fin.
have hD : delta <= 1/2 := le_trans (andP hDelta).2 (andP he).2.
have hHalf : 0 <= (1/2:R) := divr_ge0 ler01 (ler0n R 2).
have hQuarter : delta^+2 <= (1/2:R)^+2
  by rewrite (@ler_pXn2r R 2 _ _ _ (andP hDelta).1 hHalf).
have hCoeff : 2*delta^+2 <= (3/4:R)^+2.
  apply: le_trans (@ler_wpM2l R 2 (ler0n R 2) _ _ hQuarter) _.
  lra.
have hGeo j : b j.+1 <= (3/4:R)^+2*b j.
  exact: le_trans (hRec j).2 (@ler_wpM2r R _ (hb j) _ _ hCoeff).
have hRho : 0 < (3/4:R) < 1 by lra.
have [G [s [hNG [hConv [hs [hAE hPG]]]]]] :=
  @menne_3_2_geometric_gradient_limit R T H NH GH mu hm F b (3/4) p (2*K*N g)
    hComplete hRho hp1 hNF (fun j => (hRec j).1) hGeo hCap.
have hI : continuous (fun z : HN => (z:HT)).
  apply: (@metric_fixed_lipschitz_continuous R HN HT (fun z=>z) 1 ler01)=> x y.
  by rewrite mul1r inner_metric_distanceE real_norm_metric_distanceE.
have hGM : M G := @measurable_total_borel_postcomposition R T HN HT mu hm G
  (fun z=>z) hNG.1 (continuous_borel_function hI).
exists F,Q,G,s; split; first exact h0.
split; first exact hStep.
split; first by move=> j; exact: (hF j).1.
by split=> //; split=> //; split.
Qed.
End UnitBallNearIdentityLimit.
