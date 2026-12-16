(** Menne (2013), second reduction in the proof of Theorem 3.4.
    Apply the absorption lemma on the actual gradient norms
    after restricting the tested equation to each interior ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions EuclideanBallVolume EuclideanRankOneInner FiniteCoordinates HomCompositionDeterminant Hom
  InnerNorm InnerMetric InnerNormedTopology InnerProductUP HilbertFormCompactness RealNormUP NormMetric
  CoveringFamilyUP EllipticInwardBalls RealMetricBackground ClassOneWeakHarmonic ConstantEllipticHarmonic
  CurrentMapDifferential SymmetricForms SymmetricOperatorNorm EllipticInnerTwoForm EllipticSystemForms
  MeasureUP MeasureBasic MeasureSplit MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral
  MeasureIntegralGraphEquivalence
  MeasureAlmostUP MeasureAlmostBasic MeasureIntegralAlmostEquality RestrictedIntegralIdentity
  AdmissibleDeformationRectifiableRestriction MeasurableFunctionUP MeasurableTotalBasic
  BorelFunctionUP BorelFunctionBasic MeasurableGraphEquivalence
  PartialFunctionBasic SummableRealFunctionUP RadialHolderExtensionPolar
  TotalScalarLpUP TotalScalarLpClosure TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP
  MeasureLpNorm RealPower RealPowerContinuity RealPowerNaturalHausdorff RealPowerSuccessor.
From Giusti2003 Require Import DirichletEuclideanMeasurability BoundaryDivergenceCoefficientFlux
  BoundaryWeakDerivativeRestriction BoundarySmoothTestMoments.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation
  MollificationLpRestriction PotentialMorreyMollification.
From Menne2013 Require Import InteriorHarmonicLpEstimate InteriorHarmonicComparison
  DirichletGradientCoordinateMoments NearIdentityLoadNorm.
From Menne2013 Require Import InteriorGradientAbsorption InteriorLoneRestriction.
From Menne2013 Require Import InteriorPerturbedEstimate.
From Giusti2003 Require Import BoundaryDivergenceEquationRestriction.
From Federer Require Import RestrictedFunctionMeasurability.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorLpAbsorption.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation HN := (real_norm_metric_space GH).
Local Notation RT := (real_line_metric R).
Local Notation ex := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation B := (@metric_open_ball R T).
Local Notation U a r := [set x : T | NX (x-a) < r].
Local Notation hU a r := (@gt_ball_norm_domain_interior R m a r).
Local Notation hB a r := (@elliptic_euclidean_ball_interior R m a r).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation M W F := (is_measure_measurable_function (mu W) (partial_function_total (F : T -> HT))).
Local Notation MY W F := (is_measure_measurable_function (mu W) (partial_function_total (F : T -> YT))).
Local Notation I W F b := (is_measure_integral (mu W) (real_total_integrand F) b%:E).
Local Notation op := (@symmetric_operator_norm R H R^o NH GH.1 (fun t : R^o => `|t|) 2).
Local Notation d W phi := (@current_map_differential R m k W phi).
Variable p : R.
Hypotheses (hp : 2 <= p) (hmP : m%:R < p).
Local Notation L W F := (total_scalar_lp (mu W) p%:E F).
Local Notation N W F := (finite_total_scalar_lp_norm (mu W) p%:E F).
Local Notation Len F := (fun x : T => NH (F x)).
Local Notation Val f := (fun x : T => NY (f x)).
Local Notation Sq F := (fun x : T => (NH (F x))^+2).
Local Notation L2 W F := (total_scalar_lp (mu W) (2:R)%:E F).
Local Notation Lp W F := (measure_lp_norm (mu W) NH p (partial_function_total (F : T -> HN))).
Local Notation v0 := (@euclidean_unit_ball_volume R m).
Local Notation power := (-m%:R-1+m%:R/p).
Local Notation Eq W coeff F load := (forall phi, is_elliptic_system_test W phi ->
  exists l : R, I W (fun x => elliptic_form_value (coeff x) (F x) (d W phi x)) l /\
    I W (fun x => dot (load x) (d W phi x)) l).

Theorem menne_3_4_interior_gradient_estimate_in_lp :
  exists (A0 : A) (eps Gamma : R),
    (forall v w, elliptic_form_value A0 v w=dot v w) /\ 0 < eps /\ 0 < Gamma /\
  forall (a : T) r delta (coeff : X -> A) (u : X -> Y) (F load : X -> H) b j,
    0 < r -> 0 <= delta <= eps ->
    (forall x, B a r x -> (op (A0-coeff x)%R <= delta%:E)%E) ->
    (forall v w, is_borel_function (fun x : T => (elliptic_form_value (coeff x) v w : RT))) ->
    (forall j, L2 (B a r) (fun x => u x j)) ->
    (forall i j, has_weak_derivative (hB a r) (gt_one_coordinate_multiindex i)
      (fun x => u x j) (fun x => F x (ex i) j)) ->
    MY (B a r) u -> I (B a r) (Val u) j ->
    M (B a r) F -> I (B a r) (Sq F) b -> L (B a r) (Len F) ->
    M (B a r) load -> L (B a r) (Len load) -> Eq (B a r) coeff F load ->
    N (B a (r/2)) (Len F) <= Gamma*(real_power r power*j + N (B a r) (Len load)).
Proof.
have hp1 : 1 <= p := le_trans (ler1n R 2) hp.
have hp0 : 0 < p := lt_le_trans ltr01 hp1.
have [A0 [eps0 [C [hRef [he0 [hC hStep]]]]]] := @menne_3_4_perturbed_ball_estimate_in_lp R n k p hp hmP.
pose kappa := -power.
have hMp : (m%:R/p <= m%:R :> R).
  rewrite ler_pdivrMr //.
  have h := ler_wpM2l (ler0n R m) hp1.
  by rewrite mulr1 in h.
have hk : 0 < kappa by rewrite /kappa; lra.
have ek : -kappa=power by rewrite /kappa opprK.
have [eps [Gamma [he [hGamma hAbs]]]] := @menne_3_4_gradient_absorption R m p kappa C hp1 hk hC.
exists A0,eps,Gamma; split; first exact hRef.
split; first exact he.
split; first exact hGamma.
move=> a r delta coeff u F load b j hr hd hA hBorel hu hWeak huM huJ hF hb hFL hLoad hLoadL hEq.
pose FLen := Len F.
pose loadN := N (B a r) (Len load).
have hN0 : 0 <= loadN := @function_seminorm_nonnegative R T _ _
  (@finite_total_scalar_lp_norm_laws R T (mu (B a r)) (hm (B a r)) p%:E) _ hLoadL.
have hj0 : 0 <= j.
  have h := @total_integral_nonnegative R T (mu (B a r)) _ _ (hm (B a r))
    (fun x => inner_norm_nonnegative hY (u x)) huJ.
  by move: h; rewrite lee_fin.
have eB c s : [set x : T | NX (x-c) < s] = B c s.
  by apply/seteqP; split=> x; rewrite /metric_open_ball /= metric_sym inner_metric_distanceE.
have hApply := @hAbs a r FLen delta j loadN hr hd hj0 hN0.
rewrite !eB ek in hApply.
apply: hApply; first exact hFL.
  by move=> x; exact: inner_norm_nonnegative hH (F x).
move=> c s /andP[hs hsR] hSub.
pose V := B a r.
pose W := B c s.
have hSubBW : W `<=` V by rewrite /W -(eB c s).
have hW := @elliptic_open_ball_measurable R m c s.
have emu : measure_restrict (mu V) W=mu W.
  apply: funext=> E; rewrite /measure_restrict.
  congr (Leb _); apply/seteqP; split=> x; first by move=> [].
  move=> [hx hE]; split; last by split.
  exact: (hSubBW x hx).
have hR t (f : T -> R) : 1 <= t -> total_scalar_lp (mu V) t%:E f ->
    total_scalar_lp (mu W) t%:E f /\
    finite_total_scalar_lp_norm (mu W) t%:E f <= finite_total_scalar_lp_norm (mu V) t%:E f.
  move=> ht hf.
  have hMeas := @measure_restrict_measurable R T Leb V W hW.
  have hRestr := @gt_7_2_restriction_lp_bound R T (mu V) (hm V) t ht W hMeas f hf.
  by rewrite emu in hRestr.
have hMF (E : topologicalType) (f : T -> E) :
    is_measure_measurable_function (mu V) (partial_function_total f) ->
    is_measure_measurable_function (mu W) (partial_function_total f).
  move=> hf.
  by rewrite -emu; exact: (@measurable_function_for_restricted_measure R T E (mu V) (hm V) W _ hf).
have hFC i l := @giusti_10_3_weak_derivative_restrict R m W V (hB c s) (hB a r) hSubBW
  1%N (gt_one_coordinate_multiindex i) _ _ (hWeak i l).
have [b0 [hb0 _]] := @menne_3_4_nonnegative_moment_restrict R T Leb hLeb V W (Sq F) b hSubBW hW
  (fun _ => sqr_ge0 _) hb.
have [j0 [hj0I /andP[hj00 hj0B]]] := @menne_3_4_nonnegative_moment_restrict R T Leb hLeb V W (Val u) j hSubBW hW
  (fun x => inner_norm_nonnegative hY (u x)) huJ.
have [hFW _] := @hR p FLen hp1 hFL.
have [hLW hLN] := @hR p (Len load) hp1 hLoadL.
have hEq0 theta : is_elliptic_system_test V theta ->
    exists l, I V (fun x => elliptic_form_value (coeff x) (F x) (d V theta x)) l /\
      I V (fun x => elliptic_form_value A0 (load x) (d V theta x)) l.
  move=> hTheta; have [l [hL hR0]] := hEq theta hTheta.
  exists l; split; first exact hL.
  apply: (measure_integral_graph_equivalent _ hR0)=> x z.
  by rewrite !real_total_integrand_graph hRef.
have hSmall theta : is_elliptic_system_test W theta ->
    exists l, I W (fun x => elliptic_form_value (coeff x) (F x) (d W theta x)) l /\
      I W (fun x => dot (load x) (d W theta x)) l.
  move=> hTheta.
  have [l [hL hR0]] := @giusti_10_57_weak_divergence_equation_restrict R m k V W
    (hB a r) hSubBW hW coeff (fun _ => A0) F load hEq0 theta hTheta.
  exists l; split; first exact hL.
  apply: (measure_integral_graph_equivalent _ hR0)=> x z.
  by rewrite !real_total_integrand_graph hRef.
have hStep0 := @hStep c s delta coeff u F load b0 j0 hs (andP hd).1
  (fun x hx => hA x (hSubBW x hx)) hBorel
  (fun l => (@hR 2 (fun x => u x l) (ler1n R 2) (hu l)).1) hFC
  (@hMF YT u huM) hj0I (@hMF HT F hF) hb0 hFW (@hMF HT load hLoad) hLW hSmall.
have hPow0 : 0 <= real_power s kappa := real_power_nonnegative _ _.
have hPow1 : 0 <= real_power s power := real_power_nonnegative _ _.
have hScaled := ler_wpM2l hPow0 hStep0.
have hUp := ler_wpM2l (mulr_ge0 hPow0 (ltW hC))
  (lerD (lerD (ler_wpM2l hPow1 hj0B) (lexx _)) hLN).
rewrite mulrA in hScaled.
have h0 := le_trans hScaled (hUp (delta*N W FLen)).
have eK : real_power s kappa * real_power s power = 1.
  by rewrite -(@real_power_add_exponents_positive R s _ _ hs) /kappa addNr real_power_zero_exponent.
have e : real_power s kappa*C*(real_power s power*j + delta*N W FLen + loadN) =
  C*((real_power s kappa*real_power s power)*j + delta*(real_power s kappa*N W FLen)+real_power s kappa*loadN)
  by ring.
rewrite (eB c (s/2)) (eB c s).
have eOrder : j + delta*(real_power s kappa*N W FLen)+real_power s kappa*loadN =
    delta*(real_power s kappa*N W FLen)+j+real_power s kappa*loadN by ring.
by rewrite e eK mul1r eOrder in h0.
Qed.
End InteriorLpAbsorption.
