(** Menne (2013), Theorem 3.2 and the first reduction of 3.4.
    The represented load and the weak gradient have the same
    radius factor, so the estimate is uniform over all balls. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates Hom InnerMetric InnerNorm InnerNormedTopology InnerConvexNeighbourhoods
  HilbertFormCompactness RealMetricBackground BorelFunctionUP BorelFunctionBasic TopologicalBorel
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms CurrentMapDifferential
  MeasureUP MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence
  MeasurableFunctionUP PartialFunctionBasic SummableRealFunctionUP PartialNormPower ExtendedPositivePower
  TotalScalarLpUP TotalScalarLpFiniteSeminorm FunctionLatticeSeminormUP FiniteLpLowerLimitFiniteness MeasureLpNorm
  EllipticL2 CoveringFamilyUP MetricClosedBalls EuclideanBallVolume RealNormUP NormMetric
  RealPower RealPowerDivision RealPowerNaturalHausdorff.
From Giusti2003 Require Import InteriorAffineBallMeasure DirichletTestPoincare.
From GT2001 Require Import SobolevSpaces WeakDerivative SobolevTraceGradientApproximation PotentialMorreyMollification.
From Menne2013 Require Import DirichletGradientCoordinateMoments DirichletValueHigherLp.
From Menne2013 Require Import DirichletGradientClosureLimit.
From Menne2013 Require Import UnitBallDirichletGradientClosure BallAffineIntegralTransport
  BallAffineGradientNorm BallDirichletGradientClosure.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BallNearIdentitySolution.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation A := (S_m H R^o 2).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NH := (inner_norm hH).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation T := (inner_metric_space hX).
Local Notation HT := (inner_metric_space hH).
Local Notation HN := (real_norm_metric_space GH).
Local Notation RT := (real_line_metric R).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation B := [set x : T | NX (x-(0:T)) < 1].
Local Notation U a r := [set x : T | NX (x-a) < r].
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation M W F := (is_measure_measurable_function (mu W) (partial_function_total (F : T -> HT))).
Local Notation Int W F b := (is_measure_integral (mu W) (real_total_integrand F) b%:E).
Local Notation op := (@symmetric_operator_norm R H R^o NH GH.1 (fun t : R^o => `|t|) 2).
Local Notation Dot := (@euclidean_hom_inner_product R m k).
Local Notation ex := (@coordinate_basis R m).
Local Notation hU a r := (@gt_ball_norm_domain_interior R m a r).
Local Notation W0 a r := (@in_zero_trace_sobolev_space R m (U a r) (hU a r) 1%N 2).
Local Notation d W phi := (@current_map_differential R m k W phi).
Variable p : R.
Hypothesis hp : 2 <= p.
Local Notation L W F := (total_scalar_lp (mu W) p%:E (fun x : T => NH (F x))).
Local Notation N W F := (finite_total_scalar_lp_norm (mu W) p%:E (fun x : T => NH (F x))).
Local Notation Lp W F := (measure_lp_norm (mu W) NH p (partial_function_total (F : T -> HN))).

(** For the represented load in Menne Theorem 3.2 and the gradient
    estimate in Theorem 3.4, the scalar length has the same Lp norm
    as the corresponding Hilbert-valued field. *)
Lemma menne_3_2_gradient_norm_of_length_lp (W : set T) (F : X -> H) :
  M W F -> L W F -> Lp W F=(N W F)%:E.
Proof.
move=> hF hL.
have hP := @nonnegative_total_lp_power_integral R T (mu W) (hm W) p _ hL
  (fun x => inner_norm_nonnegative hH (F x)).
have hI : is_measure_integral (mu W) (partial_norm_power NH p (partial_function_total (F : T -> HN)))
    (real_power (N W F) p)%:E.
  apply: (measure_integral_graph_equivalent _ hP)=> x z.
  change ((real_power (NH (F x)) p)%:E=z <-> exists y : HN, F x=y /\ (real_power (NH y) p)%:E=z).
  by split; [move=> hz; exists (F x : HN)|move=> [y [<- hz]]].
have hp1 : 1 <= p := le_trans (ler1n R 2) hp.
have hM := @elliptic_inner_norm_measurable R T (mu W) H Dot hH _ (hm W) hF.
have hN0 : 0 <= N W F.
  exact: (@function_seminorm_nonnegative R T _ _ (@finite_total_scalar_lp_norm_laws R T (mu W) (hm W) p%:E) _ hL).
by rewrite (@measure_lp_norm_of_integral R T H NH GH (mu W) p _ _ (hm W) hp1 hM hI)
  /extended_positive_power real_power_root_cancel // (lt_le_trans ltr01 hp1).
Qed.

Theorem menne_3_2_ball_sobolev_dirichlet_with_quadratic_data :
  m%:R < p ->
  exists (A0 : A) (eps K : R),
    (forall v w, elliptic_form_value A0 v w = Dot v w) /\ 0 < eps <= 1/2 /\ 0 < K /\
    forall (a : T) r, 0 < r ->
    forall (coeff : X -> A) (load : X -> H),
    (forall x, U a r x -> (op (A0-coeff x)%R <= eps%:E)%E) ->
    (forall v w, is_borel_function (fun x : T => (elliptic_form_value (coeff x) v w : RT))) ->
    M (U a r) load -> L (U a r) load ->
    exists (u : X -> Y) (F : X -> H),
      M (U a r) F /\ (Lp (U a r) F <= (2*K*N (U a r) load)%:E)%E /\
      (forall j, @in_sobolev_space R m (U a r) (hU a r) 1%N p (fun x => u x j) /\ W0 a r (fun x => u x j)) /\
      (forall i j, total_scalar_lp (mu (U a r)) p%:E (fun x => F x (ex i) j) /\
        has_weak_derivative (hU a r) (gt_one_coordinate_multiindex i) (fun x => u x j) (fun x => F x (ex i) j)) /\
      (forall j, total_scalar_lp (mu (U a r)) (2:R)%:E (fun x => u x j)) /\
      (exists b c, Int (U a r) (fun x => (NH (F x))^+2) b /\
        Int (U a r) (fun x => (inner_norm (@euclidean_inner_productP R k) (u x))^+2) c /\
        c <= r^+2*b /\ forall e : R, 0 < e -> exists (theta : X -> Y) v,
          is_elliptic_system_test (U a r) theta /\
          Int (U a r) (fun x => (NH (d setT theta x-F x))^+2) v /\ v < e^+2) /\
      forall phi, is_elliptic_system_test (U a r) phi ->
        exists v : R, Int (U a r) (fun x => elliptic_form_value (coeff x) (F x) (d (U a r) phi x)) v /\
          Int (U a r) (fun x => Dot (load x) (d (U a r) phi x)) v.
Proof.
move=> hmP.
have [A0 [eps [K [hRef [he [hK hSolve]]]]]] := @menne_3_2_unit_ball_gradient_solution_with_compact_tests R n k p hp.
exists A0,eps,K; split; first exact hRef.
split; first exact he.
split; first exact hK.
move=> a r hr coeff load hClose hCoeff hLoad hLp.
pose f := @giusti_10_35_ball_coordinate R m a r.
pose g := @giusti_10_35_ball_coordinate_inverse R m a r.
pose load1 x := load (f x).
pose coeff1 x := coeff (f x).
pose c := r^+m.
have hc : 0 < c := exprn_gt0 _ hr.
have hp1 : 1 <= p := le_trans (ler1n R 2) hp.
have hF : continuous f.
  have e : f=(fun x : T => r*:x+a) by apply: funext=> x; rewrite /f /giusti_10_35_ball_coordinate addrC.
  by rewrite e; exact: (@inner_affine_variable_continuous R X _ hX r a).
have hc1 x : B x -> (op (A0-coeff1 x)%R <= eps%:E)%E.
  move=> hx; exact: hClose ((@menne_3_2_ball_affine_membership R m a r hr x).1 hx).
have hb1 v w : is_borel_function (fun x : T => (elliptic_form_value (coeff1 x) v w : RT)).
  exact: (@borel_function_composition T T RT f _ (continuous_borel_function hF) (hCoeff v w)).
have hM1 : M B load1 := @menne_3_2_ball_affine_measurable_to_unit R m a r hr HT load hLoad.
have hML := @elliptic_inner_norm_measurable R T (mu (U a r)) H Dot hH _ (hm (U a r)) hLoad.
have hNL := menne_3_2_gradient_norm_of_length_lp hLoad hLp.
have hNorm1 := @menne_3_2_ball_affine_lp_to_unit R m a r hr H NH GH p hp1 load _ hML hNL.
have [hLp1 [hN1 _]] := @menne_3_2_gradient_lp_coordinates R T m k (mu B) (hm B) load1
  p _ hp1 hM1 hNorm1.
have [F1 [b [hM [hP [hI [hTest hEq]]]]]] := hSolve coeff1 load1 hc1 hb1 hM1 hLp1.
pose F x := F1 (g x).
have [hMF [hFI hFA]] := @menne_3_2_ball_affine_gradient_closure R m k a r hr F1 b hM hI hTest.
have hEqF := @menne_3_2_ball_affine_tested_equation R m k a r hr F1 load coeff hEq.
have hMN := @elliptic_inner_norm_measurable R T (mu B) H Dot hH _ (hm B) hM.
have hN0 := @measure_lp_norm_nonnegative R T H NH GH (mu B) p (partial_function_total (F1 : T -> HN))
  (hm B) hp1 hMN.
have hFin : (Lp B F1 < +oo)%E := le_lt_trans hP (ltry _).
have hNfin : Lp B F1 \is a fin_num by rewrite ge0_fin_numE.
pose t := fine (Lp B F1).
have eN : Lp B F1=t%:E := esym (fineK hNfin).
have hNorm := @menne_3_2_ball_affine_lp_to_original R m a r hr H NH GH p hp1 F1 t hMN eN.
have hBound : (Lp (U a r) F <= (2*K*N (U a r) load)%:E)%E.
  rewrite hNorm lee_fin.
  move: hP; rewrite eN lee_fin hN1=> hT.
  have h := ler_wpM2l (real_power_nonnegative c p^-1) hT.
  have hRec : real_power c p^-1 * real_power c^-1 p^-1 = 1.
    rewrite real_power_inverse_base // mulfV // gt_eqF //.
    exact: real_power_strictly_positive hc.
  have e : real_power c p^-1 * (2*K*(real_power c^-1 p^-1*N (U a r) load)) =
      (real_power c p^-1 * real_power c^-1 p^-1)*(2*K*N (U a r) load) by ring.
  by rewrite e hRec mul1r in h.
have [_ [_ hFL]] := @menne_3_2_gradient_lp_coordinates R T m k (mu (U a r)) (hm (U a r)) F
  p _ hp1 hMF hNorm.
pose mass := @euclidean_unit_ball_volume R m * c.
have hMass : 0 < mass := mulr_gt0 (euclidean_unit_ball_volumeE R m).2 hc.
have eU : U a r = metric_open_ball a r.
  by apply/seteqP; split=> x; rewrite /metric_open_ball /= metric_sym inner_metric_distanceE.
have hBor : borel_set (U a r) by rewrite eU; exact: open_borel_set (metric_open_ball_open a r).
have hBM := @gt_ball_lebesgue_measurable R m a r.
have hVol : Leb (U a r)=mass%:E.
  have e : U a r=[set x : T | `|x-a| < r].
    by apply/seteqP; split=> x; rewrite /= inner_norm_topologyE.
  by rewrite e euclidean_ball_measure.
have hMassE : mu (U a r) setT=mass%:E by rewrite /measure_restrict setIT.
pose rho := real_power (mass / @euclidean_unit_ball_volume R m) (m%:R)^-1.
have hR : 0 <= rho := real_power_nonnegative _ _.
have hPoinc := @giusti_10_62_poincare_on_actual_tests R m k (U a r) (hU a r) hBor
  mass (ltn0Sn n) hMass hVol.
have [u [vMoment [hValue [hPoincare [hu hWeak]]]]] :=
  @menne_3_2_zero_trace_primitive_with_poincare R m k (U a r) (hU a r)
    mass rho hBM (ltW hMass) hMassE hR hPoinc F _ hMF hFI hFA.
have eRho : rho=r.
  have hv : 0 < @euclidean_unit_ball_volume R m := (euclidean_unit_ball_volumeE R m).2.
  have eMassNorm : (mass / @euclidean_unit_ball_volume R m)=c.
    by rewrite /mass mulrAC mulfV ?gt_eqF // mul1r.
  rewrite /rho eMassNorm /c -(@real_power_natural_exponent R r m (ltW hr)).
  exact: (@real_power_root_cancel R r m%:R (ltW hr) (ltr0n R m)).
exists u,F; split; first exact hMF.
split; first exact hBound.
split.
- move=> j; split; last exact: (hu j).2.
  apply: (@menne_3_4_higher_lp_from_gradient R m a r p (fun x => u x j) (fun i x => F x (ex i) j)
    (ltn0Sn n) hr hp hmP (hu j).1).
  by move=> i; split; [exact: (hFL (i,j))|exact: (hWeak (i,j)).2].
split.
- by move=> i j; split; [exact: (hFL (i,j))|exact: (hWeak (i,j)).2].
split; first by move=> j; exact: (hu j).1.
split; last exact hEqF.
exists (c*b),vMoment; split; first exact hFI.
split; first exact hValue.
split; last exact hFA.
by rewrite -eRho.
Qed.
Theorem menne_3_2_ball_sobolev_dirichlet_solution :
  m%:R < p ->
  exists (A0 : A) (eps K : R),
    (forall v w, elliptic_form_value A0 v w = Dot v w) /\ 0 < eps <= 1/2 /\ 0 < K /\
    forall (a : T) r, 0 < r ->
    forall (coeff : X -> A) (load : X -> H),
    (forall x, U a r x -> (op (A0-coeff x)%R <= eps%:E)%E) ->
    (forall v w, is_borel_function (fun x : T => (elliptic_form_value (coeff x) v w : RT))) ->
    M (U a r) load -> L (U a r) load ->
    exists (u : X -> Y) (F : X -> H),
      M (U a r) F /\ (Lp (U a r) F <= (2*K*N (U a r) load)%:E)%E /\
      (forall j, @in_sobolev_space R m (U a r) (hU a r) 1%N p (fun x => u x j) /\ W0 a r (fun x => u x j)) /\
      (forall i j, total_scalar_lp (mu (U a r)) p%:E (fun x => F x (ex i) j) /\
        has_weak_derivative (hU a r) (gt_one_coordinate_multiindex i) (fun x => u x j) (fun x => F x (ex i) j)) /\
      forall phi, is_elliptic_system_test (U a r) phi ->
        exists v : R, Int (U a r) (fun x => elliptic_form_value (coeff x) (F x) (d (U a r) phi x)) v /\
          Int (U a r) (fun x => Dot (load x) (d (U a r) phi x)) v.
Proof.
move=> hmP.
have [A0 [eps [K [hRef [he [hK hSolve]]]]]] := menne_3_2_ball_sobolev_dirichlet_with_quadratic_data hmP.
exists A0,eps,K; split; first exact hRef.
split; first exact he.
split; first exact hK.
move=> a r hr coeff load hClose hCoeff hLoad hLp.
have [u [F [hF [hNorm [hu [hWeak [_ [_ hEq]]]]]]]] := hSolve a r hr coeff load hClose hCoeff hLoad hLp.
exists u,F; split; first exact hF.
split; first exact hNorm.
by split; [exact hu|split; [exact hWeak|exact hEq]].
Qed.
End BallNearIdentitySolution.
