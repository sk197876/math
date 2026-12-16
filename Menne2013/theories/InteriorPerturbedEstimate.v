(** Menne (2013), second and third reductions in Theorem 3.4.
    Compare an Lp Sobolev solution with the zero-trace
    correction for the frozen Laplace load on the original ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions EuclideanBallVolume EuclideanRankOneInner FiniteCoordinates HomCompositionDeterminant Hom
  InnerNorm InnerMetric InnerNormedTopology InnerProductUP HilbertFormCompactness RealNormUP NormMetric
  CoveringFamilyUP EllipticInwardBalls ClassOneWeakHarmonic ConstantEllipticHarmonic EllipticL2
  RealMetricBackground
  CurrentMapDifferential SymmetricForms SymmetricOperatorNorm SymmetricOperatorBoundary EllipticInnerTwoForm EllipticSystemForms
  MeasureUP MeasureBasic MeasureSplit MeasureRestriction MeasureIntegralUP MeasureSubsetIntegral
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
  DirichletGradientCoordinateMoments NearIdentityLoadNorm BallNearIdentitySolution InteriorCorrectedLaplaceData.
From Menne2013 Require Import InteriorValueLoneBound InteriorLoneDifference.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorPerturbedEstimate.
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

Local Lemma ball_as_norm_domain a r : B a r = U a r.
Proof.
by apply/seteqP; split=> x; rewrite /metric_open_ball /= metric_sym inner_metric_distanceE.
Qed.

Local Lemma reference_laplace_strong (A0 : A) :
  (forall v w, elliptic_form_value A0 v w=dot v w) -> @is_strong_ellipticity_bound R m k A0 1.
Proof.
move=> hRef; split; first exact ltr01.
move=> phi hPhi.
have [_ [b [_ hb]]] := @giusti_10_3_smooth_test_quadratic_moments R m k setT phi hPhi.
have hI := (@restricted_integral_zero_extension_iff R T Leb hLeb setT _ _ (measure_measurable_whole hLeb)).1 hb.
exists b,b; split; last by split=> //; rewrite mul1r.
have e : (fun x : T => elliptic_form_value A0 (d setT phi x) (d setT phi x)) = Sq (d setT phi).
  by apply: funext=> x; rewrite hRef inner_norm_sqr.
by rewrite /is_elliptic_energy e.
Qed.

Local Lemma finite_lp_on_smaller_ball (a : T) (r : R) (F : T -> R) :
  0 < r -> L (B a r) F -> L (B a (r/2)) F /\ N (B a (r/2)) F <= N (B a r) F.
Proof.
move=> hr hF.
have hS : r/2 <= r by rewrite ler_pdivrMr ?ltr0n // mulr_natr mulr2n lerDl ltW.
have hSub : B a (r/2) `<=` B a r by move=> x hx; exact: lt_le_trans hx hS.
have hW := @elliptic_open_ball_measurable R m a (r/2).
have hM := @measure_restrict_measurable R T Leb (B a r) (B a (r/2)) hW.
have hp1 : 1 <= p := le_trans (ler1n R 2) hp.
have hR := @gt_7_2_restriction_lp_bound R T (mu (B a r)) (hm (B a r)) p hp1
  (B a (r/2)) hM F hF.
have e : measure_restrict (mu (B a r)) (B a (r/2)) = mu (B a (r/2)).
  apply: funext=> S; rewrite /measure_restrict.
  congr (Leb _); apply/seteqP; split=> x; first by move=> [].
  by move=> [hx hs]; split; [exact: hSub|split].
by rewrite e in hR.
Qed.

Theorem menne_3_4_perturbed_ball_estimate_in_lp :
  exists (A0 : A) (eps C : R), (forall v w, elliptic_form_value A0 v w=dot v w) /\ 0 < eps /\ 0 < C /\
  forall (a : T) r delta (coeff : X -> A) (u : X -> Y) (F load : X -> H) b j,
    0 < r -> 0 <= delta ->
    (forall x, B a r x -> (op (A0-coeff x)%R <= delta%:E)%E) ->
    (forall v w, is_borel_function (fun x : T => (elliptic_form_value (coeff x) v w : RT))) ->
    (forall j, L2 (B a r) (fun x => u x j)) ->
    (forall i j, has_weak_derivative (hB a r) (gt_one_coordinate_multiindex i)
      (fun x => u x j) (fun x => F x (ex i) j)) ->
    MY (B a r) u -> I (B a r) (Val u) j ->
    M (B a r) F -> I (B a r) (Sq F) b -> L (B a r) (Len F) ->
    M (B a r) load -> L (B a r) (Len load) -> Eq (B a r) coeff F load ->
    N (B a (r/2)) (Len F) <= C*(real_power r power*j + delta*N (B a r) (Len F) + N (B a r) (Len load)).
Proof.
have hp1 : (1:R) <= p := le_trans (ler1n R 2) hp.
have [A0 [eps [K [hRef [he [hK hSolve]]]]]] :=
  @menne_3_2_ball_sobolev_dirichlet_with_quadratic_data R n k p hp hmP.
have [A1 [hRef1 hA1]] := @elliptic_inner_two_form_exists R H dot hH.
have eA0 : A0=A1.
  apply: sform_ext=> /tupleP [x t]; case/tupleP: t=> y t; rewrite (tuple0 t).
  change (elliptic_form_value A0 x y=elliptic_form_value A1 x y).
  by rewrite hRef hRef1.
have hA0 : (op A0 <= 1%:E)%E by rewrite eA0.
have hS := reference_laplace_strong hRef.
have [C1 [hC1 hHarmonic]] := @menne_3_4_harmonic_half_ball_gradient_lp R n k A0 1 1
  (lexx _) hA0 hS p hp1.
pose S := real_power v0 (1-p^-1).
pose C2 := C1*S+1.
pose C := 1+Num.max C1 (C2*(2*K)).
have hS0 : 0 <= S := real_power_nonnegative _ _.
have hC20 : 0 <= C2 by rewrite /C2 addr_ge0 ?ler01 ?mulr_ge0.
have hC0 : 0 < C by rewrite /C ltr_wpDr ?ltr01 // le_max hC1.
have hC1M : C1 <= Num.max C1 (C2*(2*K)) by rewrite le_max lexx.
have hC1C : C1 <= C by rewrite /C; lra.
have hC2M : C2*(2*K) <= Num.max C1 (C2*(2*K)) by rewrite le_max lexx orbT.
have hC2C : C2*(2*K) <= C by rewrite /C; lra.
exists A0,eps,C; split; first exact hRef.
split; first exact: (andP he).1.
split; first exact hC0.
move=> a r delta coeff u F load b j hr hd hA hBorel hu hWeak huM huJ hF hb hFL hLoad hLoadL hEq.
have [hG [hGL [hGN hGEq]]] := @menne_3_4_corrected_laplace_data R n k (B a r) p A0 coeff hRef hBorel
  F load b delta hd hA hF hb hLoad hFL hLoadL hEq.
pose G x := load x+@giusti_10_42_divergence_flux R m k (A0-coeff x) (F x).
have eU := ball_as_norm_domain a r.
have hClose0 x : U a r x -> (op (A0-A0)%R <= eps%:E)%E.
  move=> _.
  rewrite subrr (symmetric_operator_zero GH.1 (@scalar_absolute_value_norm R).1).
  exact: (ltW (andP he).1 : (0:R) <= eps).
have hConstBorel x y : is_borel_function (fun _ : T => (elliptic_form_value A0 x y : RT)).
  apply: continuous_borel_function.
  exact: cst_continuous.
have hGU : M (U a r) G by rewrite -eU; exact hG.
have hGLU : L (U a r) (Len G) by rewrite -eU; exact hGL.
have [v [Dv [hD0 [hDL0 [hV [hDV [hV2 [hData hVEq]]]]]]]] :=
  hSolve a r hr (fun _ => A0) G hClose0 hConstBorel hGU hGLU.
have [bv [cv [hD2 [hVQ [hVP _]]]]] := hData.
rewrite -eU in hD0 hDL0 hV2 hD2 hVQ hVEq.
have hVD i l : has_weak_derivative (hB a r) (gt_one_coordinate_multiindex i)
    (fun x => v x l) (fun x => Dv x (ex i) l).
  have hSub : B a r `<=` U a r by rewrite eU.
  exact: (@giusti_10_3_weak_derivative_restrict R m (B a r) (U a r) (hB a r) (hU a r)
    hSub 1%N (gt_one_coordinate_multiindex i) _ _ (hDV i l).2).
have hVeq0 phi : is_elliptic_system_test (B a r) phi ->
    exists l, I (B a r) (fun x => dot (Dv x) (d (B a r) phi x)) l /\
      I (B a r) (fun x => dot (G x) (d (B a r) phi x)) l.
  move=> hPhi; have [l [hl hlG]] := hVEq phi hPhi.
  have e : (fun x => elliptic_form_value A0 (Dv x) (d (B a r) phi x)) =
      (fun x => dot (Dv x) (d (B a r) phi x)).
    by apply: funext=> x; rewrite hRef.
  change (I (B a r) (fun x => elliptic_form_value A0 (Dv x) (d (B a r) phi x)) l) in hl.
  rewrite e in hl.
  by exists l.
have hSE : @is_strongly_elliptic_form R m k A0 by exists 1.
have [w [hW hAW]] := @menne_3_4_harmonic_difference_for_equal_loads R m k a r hr A0 hRef hSE u v F Dv G b bv
  (fun l => conj (hu l) (hV2 l)) (fun i l => conj (hWeak i l) (hVD i l))
  hF hD0 hb hD2 hGEq hVeq0.
have hVmeas : MY (B a r) v.
  apply: (@giusti_10_61_euclidean_value_measurable R T k (mu (B a r)) (hm (B a r)) v).
  by move=> l; exact: (hV2 l).2.1.
have hNomMeas := @elliptic_inner_norm_measurable R T (mu (B a r)) H dot hH _ (hm (B a r)) hD0.
have hN0 := @measure_lp_norm_nonnegative R T H NH GH (mu (B a r)) p (partial_function_total (Dv : T -> HN))
  (hm (B a r)) hp1 hNomMeas.
have hNf : (Lp (B a r) Dv < +oo)%E := le_lt_trans hDL0 (ltry _).
have hFin : Lp (B a r) Dv \is a fin_num by rewrite ge0_fin_numE.
have eNorm : Lp (B a r) Dv=(fine (Lp (B a r) Dv))%:E := esym (fineK hFin).
have [hDL [hDN hDC]] := @menne_3_2_gradient_lp_coordinates R T m k (mu (B a r)) (hm (B a r)) Dv
  p _ hp1 hD0 eNorm.
have hDNorm : N (B a r) (Len Dv) <= 2*K*N (B a r) (Len G).
  move: hDL0; by rewrite eNorm lee_fin -hDN.
pose V := v0*r^+m.
have hV0 : 0 < V := mulr_gt0 (euclidean_unit_ball_volumeE R m).2 (exprn_gt0 _ hr).
have hVol : mu (B a r) setT=V%:E.
  rewrite /measure_restrict setIT eU.
  have e : U a r=[set x : T | `|x-a| < r] by apply/seteqP; split=> x; rewrite /= inner_norm_topologyE.
  by rewrite e euclidean_ball_measure.
have [jv [hVJ hVBound]] := @menne_3_4_zero_trace_correction_lone R T Y (@euclidean_inner_product R k)
  hY (mu (B a r)) (hm (B a r)) v (Len Dv) p V r cv bv
  hp hV0 hr hVol hVmeas hVQ hDL (fun x => inner_norm_nonnegative hH (Dv x)) hD2 hVP.
have [jw [hWJ hWBound]] := @menne_3_4_value_lone_difference R T Y (@euclidean_inner_product R k)
  hY k ey (@coordinate_basisP R k) (mu (B a r)) (hm (B a r)) u v j jv huM hVmeas huJ hVJ.
have hWJ0 : I (B a r) (Val w) jw.
  apply: (@measure_integral_almost_equal R T (mu (B a r)) (hm (B a r)) _ _ _ hWJ).
  apply: (@measure_almost_everywhere_mono R T (mu (B a r)) (hm (B a r)) _ _ _ hAW)=> x [hW0 _].
  exists (NY (w x))%:E; by rewrite !real_total_integrand_graph hW0.
have hs : r/2 <= r by rewrite ler_pdivrMr ?ltr0n // mulr_natr mulr2n lerDl ltW.
have hSub : B a (r/2) `<=` B a r by move=> x hx; exact: lt_le_trans hx hs.
have [hHL hHBound] := @hHarmonic (B a r) w hW a r jw hr (fun _ hx => hx) hWJ0.
pose gradW := @current_map_differential R m k (B a r) w.
have [hDvL hDvN] := @finite_lp_on_smaller_ball a r (Len Dv) hr hDL.
have [hFL' _] := @finite_lp_on_smaller_ball a r (Len F) hr hFL.
pose s := B a (r/2).
have emu : measure_restrict (mu (B a r)) s=mu s.
  apply: funext=> E; rewrite /measure_restrict.
  congr (Leb _); apply/seteqP; split=> x; first by move=> [].
  by move=> [hx hE]; split; [exact: hSub|split].
have hAS := @measure_restrict_almost_everywhere R T (mu (B a r)) (hm (B a r)) s _ hAW.
rewrite emu in hAS.
have hDom : measure_almost_everywhere (mu s) [set x : T | Len F x <= Len gradW x+Len Dv x].
  apply: (@measure_almost_everywhere_mono R T (mu s) (hm s) _ _ _ hAS)=> x [_ hDx].
  have e : F x=gradW x+Dv x by rewrite /gradW -hDx subrK.
  by change (NH (F x) <= NH (gradW x)+NH (Dv x)); rewrite {1}e; exact: real_seminorm_triangle GH.1 _ _.
have hSum := @total_scalar_lp_add R T (mu s) (hm s) p%:E _ _ hHL hDvL.
have [_ hN] := @menne_3_2_positive_lp_almost_domination R T (mu s) (hm s) p
  (Len F) (fun x => Len gradW x+Len Dv x) hSum hFL'.2.1
  (fun _ => inner_norm_nonnegative hH _)
  (fun _ => addr_ge0 (inner_norm_nonnegative hH _) (inner_norm_nonnegative hH _)) hDom.
have hTri := @function_seminorm_triangle R T _ _ (@finite_total_scalar_lp_norm_laws R T (mu s) (hm s) p%:E)
  _ _ hHL hDvL.
have hScale : 0 <= C1*real_power r power := mulr_ge0 hC1 (real_power_nonnegative _ _).
have h := le_trans hN (le_trans hTri (lerD (le_trans hHBound (ler_wpM2l hScale hWBound)) hDvN)).
have hVRadius : r*real_power V (1-p^-1)=S*real_power r (-power).
  have hp0 : 0 < p := lt_le_trans ltr01 hp1.
  have hp2 := lt_le_trans (ltr1n R 2) hp.
  have e1 : 0 < 1-p^-1 by rewrite subr_gt0 invr_lt1 ?unitfE ?gt_eqF //.
  have hv := (euclidean_unit_ball_volumeE R m).2.
  rewrite /V /S (@real_power_product R v0 (r^+m) (1-p^-1) (ltW hv) (exprn_ge0 _ (ltW hr))).
  rewrite -(@real_power_natural_exponent R r m (ltW hr)).
  rewrite (@real_power_positive_iterate R r m%:R (1-p^-1) (ltW hr) (ltr0n R m) e1).
  have e : r*(real_power v0 (1-p^-1)*real_power r (m%:R*(1-p^-1))) =
      real_power v0 (1-p^-1)*(r*real_power r (m%:R*(1-p^-1))) by ring.
  rewrite e -{1}(real_power_one_exponent (ltW hr)) -(@real_power_add_exponents_positive R r _ _ hr).
  congr (real_power v0 (1-p^-1)*real_power r _); ring.
rewrite hVRadius in hVBound.
have hh := le_trans h (lerD (ler_wpM2l hScale (lerD (lexx j) hVBound)) (lexx _)).
have eCancel : real_power r power*real_power r (-power) = 1.
  by rewrite -(@real_power_add_exponents_positive R r _ _ hr) addrN real_power_zero_exponent.
have eFinal : C1*real_power r power*(j+S*real_power r (-power)*N (B a r) (Len Dv))+
    N (B a r) (Len Dv)= C1*(real_power r power*j)+C2*N (B a r) (Len Dv).
  have e2 : C1*real_power r power*(j+S*real_power r (-power)*N (B a r) (Len Dv))+
      N (B a r) (Len Dv) =
    C1*(real_power r power*j)+(C1*S*(real_power r power*real_power r (-power))+1)*N (B a r) (Len Dv)
    by ring.
  by rewrite e2 eCancel mulr1 /C2.
rewrite eFinal in hh.
have hh0 := le_trans hh (lerD (lexx _) (ler_wpM2l hC20 hDNorm)).
have hLoadN := @function_seminorm_nonnegative R T _ _
  (@finite_total_scalar_lp_norm_laws R T (mu (B a r)) (hm (B a r)) p%:E) _ hLoadL.
have hGradN := @function_seminorm_nonnegative R T _ _
  (@finite_total_scalar_lp_norm_laws R T (mu (B a r)) (hm (B a r)) p%:E) _ hFL.
have h2K : 0 <= 2*K := mulr_ge0 (ler0n R 2) (ltW hK).
have hGN0 := ler_wpM2l hC20 (ler_wpM2l h2K hGN).
have hh1 := le_trans hh0 (lerD (lexx _) hGN0).
have eN : C2*(2*K*(N (B a r) (Len load)+delta*N (B a r) (Len F))) =
    (C2*(2*K))*(N (B a r) (Len load)+delta*N (B a r) (Len F)) by ring.
rewrite eN in hh1.
have hj0 : 0 <= j.
  have h0 := @total_integral_nonnegative R T (mu (B a r)) _ _ (hm (B a r))
    (fun x => inner_norm_nonnegative hY (u x)) huJ.
  by move: h0; rewrite lee_fin.
have hValueBound := ler_wpM2r (mulr_ge0 (real_power_nonnegative _ _) hj0) hC1C.
have hLoadBound := ler_wpM2r (addr_ge0 hLoadN (mulr_ge0 hd hGradN)) hC2C.
apply: le_trans hh1 _.
have e : C*(real_power r power*j+delta*N (B a r) (Len F)+N (B a r) (Len load)) =
  C*(real_power r power*j)+C*(N (B a r) (Len load)+delta*N (B a r) (Len F)) by ring.
rewrite e.
exact: lerD (hValueBound r power) hLoadBound.
Qed.
End InteriorPerturbedEstimate.
