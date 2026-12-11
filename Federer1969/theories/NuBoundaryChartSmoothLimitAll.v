(** Federer (1969), 4.1.14–15, pp. 370–372, and 4.2.17(2),
    p. 414. Uniform smooth approximations with a common
    Lipschitz bound give modular flat convergence of the
    images of an original integral current. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal topology.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric NormDifferentialUP NormRegularity NormOpenDomainLaws
  InnerNorm HilbertFormCompactness SmoothCompactSet LipschitzUP LipschitzBasic
  LipschitzNeighbourhoodRetractUP CurrentSpaces CurrentBoundary
  CurrentMassSealed CurrentMassBasic CurrentNormalMass
  CurrentSupportGeometry CurrentFlatSequenceLimits NormalCurrentsUP
  NormalCurrentFiniteMass FlatCurrentsUP FlatCurrentFinite
  IntegralCurrentClassesUP IntegralCurrentInclusions IntegralCurrentMonotone
  RectifiableCurrentApproximationUP RectifiableCurrentBasic
  RectifiableCurrentPushforward
  CurrentLipschitzCompactImage
  CurrentMapDifferential CurrentSmoothApproximationUP
  CurrentCompactPushforwardAlgebra CurrentCompactMapProper
  CurrentPushforwardDataIndependence
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBoundary
  CurrentFlatSmoothPushforward CurrentLipschitzImageOriginalApproximation
  SmoothLipschitzDifferentialRestriction FlatCompactnessRetraction
  FlatChainsModNuSize NuBoundaryChartIntegralLimit.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuBoundaryChartSmoothLimitAll.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C p := (@current_space R h2 n Full hFull p).
Local Notation M p := (@CurrentMass.value R h2 n p Full hFull).
Local Notation N p := (@current_normal_mass R h2 n Full hFull p).
Local Notation Flat p := (@is_flat_current R h2 n p Full hFull).
Local Notation I p K :=
  (@is_integral_current_supported_in R h2 n Full hFull p K).
Local Notation Reg p K :=
  (@is_rectifiable_current_supported_in R h2 n p Full hFull K).
Local Notation bd p := (@current_boundary R h2 n p Full hFull).
Local Notation power p L := (Num.max (L ^+ p) (L ^+ p.-1)).
Local Notation car := smooth_compact_carrier.
Local Notation Index := (smooth_compact_set hNX Full).
Local Notation Loc f := (@is_locally_metric_lipschitz R XT XT Full f).
Local Notation Bound f L := (@is_metric_lipschitz_bound R XT XT Full f L).
Local Notation img := (fun (x : X) (_ : True) => Logic.I).
Local Notation Push p f l T hT :=
  (@CurrentFlatLipschitzPushforward.value R h2 n n p Full Full hFull hFull
    f img l T hT).
Variable K : Index.

(** Source for [nu_boundary_chart_integral_push_normal_bound]: the
    mass and boundary image laws of Federer 4.1.14, p. 371, bound
    normal mass in every degree. Degree zero uses only mass. *)
Local Lemma nu_boundary_chart_integral_push_normal_bound m (P : C m)
    (hPK : I m K P) (hPF : Flat m P) (D : Index)
    (f : X -> X) (hF : Loc f) (L : R) :
  Bound f L -> (forall x, car K x -> car D (f x)) ->
  I m D (Push m f hF P hPF) /\
  (N m (Push m f hF P hPF) <= (power m L)%:E * N m P)%E.
Proof.
move=> hLip hD.
have hPR := integral_current_is_rectifiable_supported hPK.
pose J := @current_lipschitz_compact_image R n n Full Full hFull f img hF K.
have hJD : car J `<=` car D.
  rewrite current_lipschitz_compact_image_carrier.
  by move=> y [x hx <-]; exact: hD.
have hPOut : Reg m D (Push m f hF P hPF).
  apply: (@rectifiable_current_compact_monotone R h2 n Full hFull J D hJD m).
  exact: (@rectifiable_current_lipschitz_pushforward R h2 n n m
    Full Full hFull hFull f img hF K P hPF hPR).
have hMP := @flat_compactness_push_mass R h2 n f hF m P L hPF
  (rectifiable_current_finite_mass hPR) hLip.
rewrite (@flat_compactness_push_value R h2 n f hF m P hPF) in hMP.
case: m P hPK hPF hPR hPOut hMP => [|j] P hPK hPF hPR hPOut hMP.
- split; first exact hPOut.
  rewrite !current_normal_mass_zero_degree !expr0 maxxx mul1e.
  by move: hMP; rewrite expr0 mul1e.
have hBR := hPK.2.
have hBF : Flat j (bd j P).
  exists K; exact: rectifiable_current_flat_supported.
have eB := @current_flat_lipschitz_pushforward_boundary R h2 n n j
  Full Full hFull hFull f img hF P hPF hBF.
split.
  split; first exact hPOut.
  rewrite eB; apply: (@rectifiable_current_compact_monotone R h2 n
    Full hFull J D hJD j).
  exact: (@rectifiable_current_lipschitz_pushforward R h2 n n j
    Full Full hFull hFull f img hF K _ hBF hBR).
rewrite !current_normal_mass_positive_degree eB.
have hMB := @flat_compactness_push_mass R h2 n f hF j (bd j P) L hBF
  (rectifiable_current_finite_mass hBR) hLip.
rewrite (@flat_compactness_push_value R h2 n f hF j (bd j P) hBF) in hMB.
have hPowL : ((L ^+ j.+1)%:E <= (power j.+1 L)%:E)%E.
  by rewrite lee_fin le_max lexx.
have hPowB : ((L ^+ j)%:E <= (power j.+1 L)%:E)%E.
  by rewrite lee_fin le_max lexx orbT.
have hFinite : M j.+1 P \is a fin_num.
  rewrite ge0_fin_numE ?current_mass_nonnegative //.
  exact: rectifiable_current_finite_mass hPR.
rewrite muleDr ?fin_numE ?(fin_num_adde_defr _ hFinite) //.
apply: leeD.
- exact: le_trans hMP (lee_wpmul2r (current_mass_nonnegative P) hPowL).
exact: le_trans hMB (lee_wpmul2r (current_mass_nonnegative (bd j P)) hPowB).
Qed.

(** Source for [nu_boundary_chart_smooth_integral_limit_all]:
    compare an original smooth approximating family of
    Federer 4.1.14, p. 370, in the modular flat size by the
    compactness of 4.2.17(2), p. 414, for images of the fixed
    ordinary integral current. The compact target index is
    common to the smooth images and the limiting image. *)
Theorem nu_boundary_chart_smooth_integral_limit_all m (P : C m)
    (hPK : I m K P) (hPF : Flat m P) (D : Index)
    (f : X -> X) (hF : Loc f) (a : nat -> X -> X) (L : R)
    (hA : forall i, Loc (a i)) :
  @is_metric_lipschitz_neighbourhood_retract R XT Full (car D) ->
  (forall i, norm_class_all_orders hNX hNX Full (a i)) ->
  (forall i, Bound (a i) L) ->
  (forall i x, car K x -> car D (a i x)) ->
  (forall x, car K x -> norm_domain_interior NX (car D) (f x)) ->
  (forall eps : R, 0 < eps -> exists N0, forall i, (N0 <= i)%N ->
    forall x, car K x -> NX (a i x - f x) < eps) ->
  forall eps : R, 0 < eps -> exists N0, forall i, (N0 <= i)%N ->
    (@nu_flat_size R h2 n Full hFull D nu m
      (Push m f hF P hPF - Push m (a i) (hA i) P hPF) < eps%:E)%E.
Proof.
move=> hRet hSmooth hLip hIm hInside hUniform.
have hL0 := (hLip 0%N).1.
have hFApp : @is_current_smooth_approximation R n n Full Full K f a.
  split=> //.
  exists L; split=> // i x hx.
  exact: (@smooth_global_lipschitz_differential_restriction R n n (a i)
    L Full hL0 (hSmooth i) (fun x y => (hLip i).2 x y Logic.I Logic.I)
    hFull x Logic.I).
have hPR := integral_current_is_rectifiable_supported hPK.
have hFPK : @is_flat_current_supported_in R h2 n m Full hFull K P :=
  rectifiable_current_flat_supported hPR.
pose hComp := @flat_supported_current_compact R h2 n m Full hFull K P hFPK.
have hFImg := (@CurrentFlatLipschitzPushforward.laws R h2 n n m Full Full
    hFull hFull f img hF P hPF).2 K hFPK.
have hFlatLim := @current_lipschitz_image_original_approximation_flat R h2
  n n m Full Full hFull hFull f img hF K P hFPK _ hFImg a hFApp D hInside.
have hEq i : Push m (a i) (hA i) P hPF =
  @current_compact_map_pushforward R h2 n n Full Full hFull hFull
    (a i) (current_smooth_approximation_image hFApp i)
    (current_smooth_approximation_class hFApp i) m P hComp.
  pose hProper := @current_compact_map_proper R h2 n n m Full Full hFull P
    (a i) img (norm_class_continuous (hSmooth i 0%N)) hComp.
  rewrite /current_compact_map_pushforward.
  rewrite (@current_flat_lipschitz_pushforward_smooth R h2 n n m
    Full Full hFull hFull (a i) img (hA i) P hPF (hSmooth i) hProper).
  exact: current_pushforward_data_independent.
have hWeak := current_flat_sequence_limit_weak hFlatLim.
pose c := power m L * fine (N m P).
have hPow : 0 <= power m L.
  apply: le_trans (exprn_ge0 m hL0) _.
  by rewrite le_max lexx.
have hP0 := @current_normal_mass_nonnegative R h2 n Full hFull m P.
have hc : 0 <= c := mulr_ge0 hPow (fine_ge0 hP0).
have eN : N m P = (fine (N m P))%:E.
  rewrite fineK // ge0_fin_numE //.
  exact: normal_current_finite_normal_mass
    (integral_current_normal_supported hPK).1.
apply: (@nu_boundary_chart_integral_limit R h2 n nu m D c
  (fun i => Push m (a i) (hA i) P hPF) (Push m f hF P hPF) hRet hc).
  move=> i; have [hI hMass] := @nu_boundary_chart_integral_push_normal_bound
    m P hPK hPF D (a i) (hA i) L (hLip i) (hIm i).
  split=> //.
  by rewrite /c EFinM -eN.
have eFun : (fun i => Push m (a i) (hA i) P hPF) =
  (fun i => @current_compact_map_pushforward R h2 n n Full Full hFull hFull
    (a i) (current_smooth_approximation_image hFApp i)
    (current_smooth_approximation_class hFApp i) m P hComp).
  by apply: funext=> i; exact: hEq.
by rewrite eFun.
Qed.
End NuBoundaryChartSmoothLimitAll.
