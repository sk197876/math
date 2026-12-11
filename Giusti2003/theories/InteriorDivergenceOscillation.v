(** Giusti (2003), section 10.3, the interior gradient
    comparison used for the divergence problem (10.57).
    Subtract the quadratic Dirichlet solution and apply the
    harmonic gradient oscillation estimate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm InnerNormInequalities InnerNormedTopology InnerProductUP Hom
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasureAlmostUP MeasureAlmostBasic
  PartialFunctionBasic MeasurableFunctionUP SummableRealFunctionUP
  SymmetricForms EllipticSystemForms CurrentMapDifferential
  ClassOneWeakHarmonic EllipticInwardBalls ConstantEllipticHarmonic EllipticHessian EllipticDirectionalDerivative CoveringFamilyUP.
From GT2001 Require Import WeakDerivative SobolevTraceGradientApproximation.
From Giusti2003 Require Import InteriorHarmonicWeakHessian BoundaryWeakComparisonSubtraction.
From Federer Require Import EuclideanRankOneInner SymmetricOperatorNorm TotalScalarLpUP
  RealNormUP HilbertFormCompactness MeasureIntegralGraphEquivalence EllipticLegendreSufficiency
  InnerNormedTopology NormDifferentialUP.
From Giusti2003 Require Import InteriorVolumeHessianComparison InteriorDirichletVolumeSolution DirichletGradientAssembly
  InteriorBallHomothety.
From Federer Require Import RestrictedAlmostEverywhere RestrictedFunctionMeasurability MeasureIntegralAlmostEquality FiniteBorelProductRestriction
  RadialHolderExtensionPolar EuclideanRankOneInner FiniteNormMetricPolish.
From Giusti2003 Require Import BoundaryHessianCentredComparison BoundaryHessianDifferenceMoments BoundaryActualTraceErrors.
From Giusti2003 Require Import InteriorVolumeHessianSplit InteriorHarmonicHessianBounds
  InteriorHessianComparisonMoments InteriorHessianMomentRestriction.
From Giusti2003 Require Import InteriorDirichletVolumeSolution InteriorHomogeneousComparison
  InteriorHarmonicGradientOscillation BoundaryTraceDifferenceMoment BoundarySquareRestriction.
From Federer Require Import MeasurableTotalBasic LatticeL1ApproximationLaws Bilinear
  MeasureIntegralUniqueness NormOpenDomainLaws HomCompositionDeterminant
  EllipticTestGradient EllipticLocalMeasurability.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorDivergenceOscillation.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation U z r := (metric_open_ball z r).
Local Notation hU z r := (@elliptic_euclidean_ball_interior R m z r).
Local Notation mu z r := (measure_restrict Leb (U z r)).
Local Notation hm z r := (measure_restrict_is_measure hLeb (U z r)).
Local Notation I z r g a := (is_measure_integral (mu z r) (real_total_integrand g) a%:E).
Local Notation M z r T f := (is_measure_measurable_function (mu z r) (partial_function_total (f : E -> T))).
Local Notation MY z r f a := (M z r YT f /\ I z r (fun x => (NY (f x))^+2) a).
Local Notation MH z r f a := (M z r HT f /\ I z r (fun x => (NH (f x))^+2) a).
Local Notation D z r f := (@current_map_differential R m k (U z r) f).
Local Notation e := (@coordinate_basis R m).
Local Notation wd z r f i g := (@has_weak_derivative R m (U z r) (hU z r) 1%N
  (gt_one_coordinate_multiindex i) f g).
Local Notation Dw z r f i := (@elliptic_directional_derivative R m k (U z r) (e i) f).
Local Notation NX := (inner_norm hX).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation op := (symmetric_operator_norm GH.1 (fun z : R^o => Num.norm z)).
Local Notation rank := (@euclidean_rank_one_hom R m k).
Local Notation dotH := (@euclidean_hom_inner_product R m k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation build := (@giusti_10_61_assemble_gradient R m k).
Local Notation col W := (fun i x => build (fun l j => W i l j x)).
Local Notation transpose W := (fun i l => W l i).
Local Notation sq G := (fun x => \sum_(i < m) (NH (G i x))^+2).
Local Notation column f := (fun x => (NH (f x))^+2).
Local Notation shift P L := (fun i x => P i x-L i).
Variable A : S_m H R^o 2.
Variables c M0 : R.
Hypotheses (hc : 0 < c) (hM0 : 0 <= M0) (hA : (op A <= M0%:E)%E)
  (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <= elliptic_form_value A (rank v w) (rank v w)).
Local Notation a := (elliptic_form_value A).


Theorem giusti_10_57_interior_divergence_gradient_oscillation :
  exists K, 0 <= K /\ forall (z : E) r t, 0 < r -> 0 < t -> t <= r ->
  forall (u : X -> Y) (F f : X -> H) a0 b0 f0,
    MY z r u a0 -> MH z r F b0 -> MH z r f f0 ->
    (forall i j, wd z r (fun x => u x j) i (fun x => F x (e i) j)) ->
    (forall phi, is_elliptic_system_test (U z r) phi -> exists v : R,
      I z r (fun x => a (F x) (D z r phi x)) v /\ I z r (fun x => dotH (f x) (D z r phi x)) v) ->
    forall L q, I z r (column (fun x => F x-L)) q ->
      exists L0 b, I z t (column (fun x => F x-L0)) b /\
        b <= K*((t/r)^+m.+2*q+f0).
Proof.
pose M1 := M0+c.
have hcM : c <= M1 by rewrite /M1 lerDr.
have hM : (op A <= M1%:E)%E.
  apply: le_trans hA _.
  by rewrite lee_fin /M1 lerDl ltW.
have hStrong := @elliptic_legendre_hadamard_sufficiency R m k A c hc hRank.
have [C [hC hOsc]] := @giusti_10_29_interior_harmonic_gradient_oscillation_uniform R m k A c M1 hcM hM hStrong.
pose e0 := 2*(c^-1)^+2.
pose K := 4*C+(4*C+2)*e0.
have he00 : 0 <= e0 := mulr_ge0 (ler0n R 2) (sqr_ge0 _).
have hK0 : 0 <= 4*C by rewrite mulr_ge0 ?ler0n.
have hK1 : 0 <= (4*C+2)*e0 by rewrite mulr_ge0 ?addr_ge0 ?ler0n.
exists K; split; first exact: addr_ge0 hK0 hK1.
move=> z r t hr ht htR u F f a0 b0 f0 hu hF hf hW hEq L q hQ.
pose g := (fun _ : X => (0:Y)).
have hg : MY z r g 0.
  split; first exact: (@measurable_total_constant R E YT (mu z r) (hm z r) 0).
  have eG : (fun x => (NY (g x))^+2)=(fun _ : E => (0:R)).
    by apply: funext=> x; rewrite /g inner_norm0 expr0n.
  by rewrite eG; exact: (@real_total_zero_integral R E (mu z r) (hm z r)).
pose V := [set x : E | NX (x-z)<r].
have eV : V=U z r.
  apply/seteqP; split=> x; by rewrite /metric_open_ball /= metric_sym inner_metric_distanceE.
have hfV : is_measure_measurable_function (measure_restrict Leb V) (partial_function_total (f : E -> HT)) /\
    is_measure_integral (measure_restrict Leb V) (real_total_integrand (column f)) f0%:E.
  by rewrite eV.
have hgV : is_measure_measurable_function (measure_restrict Leb V) (partial_function_total (g : E -> YT)) /\
    is_measure_integral (measure_restrict Leb V) (real_total_integrand (fun x => (NY (g x))^+2)) (0:R)%:E.
  by rewrite eV.
have hData := @giusti_10_33_ball_dirichlet_solution R n k A c hc hRank z r hr f g f0 0.
have [v [G [theta [p [b [a_j [b_j [hv0 [hG0 [hDer [hGD0 [_ [hGQ _]]]]]]]]]]]]] :=
  hData hfV hgV.
have hbCap : b <= e0*f0 by move: hGQ; rewrite /e0 mulr0 addr0.
have hv : MY z r v p by rewrite -eV; exact: hv0.
have hG : MH z r G b by rewrite -eV; exact: hG0.
have hGD phi : is_elliptic_system_test (U z r) phi -> exists s : R,
    I z r (fun x => a (G x) (D z r phi x)) s /\
    I z r (fun x => dotH (f x) (D z r phi x)+dotY (g x) (phi x)) s.
  by rewrite -eV; exact: hGD0 phi.
have eU := @elliptic_open_ball_measurable R m z r.
have hDer' i j : wd z r (fun x => v x j) i (fun x => G x (e i) j).
  have hD (U0 V0 : set E) (h0 : forall x, U0 x -> norm_domain_interior NX U0 x)
      (h1 : forall x, V0 x -> norm_domain_interior NX V0 x) : U0=V0 ->
      @has_weak_derivative R m U0 h0 1%N (gt_one_coordinate_multiindex i) (fun x => v x j) (fun x => G x (e i) j) ->
      @has_weak_derivative R m V0 h1 1%N (gt_one_coordinate_multiindex i) (fun x => v x j) (fun x => G x (e i) j).
    move=> e; subst V0; by have -> : h1=h0 by apply: Prop_irrelevance.
  exact: (@hD V (U z r) _ (hU z r) eV (hDer i j)).
have hCmp phi (hPhi : is_elliptic_system_test (U z r) phi) : exists v0,
    I z r (fun x => a (F x) (D z r phi x)) v0 /\ I z r (fun x => a (G x) (D z r phi x)) v0.
  have [v0 [hFp hf0]] := hEq phi hPhi.
  have [w0 [hGp hF0]] := hGD phi hPhi.
  have eZ : (fun x => dotH (f x) (D z r phi x)+dotY (g x) (phi x)) =
      (fun x => dotH (f x) (D z r phi x)).
    by apply: funext=> x; rewrite /g (bil0l (inner_bilinear hY)) addr0.
  rewrite eZ in hF0.
  have eW : w0=v0 := EFin_inj (measure_integral_unique hF0 hf0).
  by subst w0; exists v0.
have [w [hHarm hAgree]] := @giusti_10_32_interior_homogeneous_comparison R m k z r hr A (ex_intro _ c hStrong)
  u v F G a0 p b0 b hu hv hF hG hW hDer' hCmp.
have hBase := @hom_rank_one_baseP R X Y m k e (@coordinate_basisP R m)
  (@coordinate_basis R k) (@coordinate_basisP R k).
have hSep := @finite_norm_metric_separable R H NH (inner_norm_real_norm hH) _ _ hBase.
have hShiftFM := @giusti_10_39_shifted_column_measurable R E m k (mu z r) (hm z r) F L hF.1.
have [wq [[hWm hWq] hWQ]] := @giusti_10_25_field_difference_moment R E H dotH hH (mu z r) (hm z r)
  hSep (fun x => F x-L) G q b (conj hShiftFM hQ) hG.
have hWQI : I z r (column (fun x => D z r w x-L)) wq.
  apply: (@measure_integral_almost_equal R E (mu z r) (hm z r) _ _ _ hWq).
  apply: (@measure_almost_everywhere_mono R E (mu z r) (hm z r) _ _ _ hAgree)=> x [_ hx].
  exists ((NH (D z r w x-L))^+2)%:E; rewrite !real_total_integrand_graph hx.
  by rewrite [F x-G x-L]addrAC.
have [avg [wqt [_ [hWqt /andP[_ hWqtQ]]]]] :=
  @hOsc (U z r) (hU z r) eU w hHarm z r t wq L ht htR (fun x hx => hx) hWQI.
pose L0 := build avg.
have hSub : U z t `<=` U z r by move=> x hx; exact: lt_le_trans hx htR.
have hMeas := @elliptic_open_ball_measurable R m z t.
have [hGt [bt [hbT hbTQ]]] := @giusti_10_3_square_moment_restrict R E H dotH hH Leb hLeb
  (U z r) (U z t) hSub hMeas G b hG.1 hG.2.
have hGneg : MH z t (fun x => -G x) bt.
  split.
  - have hZero := @measurable_total_constant R E HT (mu z t) (hm z t) 0.
    have hi := @giusti_10_5_actual_field_difference_measurable R E H dotH hH (mu z t) (hm z t)
      hSep (fun _ => 0) G hZero hGt.
    have e1 : (fun x => (0:H)-G x)=(fun x => -G x) by apply: funext=> x; rewrite sub0r.
    by rewrite e1 in hi.
  have e1 : column (fun x => -G x)=column G by apply: funext=> x; rewrite inner_normN.
  by rewrite e1.
have hDw := @elliptic_restricted_continuous_field_measurable R m H dotH hH (U z r) (U z t) (D z r w)
  hSub (@elliptic_gradient_hilbert_continuous R m k (U z r) w (hHarm.1 1%N)).
have hDwM := @giusti_10_39_shifted_column_measurable R E m k (mu z t) (hm z t) (D z r w) L0 hDw.
have [p0 [[hpM hp0] hP0]] := @giusti_10_25_field_difference_moment R E H dotH hH (mu z t) (hm z t)
  hSep (fun x => D z r w x-L0) (fun x => -G x) wqt bt (conj hDwM hWqt) hGneg.
have hAt := @almost_everywhere_for_restricted_measure R E (mu z r) (hm z r) (U z t) _ hAgree.
rewrite (@measure_restrict_nested_subset R E Leb (U z r) (U z t) hSub) in hAt.
have hpI : I z t (column (fun x => F x-L0)) p0.
  apply: (@measure_integral_almost_equal R E (mu z t) (hm z t) _ _ _ hp0).
  apply: (@measure_almost_everywhere_mono R E (mu z t) (hm z t) _ _ _ hAt)=> x [_ hx].
  exists ((NH (F x-L0))^+2)%:E; rewrite !real_total_integrand_graph hx.
  by rewrite opprK addrAC subrK.
exists L0,p0; split=> //.
pose c0t := (t/r)^+m.+2.
have ht0 : 0 <= t/r by rewrite divr_ge0 ?ltW.
have htr1 : t/r <= 1 by rewrite ler_pdivrMr // mul1r.
have htB : 0 <= c0t <= 1.
  by rewrite /c0t exprn_ge0 // exprn_ile1.
have hb0 : 0 <= b.
  have h := @total_integral_nonnegative R E (mu z r) _ _ (hm z r) (fun x => sqr_ge0 _) hG.2.
  by rewrite lee_fin in h.
have hq0 : 0 <= q.
  have h := @total_integral_nonnegative R E (mu z r) _ _ (hm z r) (fun x => sqr_ge0 _) hQ.
  by rewrite lee_fin in h.
have hf0P : 0 <= f0.
  have h := @total_integral_nonnegative R E (mu z r) _ _ (hm z r) (fun x => sqr_ge0 _) hf.2.
  by rewrite lee_fin in h.
have hw0 : wqt <= 2*C*(c0t*q+b).
  apply: le_trans hWqtQ _.
  have hT := @ler_wpM2l R (C*c0t) (mulr_ge0 hC (andP htB).1) _ _ (le_trans (ler_norm wq) hWQ).
  apply: le_trans hT _.
  have eQ : C*c0t*(2*(q+b)) = 2*C*(c0t*q+c0t*b) by ring.
  rewrite eQ; apply: (@ler_wpM2l R _ (mulr_ge0 (ler0n R 2) hC)).
  rewrite lerD2l -[b in leRHS]mul1r.
  exact: (@ler_wpM2r R _ hb0 _ _ (andP htB).2).
apply: le_trans (le_trans (ler_norm p0) hP0) _.
have hStep := @ler_wpM2l R 2 (ler0n R 2) _ _ (lerD hw0 hbTQ).
apply: le_trans hStep _.
have eR : 2*(2*C*(c0t*q+b)+b)=4*C*(c0t*q)+(4*C+2)*b by ring.
rewrite eR.
apply: le_trans (lerD (lexx _) (@ler_wpM2l R _ (addr_ge0 hK0 (ler0n R 2)) _ _ hbCap)) _.
have eK : K*(c0t*q+f0) =
    (4*C*(c0t*q)+(4*C+2)*(e0*f0))+((4*C+2)*e0*(c0t*q)+4*C*f0) by rewrite /K; ring.
rewrite eK lerDl.
exact: addr_ge0
  (mulr_ge0 (mulr_ge0 (addr_ge0 hK0 (ler0n R 2)) he00) (mulr_ge0 (andP htB).1 hq0))
  (mulr_ge0 hK0 hf0P).
Qed.
End InteriorDivergenceOscillation.
