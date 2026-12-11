(** Giusti (2003), Proposition 10.3, p. 359. Apply
    Theorem 10.3 to the zero-trace comparison on the interior
    half-cube of radius r/2 and use the Poincaré estimate
    from Proposition 10.2 to control the cutoff term. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions FiniteCoordinates InnerMetric InnerNorm InnerProductUP
  HilbertFormCompactness RealNormUP NormDifferentialUP Hom CurrentMapDifferential
  EllipticSystemForms EllipticSymbolOperator SymmetricForms MeasureUP
  MeasureRestriction MeasureIntegralUP MeasureIntegralGraphEquivalence SummableRealFunctionUP
  PartialFunctionBasic MeasurableFunctionUP TotalScalarLpUP TotalScalarLpClosure
  RealPower EuclideanBallVolume TopologicalBorel TotalScalarCutoff Bilinear
  EuclideanRankOneInner EuclideanStiefelInnerSplitting InnerProductRestriction
  SymmetricOperatorNorm RealMetricBackground BorelFunctionUP BorelFunctionBasic NormRegularity NormRegularityOperations
  HomCompositionDeterminant FiniteNormMetricPolish RadialHolderExtensionPolar
  ExtendedRealOrderLimit EuclideanCoordinateMetric FieldCoordinateFunctional
  EllipticLegendreSufficiency MeasureIntegralUniqueness.
From Giusti2003 Require Import BoundaryHalfCube BoundaryHalfCubeCutoff BoundaryRoundPatchMeasure
  BoundaryZeroExtendedField BoundaryScalarProjectionMoment BoundaryChartZeroTraceTest.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative.
From Giusti2003 Require Import BoundaryLocalisedVolumeHessian BoundaryNormalSecondEstimate BoundaryHessianFullMoment.
From Giusti2003 Require Import BoundaryDirichletVolumeSolution BoundaryScaledFullSupportCutoff BoundaryVolumeHessianBudget.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryHalfCubeVolumeHessian.
Variables (R : realType) (n k : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R m k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation YT := (inner_metric_space hY).
Local Notation HT := (inner_metric_space hH).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation Q := (@giusti_10_7_half_cube R n).
Local Notation Qi s := (@giusti_10_7_half_cube_interior R n s).
Local Notation cube s := (@giusti_10_20_full_cube R n s).
Local Notation half := [set x : E | 0 < @coordinate_head R n x].
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation I W f a := (is_measure_integral (mu W) (real_total_integrand f) a%:E).
Local Notation M W T f := (is_measure_measurable_function (mu W) (partial_function_total (f : E -> T))).
Local Notation MY W f a := (M W YT f /\ I W (fun x => (NY (f x))^+2) a).
Local Notation MH W f a := (M W HT f /\ I W (fun x => (NH (f x))^+2) a).
Local Notation cut W := (@giusti_10_1_zero_field R E _ W).
Local Notation D f := (@current_map_differential R m k setT f).
Local Notation Lim z := (extended_order_limit (fun j => (z j)%:E) 0).
Local Notation rank := (@euclidean_rank_one_hom R m k).
Local Notation dotY := (@euclidean_inner_product R k).
Variables (A : S_m H R^o 2) (c : R).
Hypotheses (hc : 0 < c) (hRank : forall v w, c*(NX v)^+2*(NY w)^+2 <= elliptic_form_value A (rank v w) (rank v w)).
Local Notation a := (elliptic_form_value A).


Local Notation NS := (fun z : R^o => Num.norm z).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation RT := (real_line_metric R).
Local Notation op := (symmetric_operator_norm GH.1 NS).
Local Notation e := (@coordinate_basis R m).
Local Notation W0 r := (r/2).
Local Notation Wsq W x := (\sum_(i < m) \sum_(l < m) \sum_(j < k) (W i l j x)^+2).
Variable M0 : R.
Hypotheses (hM0 : 0 < M0) (hA : (op A <= M0%:E)%E).

Theorem giusti_10_35_half_cube_volume_hessian :
  exists C : R, 0 <= C /\ forall r : R, 0 < r ->
  forall (g : X -> Y) g0, MY (Q r) g g0 ->
  exists (u : X -> Y) (F : X -> H) (theta : nat -> X -> Y)
    p b (a_j b_j : nat -> R) (W : 'I_m -> 'I_m -> 'I_k -> X -> R) w,
    MY half u p /\ MH half F b /\
    (forall phi, is_elliptic_system_test (Q r) phi -> exists s : R,
      I half (fun x => a (F x) (D phi x)) s /\ I half (fun x => dotY (cut (Q r) g x) (phi x)) s) /\
    (forall j, is_elliptic_system_test half (theta j)) /\
    (forall j, MY half (fun x => theta j x-u x) (a_j j)) /\
    (forall j, MH half (fun x => D (theta j) x-F x) (b_j j)) /\ Lim a_j /\ Lim b_j /\
    (forall i l j, total_scalar_lp (mu (Q (W0 r))) (2:R)%:E (W i l j) /\
      has_weak_derivative (Qi (W0 r)) (gt_one_coordinate_multiindex i) (fun x => F x (e l) j) (W i l j)) /\
    I (Q (W0 r)) (fun x => Wsq W x) w /\ w <= C*g0.
Proof.
have [C [hC hZ]] := @giusti_10_33_half_cube_volume_solution R n k A c hc hRank.
have ha : 0 < (1/2:R) := divr_gt0 ltr01 (ltr0n R 2).
have ha1 : (1/2:R) < 1 by rewrite ltr_pdivrMr ?ltr0n // mul1r ltr1n.
have [L [hL hCut]] := @giusti_10_35_scaled_full_support_cutoff R n (1/2) ha ha1.
pose alpha := c/2.
pose C1 := 2*((2*M0+1)/alpha+1).
pose C2 := 2*((alpha+1)/alpha^+2).
pose count : R := ((n* m*k)%N)%:R.
pose Wcount : R := ((n*k+n* m*k)%N)%:R.
pose P := (c^-1)^+2*(3*(k%:R)^+2).
pose S := (Wcount*M0)^+2.
pose T := count*(C1*L^+2*C+3*C2).
pose K := 2*T+P*(1+S*(2*T)).
have hAlpha : 0 < alpha by rewrite /alpha divr_gt0 ?ltr0n.
have h2 : 0 <= (2:R) by rewrite ler0n.
have h3 : 0 <= (3:R) by rewrite ler0n.
have h1C : 0 <= C1.
  exact: mulr_ge0 h2 (addr_ge0 (divr_ge0 (addr_ge0 (mulr_ge0 h2 (ltW hM0)) ler01)
    (ltW hAlpha)) ler01).
have h2C : 0 <= C2 by rewrite /C2 mulr_ge0 // divr_ge0 ?sqr_ge0 // addr_ge0 ?ltW // ler01.
have hP : 0 <= P := mulr_ge0 (sqr_ge0 _) (mulr_ge0 h3 (sqr_ge0 _)).
have [hK hBudget] := @giusti_10_35_volume_hessian_budget R C1 (3*C2) count P S C L
  h1C (mulr_ge0 h3 h2C) (ler0n R _) hP (sqr_ge0 _) hC.
exists K; split; first exact: hK.
move=> r hr g g0 hg.
have [u [F [theta [p [b [a_j [b_j [hU [hF [hG [hEq [hb [ht [hAj [hBj [hLA hLB]]]]]]]]]]]]]]]] :=
  @hZ r hr g g0 hg.
have hG0 : 0 <= g0.
  have h := @total_integral_nonnegative R E (mu (Q r)) _ _ (hm (Q r)) (fun x => sqr_ge0 (NY (g x))) hg.2.
  by move: h; rewrite lee_fin.
have [eta [J [D0 [hInf [hEta [hD0 [hDK [hPlat [hOff [hEtaB hJ]]]]]]]]]] := @hCut r hr.
have hHalf := @giusti_10_3_half_space_measurable R n.
have hInfH : norm_class_all_orders GX GS half eta.
  move=> j; exact: (@norm_class_open_restriction R X R^o NX NS GX GS setT half eta j
    (fun _ _ => Logic.I) (@giusti_8_5_flat_half_space_interior R n) (hInf j)).
have hSepV := @finite_norm_metric_separable R Y NY GY k (@coordinate_basis R k) (@coordinate_basisP R k).
have hBasis := @hom_rank_one_baseP R X Y m k e (@coordinate_basisP R m)
  (@coordinate_basis R k) (@coordinate_basisP R k).
have hSepH := @finite_norm_metric_separable R H NH GH _ _ hBasis.
have hAB U V : is_borel_function (fun x : E => (elliptic_form_value A U V : RT)).
  apply: continuous_borel_function; exact: cst_continuous.
have hOp0 : (op (0%R : S_m H R^o 2) <= (0:R)%:E)%E.
  apply: (@symmetric_operator_norm_bound R H R^o NH GH.1 NS 2 _ 0).2=> t _.
  by rewrite sform_zeroE normr0.
have hLip x y (hx : cube r x) (hy : cube r y) : (op (A-A)%R <= (0*NX (y-x))%:E)%E.
  by rewrite subrr mul0r.
have hOsc x (hx : cube r x) : (op (A-A)%R <= alpha%:E)%E.
  rewrite subrr; apply: le_trans hOp0 _.
  by rewrite lee_fin; exact: ltW hAlpha.
have hE := @giusti_10_20_full_cube_half R n r hr.
have hEq0 phi : is_elliptic_system_test (half `&` cube r) phi -> exists s : R,
    I half (fun x => dotY (cut (Q r) g x) (phi x)) s /\ I half (fun x => a (F x) (D phi x)) s.
  rewrite hE=> hPhi; have [q [hq hq0]] := hEq phi hPhi.
  by exists q.
have hr0 : 0 < W0 r by rewrite divr_gt0 ?ltr0n.
have hr01 : W0 r <= r by rewrite ler_pdivrMr ?ltr0n // -{1}(mulr1 r) ler_pM2l ?ler1n.
have [hMeas hVol] := @giusti_10_7_half_cube_volume R n (W0 r) hr0.
pose mass := (W0 r)*(2*(W0 r))^+n.
have hMass : 0 <= mass := mulr_ge0 (ltW hr0) (exprn_ge0 _ (mulr_ge0 h2 (ltW hr0))).
have hmE : mu (Q (W0 r)) setT=mass%:E by rewrite /measure_restrict setIT hVol.
have hSub : Q (W0 r) `<=` (half `&` cube r) by rewrite hE; exact: giusti_10_7_half_cube_nested hr01.
have hOne x (hx : Q (W0 r) x) : eta x = 1.
  have h : Q (r*(1/2)) x by rewrite mulrA mulr1.
  exact: (hPlat x h).1.
have hex := @giusti_10_3_localised_volume_hessian R n k hHalf hSepV hSepH eta J (L/r)
  hEta hInfH (divr_ge0 hL (ltW hr)) hEtaB hJ (cube r) D0 (@giusti_10_20_full_cube_interior R n r)
  hD0 hDK hOff (fun _ => A) u (cut (Q r) g) F M0 0 A c hAB hM0 (fun _ => hA) hc hA hRank hLip hOsc hEq0
  (Q (W0 r)) (Qi (W0 r)) hMeas hSub hOne mass hMass hmE (fun _ _ => hRank)
  theta p b g0 a_j b_j (lexx 0) ht hU hF hG hAj hBj hLA hLB.
have [W [hW [w [hw hCap]]]] := hex.
exists u,F,theta,p,b,a_j,b_j,W,w.
split; first exact: hU.
split; first exact: hF.
split; first exact: hEq.
split; first exact: ht.
split; first exact: hAj.
split; first exact: hBj.
split; first exact: hLA.
split; first exact: hLB.
split; first exact: hW.
split.
- apply: (measure_integral_graph_equivalent _ hw)=> x d.
  by rewrite !real_total_integrand_graph (@giusti_10_3_hessian_square_split R E n k W x).
apply: (@hBudget r b g0 w hr hG0 hb).
have hCap0 := hCap.
rewrite !expr0n !mulr0 !addr0 ?add0r in hCap0.
match type of hCap0 with
| is_true (_ <= ?bound) =>
  match goal with
  | |- is_true (_ <= ?target) =>
    have eCap : target=bound by rewrite /P /S /C1 /C2 /count /Wcount /alpha; ring
  end
end.
by rewrite eCap.
Qed.
End BoundaryHalfCubeVolumeHessian.
