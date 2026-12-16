(** Menne (2013), Theorem 3.2, p. 722. Approximate the
    strong gradient limit by one of the compact smooth tests
    supplied by a sufficiently late Dirichlet iterate. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions Hom InnerMetric InnerNorm HilbertFormCompactness RealMetricBackground BorelFunctionUP WhitneyFormBridge
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms MeasureUP MeasureRestriction
  MeasureAlmostUP MeasureAlmostBasic AdmissibleDeformationRectifiableRestriction MeasureIntegralUP MeasureIntegralUniqueness MeasurableFunctionUP
  MeasurableAlmostModification PartialFunctionBasic SummableRealFunctionUP SummableIncreasingLimits.
From Giusti2003 Require Import DirichletDivergenceData BoundarySmoothTestMoments
  BoundaryVolumeLoad BoundaryDivergenceCoefficientFlux.
From Federer Require Import EuclideanRankOneInner FiniteCoordinates HomCompositionDeterminant
  InnerProductUP InnerProductLaws Bilinear MeasureIntegralAlmostEquality SummableRealArithmetic
  RadialHolderExtensionPolar CurrentMapDifferential EllipticTestExtension EllipticWeakEquation
  ExtendedRealOrderLimit RealErrorOrderLimit.
From Menne2013 Require Import NearIdentityFluxDifference.
From Federer Require Import NormMetric SeparableTargetNormedMeasurability FiniteNormMetricPolish
  EllipticL2 MeasurableNormedFunctionUP EllipticL2SquaredIntegral MeasureLpNormTotal ExtendedPositivePower
  RealPowerNaturalHausdorff.
From Giusti2003 Require Import BoundaryMeasurableScalarProduct BoundaryEnergyPassage.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section UnitBallGradientApproximants.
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

Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation d phi := (@current_map_differential R m k B phi).
Local Notation dT phi := (@current_map_differential R m k setT phi).
Local Notation e := (@coordinate_basis R m).
Local Notation ey := (@coordinate_basis R k).
Local Notation Lim z := (extended_order_limit (fun i => (z i)%:E) 0).

Local Notation HN := (real_norm_metric_space GH).
Local Notation tot f := (partial_function_total (f : T -> HN)).
Local Notation N f := (elliptic_l2_norm mu (partial_function_total (f : T -> HT))).

Local Lemma quadratic_moment_nonnegative (f : X -> H) b :
  Int (Sq f) b -> 0 <= b.
Proof.
move=> hb.
have h := @total_integral_nonnegative R T mu (Sq f) b%:E hm
  (fun x => sqr_ge0 _) hb.
by move: h; rewrite lee_fin.
Qed.

Local Lemma strong_gradient_sum_bound (F G : X -> H) a b epsilon :
  0 < epsilon -> a < (epsilon/2)^+2 -> b < (epsilon/2)^+2 ->
  M F -> Int (Sq F) a -> M G -> Int (Sq G) b ->
  exists c : R, Int (Sq (fun x => F x+G x)) c /\ c < epsilon^+2.
Proof.
move=> he ha hb hF hA hG hB.
have hBase := @hom_rank_one_baseP R X (R_n R k) m k e
  (@coordinate_basisP R m) ey (@coordinate_basisP R k).
have hSep := @finite_norm_metric_separable R H NH GH _ _ hBase.
have [D [hD hDense]] := hSep.
have hNorm (W : X -> H) : M W -> is_measurable_normed_function mu (tot W).
  move=> hW.
  apply: (@separable_target_measurable_normed R T H NH GH D mu hm _ hD hDense).
  exact: (@elliptic_inner_norm_measurable R T mu H dot hH _ hm hW).
have hSum := @giusti_10_1_measurable_field_sum R T H dot hH mu hm hSep F G hF hG.
have ha0 := quadratic_moment_nonnegative hA.
have hb0 := quadratic_moment_nonnegative hB.
have eF : N F = (Num.sqrt a)%:E := giusti_quadratic_mean_norm hm ha0 hF hA.
have eG : N G = (Num.sqrt b)%:E := giusti_quadratic_mean_norm hm hb0 hG hB.
pose W x := F x+G x.
have hNormBound : (N W <= (Num.sqrt a+Num.sqrt b)%:E)%E.
  rewrite EFinD -eF -eG.
  exact: (@total_lp_norm_triangle R T H NH GH mu hm 2 (ler1n R 2) F G (hNorm F hF) (hNorm G hG)).
have hNF0 : (0 <= N W)%E := @elliptic_l2_norm_nonnegative R T mu H dot hH _ hm hSum.
have hFin : N W \is a fin_num by rewrite ge0_fin_numE //; exact: le_lt_trans hNormBound (ltry _).
pose v := fine (N W).
have ev : (v%:E = N W)%E := fineK hFin.
have hv0 : 0 <= v by move: hNF0; rewrite -ev lee_fin.
have hv : v <= Num.sqrt a+Num.sqrt b by move: hNormBound; rewrite -ev lee_fin.
have hc := @elliptic_total_l2_squared_integral R T mu H dot hH W hm hSum.
rewrite -ev /extended_positive_power /= (real_power_natural_exponent 2%N hv0) in hc.
exists (v^+2); split; first exact hc.
have hPos : 0 <= epsilon/2 := divr_ge0 (ltW he) (ler0n R 2).
have h1 : Num.sqrt a < epsilon/2.
  by rewrite -(ltr_sqr (sqrtr_ge0 _) hPos) (sqr_sqrtr ha0).
have h2 : Num.sqrt b < epsilon/2.
  by rewrite -(ltr_sqr (sqrtr_ge0 _) hPos) (sqr_sqrtr hb0).
have hsmall : v < epsilon by apply: le_lt_trans hv _; lra.
by rewrite (@ltr_pXn2r R 2 _ _ _ hv0 (ltW he)).
Qed.

Theorem menne_3_2_iterate_gradient_compact_approximation
    (F : nat -> X -> H) (G : X -> H) (a : nat -> R) (load : nat -> X -> H)
    (Q : forall j, P (load j)) :
  (forall j, F j.+1 = dQ (Q j)) ->
  (forall j, M (fun x => F j x-G x) /\ Int (Sq (fun x => F j x-G x)) (a j)) ->
  Lim a ->
  forall epsilon : R, 0 < epsilon ->
    exists (theta : X -> R_n R k) (c : R),
      is_elliptic_system_test B theta /\ Int (Sq (fun x => dT theta x-G x)) c /\ c < epsilon^+2.
Proof.
move=> hF hErr hLim epsilon he.
have hp : 0 < epsilon/2 by rewrite divr_gt0 ?ltr0n.
have hp2 : 0 < (epsilon/2)^+2 := exprn_gt0 _ hp.
have [j hj] := @extended_finite_order_limit_error R a 0 _ hLim hp2.
have haj := hj j.+1 (leqnSn j).
rewrite subr0 in haj.
have hSmall : a j.+1 < (epsilon/2)^+2 := le_lt_trans (ler_norm _) haj.
have [l hl] := @extended_finite_order_limit_error R (divergence_gradient_error (Q j)) 0 _
  (divergence_convergence (Q j)).2 hp2.
pose theta := divergence_test (Q j) l.
pose c := divergence_gradient_error (Q j) l.
have hc : c < (epsilon/2)^+2.
  have h := hl l (leqnn l).
  by move: h; rewrite subr0=> h; exact: le_lt_trans (ler_norm _) h.
have hTest := divergence_smooth_test (Q j) l.
have [hMD hD] := divergence_gradient_convergence (Q j) l.
rewrite -(hF j) in hMD hD.
pose V x := dT theta x-F j.+1 x.
pose V0 x := d theta x-F j.+1 x.
have hSame := (@elliptic_test_restricted_gradient R m k B theta hTest).1.
have hAE := @measure_restrict_almost_everywhere_set R T Leb hLeb B.
have hEq : measure_almost_everywhere mu [set x : T | V0 x=V x].
  apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hAE)=> x hx.
  change (d theta x-F j.+1 x=dT theta x-F j.+1 x).
  by rewrite (hSame x hx).
have hMV : M V.
  apply: (@measurable_function_almost_equal R T HT mu hm _ _ hMD).
  by apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hEq)=> x hx; exists (V x); split.
have hV : Int (Sq V) c.
  apply: (@summable_total_almost_equal_integral R T mu hm _ _ _ hD).
  apply: (@measure_almost_everywhere_mono R T mu hm _ _ _ hEq)=> x hx.
  by change ((NH (V0 x))^+2=(NH (V x))^+2); rewrite hx.
have [b [hb hB]] := @strong_gradient_sum_bound V (fun x => F j.+1 x-G x)
  c (a j.+1) epsilon he hc hSmall hMV hV (hErr j.+1).1 (hErr j.+1).2.
exists theta,b; split; first exact hTest.
have e0 : (fun x => V x+(F j.+1 x-G x))=(fun x => dT theta x-G x).
  by apply: funext=> x; rewrite /V addrA subrK.
have eS := congr1 (fun f : X -> H => Sq f) e0.
by rewrite eS in hb; split.
Qed.
End UnitBallGradientApproximants.
