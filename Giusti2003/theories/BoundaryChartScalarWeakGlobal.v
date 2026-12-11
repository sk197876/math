(** Giusti (2003), section 8.5 and Theorem 10.3. Transfer a
    scalar weak derivative back from the flattened neighbourhood
    to the physical chart patch. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric InnerNormedTopology InnerNormTopologyAdapters HilbertFormCompactness RealNormUP NormMetric NormDifferentialUP
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  MeasureUP MeasurableFunctionUP MeasureBasic MeasureRestriction FiniteBorelProductRestriction MeasureIntegralUP
  TotalScalarLpUP TotalScalarLpFiniteSeminorm SummableRealFunctionUP.
From GT2001 Require Import WeakDerivative LocalMollification SobolevTraceGradientApproximation
  SobolevLocalIntegrability MollificationLpRestriction.
From Giusti2003 Require Import BallBoundaryCharts BallBoundaryChartRegularity BallBoundaryChartLipschitz
  BallBoundaryChartImage BoundaryChartPullbackLp BoundaryWeakDerivativeCover BoundaryTangentialGradientMoment.
From Giusti2003 Require Import BoundaryScalarPairingMoment BoundaryCoordinateSquareMoment
  BoundaryChartScalarChainRule BoundaryChartLocalInteriorCover.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryChartScalarWeakGlobal.
Variables (R : realType) (n : nat).
Local Notation m := (n.+1).
Local Notation X := (R_n R m).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation NX := (inner_norm hX).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation E := (inner_metric_space hX).
Local Notation XT := (real_norm_metric_space GX).
Local Notation dot := (@euclidean_inner_product R m).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variable r : R.
Hypothesis hr : 0 < r.
Local Notation chart := (@giusti_8_5_ball_boundary_chart R n r).
Local Notation strip := (@giusti_8_5_ball_chart_strip R n r).
Local Notation small := (@giusti_8_5_ball_chart_smaller_strip R n r).
Variables (U P : set XT).
Hypotheses (hU : forall x, U x -> norm_domain_interior NX U x)
  (hUM : measure_measurable Leb (U : set E))
  (hP : forall x, P x -> norm_domain_interior NX P x)
  (hPS : P `<=` small) (hStrip : small `<=` strip)
  (hPM : measure_measurable Leb (P : set E)) (hV : chart @` P `<=` U).
Local Notation mu Q := (measure_restrict Leb (Q : set E)).
Local Notation hm Q := (measure_restrict_is_measure hLeb (Q : set E)).
Local Notation nu := (mu U).
Local Notation L gamma := (total_scalar_lp gamma (2:R)%:E).
Local Notation N gamma := (finite_total_scalar_lp_norm gamma (2:R)%:E).
Local Notation I gamma f a := (is_measure_integral gamma (real_total_integrand f) a%:E).
Variable mass : R.
Hypotheses (hm0 : 0 <= mass) (hmE : mu P setT=mass%:E).
Variables (f : X -> R) (w : 'I_m -> X -> R).
Hypotheses (hf : L nu f)
  (hw : forall j, L nu (w j) /\ @has_weak_derivative R m U hU 1%N
    (gt_one_coordinate_multiindex j) f (w j)).
Local Notation Direction i := (@giusti_10_3_chart_direction R n r i).
Local Notation G z := ([ffun l => w l z] : X).

Local Lemma pullback_patch_data (A : set XT) :
  A `<=` P -> measure_measurable Leb (A : set E) ->
  let tau := mu (chart @` A) in
  L (mu A) (fun x => f (chart x)) /\
  (forall l, L (mu A) (fun x => w l (chart x))) /\
  exists a, I tau (fun x => (NX (G x))^+2) a /\
    a <= \sum_l (N nu (w l))^+2.
Proof.
move=> hAP hAM tau.
have hAS : A `<=` small := subset_trans hAP hPS.
have [hVM _] := @giusti_8_5_ball_chart_measurable_image R n r hr A hAS hAM.
have hAU : chart @` A `<=` U.
  by move=> x [y hy <-]; apply: hV; exists y; first exact: hAP y hy.
have hLp z : L nu z -> L tau z /\ N tau z <= N nu z.
  move=> hz.
  have h0 := @gt_7_2_restriction_lp_bound R E nu (hm U) 2 ltac:(by rewrite ler1n)
    (chart @` A) (@measure_restrict_measurable R E Leb U (chart @` A) hVM) z hz.
  by rewrite (@measure_restrict_nested_subset R E Leb U (chart @` A) hAU) in h0.
have hPull z := @giusti_10_3_chart_pullback_scalar_lp R n r hr A hAS z.
split; first exact: (hPull _ (hLp _ hf).1).1.
split; first by move=> l; exact: (hPull _ (hLp _ (hw l).1).1).1.
exists (\sum_l (N tau (w l))^+2); split.
- exact: (@giusti_10_3_coordinate_lp_square_moment R E m tau (hm (chart @` A)) w
    (fun l => (hLp _ (hw l).1).1)).
apply: ler_sum=> l _.
have h := hLp _ (hw l).1.
have h0 := (@giusti_10_3_scalar_lp_quadratic_moment R E tau (hm (chart @` A)) _ h.1).2.
have h1 := (@giusti_10_3_scalar_lp_quadratic_moment R E nu (hm U) _ (hw l).1).2.
by rewrite (ler_sqr h0 h1); exact: h.2.
Qed.

Theorem giusti_10_3_chart_weak_scalar_pullback i :
  let v x := dot (G (chart x)) (Direction i x) in
  L (mu P) (fun x => f (chart x)) /\ L (mu P) v /\
  (exists a, I (mu P) (fun x => (v x)^+2) a /\ 0 <= a <= 9*(\sum_l (N nu (w l))^+2)) /\
  @has_weak_derivative R m P hP 1%N (gt_one_coordinate_multiindex i) (fun x => f (chart x)) v.
Proof.
move=> v.
have [hF [hW [a [ha haB]]]] := @pullback_patch_data P (@subset_refl _ P) hPM.
have hWm l : is_measure_measurable_function (mu P) (total_scalar_function (fun x => G (chart x) l)).
  have e0 : (fun x => G (chart x) l) = fun x => w l (chart x) by apply: funext=> x; rewrite ffunE.
  by rewrite e0; exact: (hW l).2.1.
have haP := (@giusti_8_5_ball_chart_change_of_variables R n r hr P _ a%:E hPS).2 ha.
have [hL [b [hb hB]]] := @giusti_10_3_scalar_pairing_ltwo R E m (mu P) (hm P)
  (fun x => G (chart x)) (Direction i) 3 a hWm
  (@giusti_10_3_chart_direction_measurable R n r hr P hPS hStrip i)
  (@giusti_10_3_chart_direction_bound R n r hr hStrip i) (ler0n R 3) haP.
split=> //; split=> //; split.
- exists b; split=> //.
  have e9 : (3:R)^+2=9 by rewrite expr2 -natrM.
  have /andP[hb0 hbB] := hB.
  rewrite hb0 -e9.
  exact: le_trans hbB (@ler_wpM2l R ((3:R)^+2) (sqr_ge0 _) _ _ haB).
pose Phi := @giusti_10_3_chart_interior_neighbourhood R n r U P.
have hO A (hA : Phi A) : open A := hA.1.
have hCover := @giusti_10_3_chart_interior_cover R n r hr U P hU hP hPS hV.
have hLoc z (hz : L (mu P) z) : @locally_integrable R m P z :=
  @gt_7_22_lp_locally_integrable R m P 2 mass z ltac:(by rewrite ltr1n) hm0 hmE hz.
apply: (@giusti_10_3_weak_derivative_from_cover R m P Phi hP hO hCover 1%N
  (gt_one_coordinate_multiindex i) (fun x => f (chart x)) v (hLoc _ hF) (hLoc _ hL))=> A hA.
have [hAO [hAP [s [hs hV0]]]] := hA.
have hA0 := @giusti_10_3_patch_interior R m Phi hO A hA.
have hAM := @euclidean_distribution_measure_open R m A
  ((@inner_norm_openP R X _ hX A).2 hAO).
have hM0 : (0 <= mu A setT)%E := measure_nonnegative (hm A) _.
have hMlt : (mu A setT < +oo)%E.
  have h := @measure_mono R E Leb hLeb A P hAP.
  have he : Leb P=mass%:E.
    have he := hmE; by rewrite /measure_restrict setIT in he.
  have hlt : (Leb P < +oo)%E by rewrite he; exact: ltry.
  rewrite /measure_restrict setIT.
  exact: (le_lt_trans h hlt).
have hFin : mu A setT \is a fin_num by rewrite ge0_fin_numE.
pose aMass := fine (mu A setT).
have eMass : mu A setT = aMass%:E by rewrite /aMass fineK.
have hMa : 0 <= aMass by move: hM0; rewrite eMass lee_fin.
have [hFA [hWA [aA [haA _]]]] := @pullback_patch_data A hAP hAM.
have [_ [_ hDer]] := @giusti_10_3_chart_scalar_weak_derivative R n r hr U A hU hUM hA0
  (subset_trans hAP hPS) hStrip hAM aMass hMa eMass i f w s aA hs hV0 hf hw haA.
have eA0 : hA0 = @giusti_10_3_patch_interior R m Phi hO A hA by apply: Prop_irrelevance.
by rewrite eA0 in hDer; exact: hDer.
Qed.
End BoundaryChartScalarWeakGlobal.
