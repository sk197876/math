(** Menne (2013), Lemma 3.6, p. 725. Sum the local
    interpolation bounds over the separated cover of the half-ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal lra.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm InnerMetric EuclideanLebesgueDimensions EuclideanBallVolume
  RealNormUP HilbertFormCompactness MetricClosedBalls CoveringFamilyUP FiniteCoordinates
  MeasureUP MeasureRestriction MeasureIntegralUP
  AdmissibleDeformationRectifiableRestriction RestrictedApproximateTangent
  SummableRealFunctionUP TotalScalarLpUP TotalScalarLpFiniteSeminorm
  ConjugateExponents RealPower RadialHolderExtensionPolar.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative
  PotentialMorreyMollification MollificationLpRestriction SobolevGradientLength.
From Giusti2003 Require Import BoundaryWeakDerivativeRestriction.
From Menne2013 Require Import InteriorGradientMeasure.
From Menne2013 Require Import NonnegativeMomentRestriction InteriorInterpolationCover
  LocalGradientInterpolation InteriorInterpolationVolume.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section InteriorGradientInterpolation.
Variables (R : realType) (m : nat).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation X := (R_n R m).
Local Notation T := (inner_metric_space hX).
Local Notation NX := (inner_norm hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation B a r := [set x : T | NX (x-a) < r].
Local Notation hB a r := (@gt_ball_norm_domain_interior R m a r).
Local Notation M W := (measure_measurable Leb W).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation L W t := (total_scalar_lp (mu W) t%:E).
Local Notation N W t := (finite_total_scalar_lp_norm (mu W) t%:E).
Local Notation I W f b := (is_measure_integral (mu W) (real_total_integrand f) b%:E).
Local Notation Wk a r i := (has_weak_derivative (hB a r) (gt_one_coordinate_multiindex i)).
Local Notation Q p := (finite_conjugate_exponent p).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Local Notation A p := ((1+(2:R)^+m)*(2:R)^+m*real_power omega (Q p)^-1).
Local Notation C := (4*(2:R)^+m).
Local Notation sigma p := (m%:R+1-m%:R/p).

Theorem menne_3_6_interior_gradient_interpolation p (a : T) r t :
  (0 < m)%N -> m%:R < p -> 0 < r -> 0 < t -> t < r/4 ->
  exists J : finType,
    (#|J|%:R : R)*(t/4)^+m <= r^+m /\
    forall (u f : X -> R) (w : 'I_m -> X -> R) i (A1 B1 : R),
    L (B a r) (2:R) f -> Wk a r i u f ->
    (forall j, L (B a r) p (w j) /\ Wk a r j f (w j)) ->
    I (B a r) (fun x => `|u x|) A1 -> I (B a r) (fun x => `|f x|) B1 ->
    N (B a (r/2)) (1:R) (fun x => `|f x|) <= (#|J|%:R : R)*
      (A p*real_power t (sigma p)*N (B a r) p (fun x => NX ([ffun j => w j x] : X))+C/t*A1).
Proof.
move=> hm0 hmP hr ht htr.
have hp : 1 < p by apply: le_lt_trans _ hmP; rewrite ler1n; exact hm0.
have eB c s : B c s=metric_open_ball c s.
  by apply/seteqP; split=> x; rewrite /metric_open_ball /= metric_sym inner_metric_distanceE.
have [J [c [hDbl [hCov hPack]]]] := @menne_3_6_interior_interpolation_cover R m a r t hr ht htr.
exists J; split; first exact hPack.
move=> u f w i A1 B1 hf hW hD huI hfI.
pose U := B a r.
pose ell x := NX ([ffun j => w j x] : X).
have hell : L U p ell.
  apply: (@gt_sobolev_gradient_length_lp R T m (mu U) (hm U) p (ltW hp)).
  move=> j.
  have e : (fun x : T => [ffun l => w l x] j) = w j by apply: funext=> x; rewrite ffunE.
  by rewrite e; exact: (hD j).1.
have hSmall b : B b t `<=` B b (2*t) by move=> x hx; apply: lt_le_trans hx _; lra.
have hDouble j : B (c j) (2*t) `<=` U by rewrite /U !eB; exact (hDbl j).
have hInside j : B (c j) t `<=` U := subset_trans (hSmall (c j)) (hDouble j).
have hHalf : B a (r/2) `<=` U by move=> x hx; apply: lt_le_trans hx _; lra.
have hCover : B a (r/2) `<=` \bigcup_j B (c j) t.
  rewrite eB; move=> x hx.
  have [j _ hj] := hCov x hx.
  exists j=> //.
  by rewrite eB.
have hMeas b s := @gt_ball_lebesgue_measurable R m b s.
have hMR V : M V -> measure_measurable (mu U) V :=
  @measure_restrict_measurable R T Leb U V.
have eMu V : V `<=` U -> measure_restrict (mu U) V=mu V.
  by move=> h; rewrite measure_restrict_intersection setIidr.
have hRest V q g : 1 <= q -> V `<=` U -> M V -> L U q g -> L V q g /\ N V q g <= N U q g.
  move=> hq hV hM hL.
  have h := @gt_7_2_restriction_lp_bound R T (mu U) (hm U) q hq V (hMR V hM) g hL.
  by rewrite eMu in h.
have hMoment V g b : V `<=` U -> M V -> (forall x, 0 <= g x) -> I U g b ->
  exists v, I V g v /\ v <= b.
  move=> hV hM h0 hb.
  have h := @menne_3_6_nonnegative_moment_restrict R T (mu U) (hm U) V g b (hMR V hM) h0 hb.
  by rewrite eMu in h.
have [hF1 _] := @menne_3_6_nonnegative_integral_lone R T (mu U) (hm U) _ B1
  (fun x => normr_ge0 (f x)) hfI.
have hSum := @menne_3_4_gradient_norm_finite_cover R T (mu U) (hm U) 1 (lexx _) _ hF1
  (fun x => normr_ge0 (f x)) J (fun j => B (c j) t) (B a (r/2))
  (hMR _ (hMeas a (r/2))) (fun j => hMR _ (hMeas (c j) t)) hCover.
rewrite (eMu _ hHalf) in hSum.
apply: le_trans hSum _.
have eSum : (\sum_(j : J) (A p*real_power t (sigma p)*N U p ell+C/t*A1)) =
    (#|J|%:R : R)*(A p*real_power t (sigma p)*N U p ell+C/t*A1).
  rewrite sumr_const cardT.
  symmetry; exact (mulr_natl _ _).
rewrite -eSum; apply: ler_sum=> j _.
rewrite (eMu _ (hInside j)).
pose V := B (c j) t.
pose VV := B (c j) (2*t).
have hWV : Wk (c j) (2*t) i u f.
  exact: (@giusti_10_3_weak_derivative_restrict R m VV U (hB (c j) (2*t)) (hB a r)
    (hDouble j) 1%N (gt_one_coordinate_multiindex i) _ _ hW).
have hDV e : L VV p (w e) /\ Wk (c j) (2*t) e f (w e).
  split.
  - exact: (hRest VV p _ (ltW hp) (hDouble j) (hMeas (c j) (2*t)) (hD e).1).1.
  exact: (@giusti_10_3_weak_derivative_restrict R m VV U (hB (c j) (2*t)) (hB a r)
    (hDouble j) 1%N (gt_one_coordinate_multiindex e) _ _ (hD e).2).
have hFV := (hRest VV 2 f (ler1n R 2) (hDouble j) (hMeas (c j) (2*t)) hf).1.
have [av [hav havB]] := hMoment _ _ _ (hInside j) (hMeas (c j) t) (fun x => normr_ge0 (u x)) huI.
have [bv [hbv hbvB]] := hMoment _ _ _ (hInside j) (hMeas (c j) t) (fun x => normr_ge0 (f x)) hfI.
have [_ eN] := @menne_3_6_nonnegative_integral_lone R T (mu V) (hm V) _ bv
  (fun x => normr_ge0 (f x)) hbv.
rewrite eN.
have hL := @menne_3_6_local_gradient_lone_interpolation R m (c j) t p u f w i av bv
  hm0 hmP ht hFV hWV hDV hav hbv.
have [eA eB'] := @menne_3_6_interpolation_volume_scale R m p t hm0 hp ht.
have eCoeff : (1+(2:R)^+m)*((2:R)^+m*t*real_power (omega*t^+m) (Q p)^-1*N V p ell)
    = A p*real_power t (sigma p)*N V p ell by rewrite mulrA eA.
rewrite eCoeff eB' in hL.
apply: le_trans hL _.
have hA0 : 0 <= A p*real_power t (sigma p).
  by apply: mulr_ge0; [apply: mulr_ge0; [apply: mulr_ge0; [apply: addr_ge0|]|]|];
    try exact: ler01; try exact: exprn_ge0 _ (ler0n R 2); exact: real_power_nonnegative.
have hC0 : 0 <= C/t by rewrite divr_ge0 ?ltW // mulr_ge0 ?ler0n ?exprn_ge0 ?ler0n.
have hNV := (hRest V p ell (ltW hp) (hInside j) (hMeas (c j) t) hell).2.
exact (lerD (ler_wpM2l hA0 hNV) (ler_wpM2l hC0 havB)).
Qed.
End InteriorGradientInterpolation.
