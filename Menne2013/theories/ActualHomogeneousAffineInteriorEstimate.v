(** Menne (2013), Lemma 3.6, p. 725. Apply the affine
    lower-order absorption on every strict interior comparison ball. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology lra ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions Hom SphereIntegralParametric InnerNorm InnerMetric HilbertFormCompactness RealNormUP
  FiniteCoordinates NormDifferentialUP CurrentMapDifferential
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms EuclideanGramDifferentialAlgebra
  RealMetricBackground BorelFunctionUP MeasureUP MeasureRestriction MeasureIntegralUP
  TotalScalarLpUP TotalScalarLpFiniteSeminorm RealPower RealPowerContinuity
  MeasureIntegralGraphEquivalence RadialHolderExtensionPolar SummableRealFunctionUP.
From GT2001 Require Import SobolevTraceGradientApproximation WeakDerivative PotentialMorreyMollification.
From Federer Require Import MetricProductBackground NormMetric ContinuousMultilinearUP
  ContinuousMultilinearSealed ContinuousMultilinearOne NormHigherDifferentialUP.
From Federer Require Import MeasureAlmostUP AdmissibleDeformationRectifiableRestriction
  RestrictedApproximateTangent TotalScalarLpClosure.
From GT2001 Require Import SobolevQuotientIntegration MollificationLpRestriction.
From Giusti2003 Require Import BoundaryWeakDerivativeRestriction.
From Menne2013 Require Import BorelShiftedHomogeneousCoefficients
  ShiftedQuotientLpEstimate BallWeakDifferenceQuotient HessianCoordinateQuotientBound.
From Menne2013 Require Import NonnegativeMomentRestriction
  HomogeneousNonlinearRestriction StrictBallWeakDerivative.
From Menne2013 Require Import ActualHomogeneousLocalHessian
  ActualHomogeneousAffineGradientBound AffineGradientCoordinates AffineBallWeakData.
From Menne2013 Require Import InteriorAffineAbsorption WeakHessianCoordinateNorm.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ActualHomogeneousAffineInteriorEstimate.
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
Local Notation RT := (real_line_metric R).
Local Notation E := (real_norm_metric_space GH).
Local Notation NS := (fun z : R^o => `|z|).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation Z := (fun j => @ContinuousMultilinear.space R j H R^o NH NS GH GS).
Local Notation ev := (fun j => @ContinuousMultilinear.evaluation R j H R^o NH NS GH GS).
Local Notation ZN := (fun j => @ContinuousMultilinear.norm R j H R^o NH NS GH GS).
Local Notation hZ := (fun j => @ContinuousMultilinear.laws R j H R^o NH NS GH GS).
Local Notation first D z := (continuous_multilinear_one_operator (hZ 1%N) (D 1%N z)).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation ex := (@coordinate_basis R m).
Local Notation B a r := [set x : T | NX (x-a) < r].
Local Notation hB a r := (@gt_ball_norm_domain_interior R m a r).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Local Notation mu W := (measure_restrict Leb W).
Local Notation hm W := (measure_restrict_is_measure hLeb W).
Local Notation I W f c := (is_measure_integral (mu W) (real_total_integrand f) c%:E).
Local Notation L W p := (total_scalar_lp (mu W) p%:E).
Local Notation L2 W := (L W (2:R)).
Local Notation N W p := (finite_total_scalar_lp_norm (mu W) p%:E).
Local Notation op := (@symmetric_operator_norm R H R^o NH GH.1 (fun t : R^o => `|t|) 2).
Local Notation d W phi := (@current_map_differential R m k W phi).
Local Notation dot := (@euclidean_hom_inner_product R m k).
Local Notation Dq z h F := (fun x : X => h^-1*:(F (z+x)-F x)).
Local Notation Len F := (fun x : X => NH (F x)).
Variable p : R.
Hypotheses (hp : 2 <= p) (hmp : m%:R < p).

Local Notation hY := (@euclidean_inner_productP R k).
Local Notation NY := (inner_norm hY).
Local Notation JJ := [the finType of ('I_m * 'I_k)%type].
Local Notation JJJ := [the finType of (JJ * 'I_m)%type].
Local Notation HessLen w := (fun x : X => \sum_(j : JJJ) `|w j.1.1 j.1.2 j.2 x|).
Local Notation sigma := (m%:R+(1-m%:R/p)).
Local Notation kappa := (m%:R+(1-m%:R/p)+1).
Theorem menne_3_6_actual_homogeneous_affine_interior_estimate :
  exists (A0 : A) (eps Gamma : R),
    (forall v w, elliptic_form_value A0 v w=dot v w) /\ 0 < eps /\ 0 < Gamma /\
  forall (G : H -> R^o) (D : forall j, H -> Z j) (Hess : H -> A) L0 M0,
    (forall j x, has_norm_higher_differential NH ev ZN setT G j x (D j x)) ->
    (forall z t, Hess z t=ev 2%N [ffun j => tnth t j] (D 2%N z)) ->
    0 <= L0 -> 0 <= M0 ->
    (forall z, ZN 2%N (D 2%N z) <= M0) ->
    (forall z, (op (Hess z) <= M0%:E)%E) ->
    (forall z, (op (Hess z-A0)%R <= eps%:E)%E) ->
    (forall z y, (op (Hess z-Hess y)%R <= (L0*NH (z-y))%:E)%E) ->
  forall (a : T) r (v : X -> Y) (F : T -> E) (P0 : Y) (P1 : H) b c d0,
    0 < r -> is_borel_function F ->
    (forall j, L2 (B a r) (fun x => v x j)) ->
    (forall i j, L2 (B a r) (fun x => F x (ex i) j) /\
      has_weak_derivative (hB a r) (gt_one_coordinate_multiindex i) (fun x => v x j) (fun x => F x (ex i) j)) ->
    I (B a r) (Len F) b ->
    (forall phi, is_elliptic_system_test (B a r) phi ->
      I (B a r) (fun x => first D (F x) (d (B a r) phi x)) 0) ->
    I (B a r) (fun x => NY (v x-(P1 x+P0))) c ->
    I (B a r) (Len (fun x => F x-P1)) d0 ->
    forall s, 0 < s -> s < r ->
    exists w : 'I_m -> 'I_k -> 'I_m -> X -> R,
      (forall i j e, L (B a s) p (w i j e) /\
        has_weak_derivative (hB a s) (gt_one_coordinate_multiindex e)
          (fun x => F x (ex i) j) (w i j e)) /\
      N (B a (s/2)) p (HessLen w) <= Gamma*real_power s (-kappa)*c.
Proof.
have [A0 [e0 [hRef [he0 hLocal]]]] :=
  @menne_3_6_actual_homogeneous_local_hessian R n k p hp hmp.
have [A1 [e1 [G0 [hRef1 [he1 [hG0 hRaw]]]]]] :=
  @menne_3_6_actual_homogeneous_affine_gradient_bound R n k p hp hmp.
have eqA : A1=A0.
  apply: sform_ext=> /tupleP [x t]; case/tupleP: t=> y t; rewrite (tuple0 t).
  change (elliptic_form_value A1 x y=elliptic_form_value A0 x y).
  by rewrite hRef1 hRef.
rewrite eqA in hRaw.
pose eps := Num.min e0 e1.
have he : 0 < eps by rewrite /eps lt_min he0 he1.
have heE0 : (eps%:E <= e0%:E)%E by rewrite lee_fin /eps ge_min lexx.
have heE1 : (eps%:E <= e1%:E)%E by rewrite lee_fin /eps ge_min lexx orbT.
pose Gamma0 := (1+(#|JJJ|%:R : R))*G0*real_power 2 sigma.
have hGamma0 : 0 < Gamma0.
  have hCount : (0:R) < 1+(#|JJJ|%:R : R) by rewrite ltr_wpDr ?ltr01 ?ler0n.
  exact (mulr_gt0 (mulr_gt0 hCount hG0) (@real_power_strictly_positive R 2 sigma (ltr0n R 2))).
have [Gamma [hGamma hAbs]] := @menne_3_6_interior_affine_absorption R m k p Gamma0
  isT hmp hGamma0.
exists A0,eps,Gamma; split; first exact hRef.
split; first exact he.
split; first exact hGamma.
move=> G D Hess L0 M0 hD hEval hL hM hD2 hH2 hClose hLip a r u F P0 P1 b c0 d0
  hr hBF hu hWeak hb hSta hc0 hd0 s hs hsr.
pose U := B a r.
pose V := B a s.
pose v x := u x-(P1 x+P0).
pose Fv x := F x-P1.
have hp1 : 1 <= p := le_trans (ler1n R 2) hp.
have hNear0 z : (op (Hess z-A0)%R <= e0%:E)%E := le_trans (hClose z) heE0.
have hNear1 z : (op (Hess z-A0)%R <= e1%:E)%E := le_trans (hClose z) heE1.
have hL0 := hLocal G D Hess L0 M0 hD hEval hL hM hD2 hH2 hNear0 hLip a r u F b
  hr hBF hu hWeak hb hSta s hs hsr.
have [w0 hW0] := choice (fun j : JJJ => hL0 j.2 j.1.1 j.1.2).
pose w i j e := w0 ((i,j),e).
have hW i j e : L V p (w i j e) /\ has_weak_derivative (hB a s) (gt_one_coordinate_multiindex e)
    (fun x => F x (ex i) j) (w i j e).
  exact: (hW0 ((i,j),e)).
have hVS : V `<=` U by move=> x hx; exact: lt_trans hx hsr.
have hRes u0 p0 W : 1 <= p0 -> W `<=` U -> measure_measurable Leb W ->
    L U p0 u0 -> L W p0 u0.
  move=> hp0 hS hM' hu0.
  have hM'' := @measure_restrict_measurable R T Leb U W hM'.
  have [h _] := @gt_7_2_restriction_lp_bound R T (mu U) (hm U) p0 hp0 W hM'' _ hu0.
  by rewrite measure_restrict_intersection setIidr ?hS in h.
have hMoment j f W : W `<=` U -> measure_measurable Leb W ->
    (forall x, 0 <= f x) -> I U f j -> exists q, I W f q /\ q <= j.
  move=> hS hM' hF0 hj.
  have hM'' := @measure_restrict_measurable R T Leb U W hM'.
  have h := @menne_3_6_nonnegative_moment_restrict R T (mu U) (hm U) W f j hM'' hF0 hj.
  by rewrite measure_restrict_intersection setIidr ?hS in h.
have hV2 := @gt_ball_lebesgue_measurable R m a s.
have hUV j := hRes _ 2 V (ler1n R 2) hVS hV2 (hu j).
have hFV i j : L2 V (fun x => F x (ex i) j) /\
  has_weak_derivative (hB a s) (gt_one_coordinate_multiindex i) (fun x => u x j) (fun x => F x (ex i) j).
  split; first exact: hRes _ 2 V (ler1n R 2) hVS hV2 (hWeak i j).1.
  exact: (@giusti_10_3_weak_derivative_restrict R m V U (hB a s) (hB a r) hVS 1%N
    (gt_one_coordinate_multiindex i) _ _ (hWeak i j).2).
have [hv hFv] := @menne_3_6_affine_gradient_coordinates R m k a s 2 u F P0 P1 isT hs
  (ltr1n R 2) hUV hFV.
have hWv i j e : L V p (w i j e) /\
  has_weak_derivative (hB a s) (gt_one_coordinate_multiindex e)
    (fun x => Fv x (ex i) j) (w i j e).
  have [hLP hWE] := hW i j e.
  split; first exact hLP.
  have [_ hA] := @menne_3_6_affine_ball_weak_data R m a s p (-P1 (ex i) j) 0
    isT hs (lt_le_trans (ltr1n R 2) hp).
  have hAff := (hA e).2.
  have eA : (fun x : X => (0 : Hom X R^o) x+ - P1 (ex i) j)=(fun _ => -P1 (ex i) j).
    by apply: funext=> x; rewrite hom_zeroE add0r.
  have eB : (fun _ : X => (0 : Hom X R^o) (ex e))=(fun _ => 0).
    by apply: funext=> x; rewrite hom_zeroE.
  rewrite eA eB in hAff.
  have h := @weak_derivative_add R m V (hB a s) 1%N (gt_one_coordinate_multiindex e) _ _ _ _ hWE hAff.
  have eF : (fun x => F x (ex i) j + - P1 (ex i) j)=(fun x => Fv x (ex i) j).
    by apply: funext=> x; rewrite /Fv hom_addE -[(-P1)]scaleN1r hom_scaleE !ffunE scaleN1r.
  have eW : (fun x => w i j e x+0)=w i j e by apply: funext=> x; rewrite addr0.
  by rewrite eF eW in h.
have [cv [hcv hcB]] := hMoment c0 _ V hVS hV2 (fun x => inner_norm_nonnegative hY (v x)) hc0.
have [fv [hfv _]] := hMoment d0 _ V hVS hV2 (fun x => inner_norm_nonnegative hH (Fv x)) hd0.
exists w; split; first exact hW.
have hFin := @hAbs a s v Fv w cv fv hs hv hFv hWv hcv hfv.
apply: le_trans _ (ler_wpM2l (mulr_ge0 (ltW hGamma) (real_power_nonnegative _ _)) hcB).
apply: hFin=> y radius hradius hy.
have hr0 := (andP hradius).1.
pose W := B y (radius/2).
pose Q := B y (radius/4).
have hWQ : Q `<=` W by move=> x hx; apply: lt_le_trans hx _; lra.
have hWV : W `<=` V by move=> x hx; apply: hy; apply: lt_le_trans hx _; lra.
have hQV : Q `<=` V := subset_trans hWQ hWV.
have hWU : W `<=` U := subset_trans hWV hVS.
have hQ0 : 0 < radius/4 by rewrite divr_gt0 ?ltr0n.
have hRadiusHalf : 0 < radius/2 by rewrite divr_gt0 ?ltr0n.
have hWM := @gt_ball_lebesgue_measurable R m y (radius/2).
have hQM := @gt_ball_lebesgue_measurable R m y (radius/4).
have hUW j := hRes _ 2 W (ler1n R 2) hWU hWM (hu j).
have hFW i j : L2 W (fun x => F x (ex i) j) /\
  has_weak_derivative (hB y (radius/2)) (gt_one_coordinate_multiindex i)
    (fun x => u x j) (fun x => F x (ex i) j).
  split; first exact: hRes _ 2 W (ler1n R 2) hWU hWM (hWeak i j).1.
  exact: (@giusti_10_3_weak_derivative_restrict R m W U (hB y (radius/2)) (hB a r) hWU 1%N
    (gt_one_coordinate_multiindex i) _ _ (hWeak i j).2).
have [j0 [hJ0 _]] := hMoment d0 _ W hWU hWM (fun x => inner_norm_nonnegative hH (Fv x)) hd0.
have [hJ1 eJ] := @menne_3_6_nonnegative_integral_lone R T (mu W) (hm W) _ j0
  (fun x => inner_norm_nonnegative hH (Fv x)) hJ0.
have hJpos : 0 <= j0.
  have h := @total_integral_nonnegative R T (mu W) _ _ (hm W)
    (fun x => inner_norm_nonnegative hH (Fv x)) hJ0.
  by move: h; rewrite lee_fin.
have hStaW := @menne_3_6_homogeneous_nonlinear_equation_restrict R m k U W A0
  (fun x => first D x) F (hB a r) hWU hWM hRef hSta.
have hRawW := hRaw G D Hess L0 M0 hD hEval hL hM hD2 hH2 hNear1 hLip y (radius/2) u F P0 P1 j0
  hRadiusHalf hBF hUW hFW hJ0 hStaW.
have eR : radius/2/2=radius/4 by rewrite -mulrA -invfM; congr (_ / _); ring.
rewrite eR in hRawW.
have hWQ' i j e : L Q p (w i j e) /\
    has_weak_derivative (hB y (radius/4)) (gt_one_coordinate_multiindex e)
      (fun x => F x (ex i) j) (w i j e).
  have [hLQ hDQ] := hW i j e.
  split.
  - have hMQ := @measure_restrict_measurable R T Leb V Q hQM.
    have [hP _] := @gt_7_2_restriction_lp_bound R T (mu V) (hm V) p hp1 Q hMQ _ hLQ.
    by rewrite measure_restrict_intersection setIidr ?hQV in hP.
  exact: (@giusti_10_3_weak_derivative_restrict R m Q V (hB y (radius/4)) (hB a s) hQV 1%N
    (gt_one_coordinate_multiindex e) _ _ hDQ).
have [_ hNorm] := @menne_3_6_weak_hessian_coordinate_norm R m k y (radius/4) p F w
  (G0*real_power (radius/2) (-m%:R-1+m%:R/p)*j0) hQ0 (lt_le_trans (ltr1n R 2) hp)
  hWQ' (fun i j e => hRawW e i j).
have eExp : (-m%:R-1+m%:R/p : R)= -sigma by ring.
have ePow : real_power (radius/2) (-sigma)=real_power 2 sigma*real_power radius (-sigma).
  have hP := @real_power_product R 2 (radius/2) sigma (ler0n R 2) (ltW hRadiusHalf).
  have eRadius : 2*(radius/2)=radius by rewrite mulrC divfK ?pnatr_eq0.
  rewrite eRadius in hP.
  rewrite !real_power_negative_exponent ?ltW // hP invfM mulrA mulfV ?mul1r //.
  by rewrite gt_eqF ?real_power_strictly_positive ?ltr0n.
apply: le_trans hNorm _.
rewrite eExp ePow eJ /Gamma0.
have eK : (#|JJJ|%:R : R)*(G0*(real_power 2 sigma*real_power radius (-sigma))*j0) =
    #|JJJ|%:R *(G0*real_power 2 sigma*real_power radius (-sigma)*j0) by ring.
have eK' : (1+(#|JJJ|%:R : R))*G0*real_power 2 sigma*real_power radius (-sigma)*j0 =
    (1+(#|JJJ|%:R : R))*(G0*real_power 2 sigma*real_power radius (-sigma)*j0) by ring.
rewrite eK eK'.
apply: ler_wpM2r _ _.
- exact (mulr_ge0 (mulr_ge0 (mulr_ge0 (ltW hG0) (real_power_nonnegative _ _))
    (real_power_nonnegative _ _)) hJpos).
by rewrite lerDr ler01.
Qed.
End ActualHomogeneousAffineInteriorEstimate.
