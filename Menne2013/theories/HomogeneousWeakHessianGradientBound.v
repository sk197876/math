(** Menne (2013), Lemma 3.6, p. 725. Use the actual
    linearized weak equations and pass the uniform
    quotient bounds to the weak Hessian. *)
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
From Menne2013 Require Import BallWeakDifferenceQuotient ShiftedQuotientLpEstimate
  HessianCoordinateQuotientBound.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HomogeneousWeakHessianGradientBound.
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

Theorem menne_3_6_homogeneous_hessian_gradient_bound :
  exists (A0 : A) (eps Gamma : R),
    (forall v w, elliptic_form_value A0 v w=dot v w) /\ 0 < eps /\ 0 < Gamma /\
  forall (a : T) r (v : X -> Y) (F : X -> H) (C : X -> X -> A) b,
    0 < r ->
    (forall z x, (op (A0-C z x)%R <= eps%:E)%E) ->
    (forall z w1 w2, is_borel_function (fun x : T => (elliptic_form_value (C z x) w1 w2 : RT))) ->
    (forall j, L2 (B a r) (fun x => v x j)) ->
    (forall i j, L2 (B a r) (fun x => F x (ex i) j) /\
      has_weak_derivative (hB a r) (gt_one_coordinate_multiindex i) (fun x => v x j) (fun x => F x (ex i) j)) ->
    I (B a r) (Len F) b ->
    (forall h z, 0 < h -> NX z <= h -> forall phi, is_elliptic_system_test (B a (r-h)) phi ->
      I (B a (r-h)) (fun x => elliptic_form_value (C z x) (Dq z h F x) (d (B a (r-h)) phi x)) 0) ->
    forall e i j, exists w : X -> R,
      L (B a (r/2)) p w /\ N (B a (r/2)) p w <= Gamma*real_power r (-m%:R-1+m%:R/p)*b /\
      has_weak_derivative (hB a (r/2)) (gt_one_coordinate_multiindex e) (fun x => F x (ex i) j) w.
Proof.
have [A0 [eps [G [hRef [he [hG hQuot]]]]]] := @menne_3_6_shifted_quotient_lp_estimate R n k p hp hmp.
pose j0 := m%:R+1-m%:R/p.
have hp0 : 0 < p := lt_le_trans (ltr0n R 2) hp.
have hmp' : m%:R/p < 1 by rewrite ltr_pdivrMr ?mul1r.
have hm0 : (0:R) <= m%:R := ler0n R m.
have hj0 : 0 < j0 by rewrite /j0; lra.
pose Gamma := G*real_power 2 j0.
have hGamma : 0 < Gamma by rewrite /Gamma mulr_gt0 ?real_power_strictly_positive ?ltr0n.
exists A0,eps,Gamma; split; first exact hRef.
split; first exact he.
split; first exact hGamma.
move=> a r v F C b hr hNear hBorel hv hWeak hb hEq.
have hb0 : 0 <= b.
  have h := @total_integral_nonnegative R T (mu (B a r)) _ _ (hm (B a r))
    (fun x => inner_norm_nonnegative hH (F x)) hb.
  by move: h; rewrite lee_fin.
have hK : 0 <= Gamma*real_power r (-m%:R-1+m%:R/p)*b.
  exact: (mulr_ge0 (mulr_ge0 (ltW hGamma) (real_power_nonnegative _ _)) hb0).
apply: (@menne_3_6_hessian_coordinates_from_quotient_bounds R m k a r p _ F hr hp hK
  (fun i j => (hWeak i j).1)).
move=> h e hh hhr.
pose z := h*:ex e.
have hZ : NX z = h by rewrite /z inner_normZ coordinate_basis_inner_norm mulr1 ger0_norm ?ltW.
have hZB : NX z <= h by rewrite hZ.
have hhR : h < r by lra.
have hq h0 : h0 < r -> 0 < r-h0 by rewrite subr_gt0.
have hClose x : B a (r-h) x -> (op (A0-C z x)%R <= eps%:E)%E by move=> _; exact: hNear.
have [hLP hN] := hQuot a r h z v F (C z) b hh hhR hZB hClose
  (hBorel z) hv hWeak hb (hEq h z hh hZB).
split; first exact hLP.
split.
- have er : (-m%:R-1+m%:R/p : R) = -j0 by rewrite /j0; ring.
  have hR0 : 0 < r/2 by rewrite divr_gt0 ?ltr0n.
  have hLe : r/2 <= r-h by lra.
  have hP : real_power (r-h) (-j0) <= real_power (r/2) (-j0).
    have hPos := real_power_strictly_positive j0 (hq h hhR).
    have hPos0 := real_power_strictly_positive j0 hR0.
    have hA : real_power (r-h) j0 \is Num.pos
      by rewrite posrE.
    have hB : real_power (r/2) j0 \is Num.pos
      by rewrite posrE.
    rewrite (@real_power_negative_exponent R (r-h) j0 (hq h hhR))
      (@real_power_negative_exponent R (r/2) j0 hR0) (lef_pV2 hA hB).
    exact: real_power_monotone (ltW hR0) hLe hj0.
  have hEval : real_power (r/2) (-j0)=real_power 2 j0*real_power r (-j0).
    have hProd := @real_power_product R 2 (r/2) j0 (ler0n R 2) (ltW hR0).
    have eR : 2*(r/2)=r by rewrite mulrC divfK ?pnatr_eq0.
    rewrite eR in hProd.
    rewrite !real_power_negative_exponent ?ltW // hProd invfM mulrA mulfV ?mul1r //.
    by rewrite gt_eqF ?real_power_strictly_positive ?ltr0n.
  apply: le_trans hN _.
  rewrite er /Gamma -[G*real_power 2 j0*real_power r (-j0)]mulrA -hEval.
  exact: (ler_wpM2r hb0 (ler_wpM2l (ltW hG) hP)).
move=> i j.
have [_ [hW _]] := @menne_3_6_ball_weak_difference_quotient R m k a r h z v F
  isT hh hhR hZB hv hWeak.
have hHalf : (r-h)/2 <= r-h by lra.
exact: (@gt_ball_lp_restriction R m a 2 ((r-h)/2) (r-h) _ (ler1n R 2) hHalf (hW i j).1).1.
Qed.
End HomogeneousWeakHessianGradientBound.
