(** MK2, Lemma 6.11, p. 18. The negative norm of the
    rescaled signed distribution is bounded by the original
    negative norm multiplied by r^(1-m). *)
From mathcomp Require Import all_boot all_order all_algebra finmap
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts EuclideanLebesgueDimensions InnerMetric
  InnerNorm InnerNormedTopology InnerProductUP HilbertFormCompactness RealNormUP NormMetric Hom NormDifferentialUP
  Distributions CurrentMapDifferential SymmetricForms EllipticSystemForms EllipticSymbolOperator Bilinear
  MeasureUP MeasureSubsetIntegral MeasureIntegralUniqueness SummableRealFunctionUP RealSubsetIntegralAgreement RealSubsetFiniteScale.
From MK2 Require Import NegativeNorms EllipticOperators.
From MK2 Require Import DirichletLoneTests DirichletSignedWeakEquation DirichletLaplaceTransfer
  DirichletAffineTestTransport DirichletAffineVolumeTransport.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section DirichletAffineNegativeNorm.
Variables (R : realType) (m k : nat).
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
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation hLeb := (@euclidean_lebesgue_is_measure R m).
Variables (a : X) (r : R).
Hypothesis hr : 0 < r.
Local Notation f := (@mk2_6_11_ball_coordinate R m a r).
Local Notation g := (@mk2_6_11_ball_coordinate_inverse R m a r).
Local Notation B := [set x : E | `|x|<1].
Local Notation U := [set x : E | NX (x-a)<r].
Hypotheses (hB : forall x, B x -> norm_domain_interior NX B x)
  (hU : forall x, U x -> norm_domain_interior NX U x).
Local Notation DD W hW := (@distribution_space R X Y NX NY GX GY W hW).
Local Notation tv W hW := (@distribution_test_value R X Y NX NY GX GY W hW).
Local Notation valD W hW := (@distribution_value R X Y NX NY GX GY W hW).
Local Notation D W phi := (@current_map_differential R m k W phi).
Local Notation Neg W hW := (@mk2_6_6_negative_norm R m k W hW 0 +oo).
Local Notation act W hW := (@mk2_6_2_T_action R m k W hW setT).
Local Notation c := ((r^+m)^-1).
Local Notation Sub W v s := (is_measure_subset_integral Leb W (real_total_integrand v) s%:E).

Theorem mk2_6_11_negative_norm_ball_transport (Q : X -> A) (F : X -> H) b
    (S : DD U hU) (S0 : DD B hB) :
  act U hU Q F S -> act B hB (fun x => Q (f x)) (fun x => r*:F (f x)) S0 ->
  (Neg U hU S <= b%:E)%E ->
  (Neg B hB S0 <= (r*c*b)%:E)%E.
Proof.
move=> hS hS0 hNeg.
have hr0 : r != 0 := lt0r_neq0 hr.
have hri : 0 < r^-1 by rewrite invr_gt0.
have hri0 : r^-1 != 0 := lt0r_neq0 hri.
have hgf := @mk2_6_11_ball_coordinate_cancel R m a r hr.
have hfg := @mk2_6_11_ball_coordinate_inverse_cancel R m a r hr.
have hBPass x := @mk2_6_11_ball_coordinate_membership R m a r hr x.
have hGPass x : U x <-> B (g x) by rewrite (hBPass (g x)) hfg.
have eg x : g x = -(r^-1*:a)+r^-1*:x by rewrite /g scalerBr addrC.
apply: (@mk2_6_6_negative_norm_le R m k B hB 0 +oo S0 (r*c*b)).2=> theta ht.
pose phi := tv B hB theta.
pose psi y := phi (g y).
have hPhi := @mk2_6_11_elliptic_system_test_of_distribution_test R m k B hB theta.
have [hPsi hDPsi] := @mk2_6_11_affine_compact_test R m k B U (-(r^-1*:a)) r^-1 hri0 hU
  ltac:(by move=> x; rewrite -eg; exact: hGPass x) phi hPhi.
have ePsi : psi = (fun x => phi (-(r^-1*:a)+r^-1*:x)).
  by apply: funext=> x; rewrite /psi eg.
have hPsi0 : is_elliptic_system_test U psi by rewrite ePsi.
have hDp y : U y -> D U psi y = r^-1*:D B phi (g y).
  by move=> hy; rewrite ePsi eg; exact: hDPsi y hy.
have [p ep] := @mk2_6_11_realize_elliptic_system_test R m k U hU psi hPsi0.
have hNT y : U y -> NH (D U (tv U hU p) y) <= r^-1.
  move=> hy.
  have hNY := @mk2_6_6_unit_test_gradient R m k B hB theta ht (g y) ((hGPass y).1 hy).
  rewrite ep hDp // inner_normZ (ger0_norm (ltW hri)) -[r^-1 in leRHS]mulr1.
  exact: (@ler_wpM2l R (r^-1) (ltW hri) _ _ hNY).
have hV := @mk2_6_11_adjoint_uniform_test_bound R m k U hU S b p r^-1 hNeg (ltW hri) hNT.
pose q := valD U hU S p.
pose q0 := valD B hB S0 theta.
pose h y := elliptic_form_value (Q y) (D U psi y) (F y).
have hI : Sub U h (-q).
  have h0 := hS p.
  by rewrite /is_elliptic_energy setTI ep in h0.
have hPull := @mk2_6_11_ball_coordinate_integral R m a r hr h (-q) hI.
pose e x := elliptic_form_value (Q (f x)) (D B phi x) (r*:F (f x)).
have hScale x : B x -> e x = (r*r)*h (f x).
  move=> hx.
  rewrite /h /e (@hDp (f x) ((hBPass x).1 hx)) hgf.
  rewrite (bilZr (elliptic_form_symmetric_bilinear (Q (f x))).1)
    (bilZl (elliptic_form_symmetric_bilinear (Q (f x))).1).
  pose t := elliptic_form_value (Q (f x)) (D B phi x) (F (f x)).
  change (r*t = (r*r)*(r^-1*t)).
  by rewrite -!mulrA [r*(r^-1*t)]mulrA mulfV // mul1r.
have hIP := @real_subset_integral_multiply_finite_scale R E Leb hLeb B e (fun x => h (f x))
  (c*(-q)) (r*r) ltac:(by rewrite mulf_neq0) hScale hPull.
have hI0 : Sub B e (-q0).
  have h0 := hS0 theta.
  by rewrite /is_elliptic_energy setTI in h0.
have eq0 := EFin_inj (measure_integral_unique hIP hI0).
have eq1 : q0 = r*r*c*q.
  apply: oppr_inj; rewrite -eq0; ring.
have hc : 0 < c by rewrite invr_gt0 exprn_gt0.
have hPos : 0 <= r*r*c := mulr_ge0 (mulr_ge0 (ltW hr) (ltW hr)) (ltW hc).
change (`|q0| <= r*c*b).
rewrite eq1 normrM (ger0_norm hPos).
apply: le_trans (@ler_wpM2l R (r*r*c) hPos _ _ hV) _.
have eR : r*r*c*(b*r^-1) = r*c*b.
  have e0 : r*r*c*(b*r^-1) = (r*r^-1)*(r*c*b) by ring.
  by rewrite e0 (mulfV hr0) mul1r.
by rewrite eR.
Qed.
End DirichletAffineNegativeNorm.
