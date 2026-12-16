(** MK2, Lemma 6.14, pp. 20–21. Apply the Dirichlet estimate to
    the linearised distribution and restore the printed radius weights. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import Hom GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  EuclideanLebesgueDimensions EuclideanBallVolume InnerMetric InnerNorm InnerNormedTopology InnerProductUP
  HilbertFormCompactness RealNormUP NormDifferentialUP Distributions SymmetricForms SymmetricOperatorNorm
  EllipticSystemForms MeasureUP MeasureRestriction MeasureAlmostUP TotalScalarLpFiniteSeminorm.
From MK2 Require Import VectorSobolevTrace NegativeNorms EllipticOperators Ellipticity HessianRemainderEstimate.
From MK2 Require Import DirichletLoneEstimate ComparisonTraceEmbedding.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section ComparisonFromDirichlet.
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
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GY := (inner_norm_real_norm hY).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation Leb := (@euclidean_lebesgue_measure R m).
Local Notation omega := (@euclidean_unit_ball_volume R m).
Local Notation b0 := (@mk2_6_5_laplacian_form R m k).
Local Notation op := (symmetric_operator_norm GH.1 (fun t : R^o => `|t|)).
Local Notation U a r := [set x : E | NX (x-a)<r].
Local Notation mu W := (measure_restrict Leb W).
Local Notation DD W hW := (@distribution_space R X Y NX NY GX GY W hW).
Local Notation Neg W hW := (@mk2_6_6_negative_norm R m k W hW 0 +oo).
Local Notation N W := (finite_total_scalar_lp_norm (mu W) 1%:E).
Local Notation Trace W hW p u F := (@mk2_6_16_vector_w1p_zero_trace R m k W hW p u F).
Local Notation act W hW D := (@mk2_6_2_T_action R m k W hW D).

Theorem mk2_6_14_comparison_with_linearised_coefficients :
  exists (eps : R) (Gamma : R -> R), 0 < eps <= 1/2 /\
  (forall s t, s <= t -> Gamma s <= Gamma t) /\
  (forall L, 0 <= L -> 0 < Gamma L) /\
  forall (a : X) (r : R) (hU : forall x, U a r x -> norm_domain_interior NX (U a r) x)
    (Q B : X -> A) (u v : X -> Y) (Du Dv Dw : X -> H)
    (R0 TQ TB : DD (U a r) hU) L Theta LB bu bv,
    0 < r -> 0 <= L -> 0 <= Theta -> 0 <= LB -> r*LB <= L*Theta ->
    Trace (U a r) hU 2 (fun x => v x-u x) (fun x => Dv x-Du x) ->
    measure_almost_everywhere (mu (U a r)) [set x | (op (B x-b0)%R <= eps%:E)%E] ->
    (forall x y, U a r x -> U a r y -> (op (B x-B y)%R <= (LB*NX (x-y))%:E)%E) ->
    (forall x, U a r x -> (op (Q x) <= (L*(NH (Dv x-Dw x)+NH (Du x-Dw x))/2)%:E)%E) ->
    is_elliptic_gradient_square (U a r) (fun x => Du x-Dw x) bu ->
    is_elliptic_gradient_square (U a r) (fun x => Dv x-Dw x) bv ->
    act (U a r) hU (U a r) Q (fun x => Dv x-Du x) TQ ->
    act (U a r) hU (U a r) B (fun x => Dv x-Du x) TB ->
    R0 - TQ = TB ->
    (((r^+m.+1)^-1)%:E * (N (U a r) (fun x => NY (v x-u x)))%:E <=
     (Gamma (L*Theta)*(r^+m)^-1)%:E * (Neg (U a r) hU R0 + (L*(bu+bv))%:E))%E.
Proof.
have [eps [Gamma [heps [hMono hGamma]]]] := @mk2_6_11_lone_estimate_nondecreasing R n k.
exists eps, Gamma; split=> //; split=> //; split.
- move=> L hL; exact: (hGamma L hL).1.
move=> a r hU Q B u v Du Dv Dw R0 TQ TB L Theta LB bu bv hr hL hTheta hLB hLT
  hTrace hNear hLip hQ hu hv hTQ hTB hR.
pose d := N (U a r) (fun x => NY (v x-u x)).
pose mass := omega*r^+m.
have hOm0 : 0 <= omega := ltW (@euclidean_unit_ball_volumeE R m).2.
have hMass : 0 <= mass by rewrite /mass mulr_ge0 // exprn_ge0 // ltW.
have hVol : mu (U a r) setT=mass%:E.
  rewrite /measure_restrict setIT.
  have e : U a r=[set x : E | `|x-a|<r] by apply/seteqP; split=> x; rewrite /= inner_norm_topologyE.
  rewrite e; exact: (@euclidean_ball_measure R m a r hr).
have hTrace1 := @mk2_6_14_zero_trace_ltwo_to_lone R m k (U a r) hU mass _ _ hMass hVol hTrace.
have hTB0 : act (U a r) hU setT B (fun x => Dv x-Du x) TB.
  apply: (@mk2_6_3_T_common_domain R m k (U a r) hU (U a r) setT B B
    (fun x => Dv x-Du x) (fun x => Dv x-Du x) TB _ _ hTB).
  - by rewrite setIid setTI.
  by move=> x _.
have [hGamma0 hEst] := hGamma (L*Theta) (mulr_ge0 hL hTheta).
have hD := @hEst a r hU B _ _ TB LB hr hLB hLT hTrace1 hTB0 hNear hLip.
have hBound := @mk2_6_14_comparison_from_adjoint R m k (U a r) Q Du Dv Dw hU
  L bu bv r (Gamma (L*Theta)) d TQ TB R0 hL hr (ltW hGamma0) hQ hu hv hTQ hR hD.
pose c := (r^+m.+1)^-1.
have hc : 0 < c by rewrite /c invr_gt0 exprn_gt0.
have hcE : (0 < c%:E)%E by rewrite lte_fin.
have hcFin : c%:E \is a fin_num by rewrite fin_numElt ltNyr ltry.
have hScaled :
    (c%:E*d%:E <= c%:E*((Gamma (L*Theta)*r)%:E*(Neg (U a r) hU R0+(L*(bu+bv))%:E)))%E.
  rewrite (@lee_pmul2l R c%:E hcFin hcE).
  exact: hBound.
rewrite muleA -[(c%:E*(Gamma (L*Theta)*r)%:E)%E]EFinM in hScaled.
have hcR : c*r = (r^+m)^-1.
  have hr0 := lt0r_neq0 hr.
  by rewrite /c exprS invfM [r^-1*(r^+m)^-1]mulrC -mulrA (mulVf hr0) mulr1.
have e : c*(Gamma (L*Theta)*r)=Gamma (L*Theta)*(r^+m)^-1.
  have e0 : c*(Gamma (L*Theta)*r)=Gamma (L*Theta)*(c*r) by ring.
  by rewrite e0 hcR.
by rewrite e in hScaled.
Qed.
End ComparisonFromDirichlet.
