(** Giusti (2003), Proposition 10.1 and Theorem 10.3, pp. 350–352.
    The tested coefficient pairings of (10.8) exist on the
    actual support of the cutoff. The square bound for (10.11)
    then has constants independent of the tangential step. *)
From mathcomp Require Import all_boot all_order all_algebra
  boolp functions classical_sets reals constructive_ereal ereal topology ring.
From Federer Require Import GrassmannAbbreviations EuclideanInnerProduct EuclideanHomInnerCharts
  FiniteCoordinates InnerMetric InnerNorm InnerProductUP HilbertFormCompactness RealNormUP NormMetric
  Hom HomCompositionDeterminant NormHigherCurveDerivativeUP DifferenceQuotientBasics
  EuclideanLebesgueDimensions MeasureUP MeasureRestriction MeasureIntegralUP MeasurableFunctionUP
  PartialFunctionBasic SummableRealFunctionUP RadialHolderExtensionPolar
  SymmetricForms SymmetricOperatorNorm EllipticSystemForms Bilinear.
From Giusti2003 Require Import BoundaryPrincipalEnergy BoundaryTestNorm BoundaryVolumeLoad
  BoundaryCoefficientIntegration BoundaryCoefficientDifferenceBound BoundaryPrincipalMoment.
From Giusti2003 Require Import BoundaryCutoffMoment BoundaryUniformStepConstant.
From Giusti2003 Require Import BoundaryVolumePrincipalEstimate BoundaryTangentialTranslation
  BoundarySupportedCoefficientPair BoundaryCoefficientMeasurability.
From Federer Require Import RealMetricBackground BorelFunctionUP EuclideanAdditiveGroup
  NormMetricScaleContinuity EuclideanHomOperator EllipticL2SquaredIntegral.
Import Order.TTheory GRing.Theory Num.Theory.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section BoundaryVolumePatchEstimate.
Variables (R : realType) (n k : nat).
Local Notation X := (R_n R n.+1).
Local Notation Y := (R_n R k).
Local Notation H := (Hom X Y).
Local Notation hX := (@euclidean_inner_productP R n.+1).
Local Notation hY := (@euclidean_inner_productP R k).
Local Notation hH := (@euclidean_hom_inner_productP R n.+1 k).
Local Notation NX := (inner_norm hX).
Local Notation NY := (inner_norm hY).
Local Notation NH := (inner_norm hH).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GH := (inner_norm_real_norm hH).
Local Notation E := (inner_metric_space hX).
Local Notation HT := (inner_metric_space hH).
Local Notation YT := (inner_metric_space hY).
Local Notation Leb := (@euclidean_lebesgue_measure R n.+1).
Local Notation normal := (@coordinate_head R n).
Local Notation half := [set x : E | 0 < normal x].
Local Notation mu := (measure_restrict Leb half).
Local Notation hm := (measure_restrict_is_measure (@euclidean_lebesgue_is_measure R n.+1) half).
Local Notation I g a := (is_measure_integral mu (real_total_integrand g) a%:E).
Local Notation MH f := (is_measure_measurable_function mu (partial_function_total (f : E -> HT))).
Local Notation MY f := (is_measure_measurable_function mu (partial_function_total (f : E -> YT))).
Local Notation MR g := (is_measure_measurable_function mu (real_total_integrand g)).
Local Notation SqY f := (fun x => (NY (f x))^+2).
Local Notation SqH f := (fun x => (NH (f x))^+2).
Local Notation dotH := (@euclidean_hom_inner_product R n.+1 k).
Local Notation dotY := (@euclidean_inner_product R k).
Local Notation op := (symmetric_operator_norm GH.1 (fun z : R^o => (`|z|)%R)).
Variables (e : X) (t : R).
Hypotheses (hE : normal e = 0) (he : NX e <= 1) (ht : t != 0).
Variables (A : X -> S_m H R^o 2) (u g : X -> Y) (Du : X -> H) (eta : X -> R^o) (J : X -> Hom X R^o).
Variable K : set X.
Variable L : R.
Hypothesis hA : forall x y, K x -> K y -> (op (A y-A x)%R <= (L*NX (y-x))%:E)%E.
Local Notation Q f := (difference_quotient_dir f e t).
Local Notation B f := (difference_quotient_dir f e (-t)).
Local Notation v := (fun x => (eta x)^+2 *: Q u x).
Local Notation Z := (fun x => hom_comp (@scalar_coefficient_linear_map R Y (Q u x)) (J x)).
Local Notation W := (@giusti_10_1_cutoff_gradient R E H eta (Q Du) Z).
Local Notation V := (@giusti_10_1_squared_cutoff_gradient R E H eta (Q Du) Z).
Local Notation Ashift := (fun x => A (x+t*:e)).
Local Notation a0 x f h := (elliptic_form_value (A x) f h).
Local Notation a1 x f h := (elliptic_form_value (Ashift x) f h).
Local Notation comm := (fun x => elliptic_form_value (Q A x) (Du x) (V x)).
Local Notation cut := (fun x => eta x*:Q Du x).
Local Notation back := (fun x => V (x+(-t)*:e)).
Local Notation RT := (real_line_metric R).
Local Notation CB A p q := (fun x : E => (elliptic_form_value (A x) p q : RT)).

Theorem giusti_10_3_volume_patch_estimate
    (alpha M J0 w0 u0 d0 g0 q0 a : R) :
  0 < alpha -> 0 <= M -> 0 <= L -> 0 <= J0 ->
  (forall x, K x -> (op (A x) <= M%:E)%E) ->
  (forall p q, is_borel_function (CB A p q)) ->
  (forall x, `|eta x| <= 1) -> (forall x y, `|J x y| <= J0*NX y) ->
  (forall x, V x <> 0 -> K x /\ K (x+t*:e)) ->
  (forall x, Z x <> 0 -> K (x+t*:e)) ->
  MH Du -> MH (Q Du) -> MH W -> MH Z -> MH V -> MY g ->
  I (SqH Du) d0 -> I (SqH (Q Du)) q0 ->
  I (SqH W) w0 -> I (SqY (Q u)) u0 -> u0 <= d0 -> I (SqY g) g0 ->
  MR (SqH cut) ->
  (forall cv, I (SqH V) cv -> exists ct, MY (B v) /\ I (SqY (B v)) ct /\ ct <= cv) ->
  (forall s, I (fun x => dotY (g x) (B v x)) s -> I (fun x => a0 x (Du x) (B V x)) s) ->
  I (fun x => a1 x (W x) (W x)) a -> alpha*w0 <= a ->
  let C1 := 2*((2*M+1)/alpha+1) in
  let C2 := 2*((alpha+1)/alpha^+2) in
  exists h, I (SqH cut) h /\
    h <= (C1*J0^+2+3*C2*L^+2)*d0+3*C2*g0.
Proof.
move=> hAlpha hM hL hJ0 hBound hAB hEta hJ hVSupp hZSupp
  hDu hQ hW hZ hV hg hd0 hq0 hw0 hu0 hUle hg0 hCut hPsi hWeak ha hC.
have sqNonnegative (Y0 : lmodType R) (b0 : Y0 -> Y0 -> R) (h0 : is_inner_product b0)
    (F0 : E -> Y0) s : I (fun x => (inner_norm h0 (F0 x))^+2) s -> 0 <= s.
  move=> hs.
  have h := @total_integral_nonnegative R E mu _ _ hm (fun x => sqr_ge0 (inner_norm h0 (F0 x))) hs.
  by rewrite lee_fin in h.
have hw := sqNonnegative H dotH hH W w0 hw0.
have hgpos := sqNonnegative Y dotY hY g g0 hg0.
have hdpos := sqNonnegative H dotH hH Du d0 hd0.
have hZm := (@elliptic_total_l2_squared_integral R E mu H dotH hH Z hm hZ).1.
have [z0 [hz0 /andP[hz hzU]]] := @giusti_10_1_cutoff_rank_one_moment R n.+1 k E mu hm J J0 hJ0 hJ
  (Q u) u0 hZm hu0.
have hZbound := le_trans hzU (@ler_wpM2l R (J0^+2) (sqr_ge0 _) _ _ hUle).
have hAplus p q : is_borel_function (CB Ashift p q).
  have eAplus : CB Ashift p q = CB (fun x => A (@euclidean_translation R n.+1 (t*:e) x)) p q.
    by apply: funext=> x; rewrite /euclidean_translation [t*:e+x]addrC.
  by rewrite eAplus; exact: (@giusti_10_3_chart_shifted_coefficient_borel R n.+1 k A hAB e t p q).
have hQAB := @giusti_10_3_chart_difference_coefficient_borel R n.+1 k A hAB e t.
have hCom := @giusti_10_3_chart_total_pairing_measurable R n.+1 k (Q A) hQAB half Du V hDu hV.
have hDpair := @giusti_10_1_supported_coefficient_pair_integral R n.+1 k half Ashift hAplus
  Z Z M z0 z0 hM (fun x hx => hBound (x+t*:e) (hZSupp x hx)) hZ hZ hz0 hz0.
have [d [hd hD]] := hDpair.
have hdV : d <= M*z0.
  apply: le_trans (ler_norm _) _.
  by rewrite -mulrA -expr2 sqr_sqrtr // in hD.
pose basisH := @hom_rank_one_base R X Y n.+1 k (@coordinate_basis R n.+1) (@coordinate_basisP R n.+1)
  (@coordinate_basis R k).
have hBasisH := @hom_rank_one_baseP R X Y n.+1 k (@coordinate_basis R n.+1) (@coordinate_basisP R n.+1)
  (@coordinate_basis R k) (@coordinate_basisP R k).
have [vv [hvv _]] := @giusti_10_1_squared_cutoff_test_square_bound R E H dotH hH _ basisH hBasisH
  mu hm eta (Q Du) Z w0 z0 hEta hW hZ hV hw0 hz0.
have [hBack hBackI] := @giusti_8_5_tangential_translate_square R n e (-t) hE H dotH hH V vv hV hvv.
have hBackEq : (fun x => V (@euclidean_translation R n.+1 ((-t)*:e) x)) = back.
  by apply: funext=> x; rewrite /euclidean_translation addrC.
rewrite hBackEq in hBack.
have eBackSquare : SqH (fun x => V (@euclidean_translation R n.+1 ((-t)*:e) x)) = SqH back.
  by apply: funext=> x; rewrite /euclidean_translation addrC.
rewrite eBackSquare in hBackI.
have hBackSupport x (hx : back x <> 0) : K x.
  have hh := (hVSupp (x+(-t)*:e) hx).2.
  by rewrite -addrA scaleNr addNr addr0 in hh.
have [left [hLeft _]] := @giusti_10_1_supported_coefficient_pair_integral R n.+1 k half A hAB
  Du V M d0 vv hM (fun x hx => hBound x (hVSupp x hx).1) hDu hV hd0 hvv.
have [right [hRight _]] := @giusti_10_1_supported_coefficient_pair_integral R n.+1 k half A hAB
  Du back M d0 vv hM (fun x hx => hBound x (@hBackSupport x hx)) hDu hBack hd0 hBackI.
have [b [hb _]] := @giusti_10_1_supported_coefficient_pair_integral R n.+1 k half Ashift hAplus
  (Q Du) V M q0 vv hM (fun x hx => hBound (x+t*:e) (hVSupp x hx).2) hQ hV hq0 hvv.
have [h [hi hB]] := @giusti_10_3_volume_principal_estimate R n k e t hE he ht A u g Du eta J K L hA
  alpha M (Num.sqrt w0) (Num.sqrt z0) d0 g0 left right a d b hAlpha hL
  (sqrtr_ge0 _) (sqrtr_ge0 _) hgpos hEta hVSupp hDu hW hZ hV hg hd0
  ltac:(by rewrite sqr_sqrtr) ltac:(by rewrite sqr_sqrtr) hg0 hCom hCut hPsi hWeak hLeft hRight ha hd hb
  ltac:(by rewrite sqr_sqrtr) ltac:(by rewrite sqr_sqrtr).
pose C1 := 2*((2*M+1)/alpha+1).
pose C2 := 2*((alpha+1)/alpha^+2).
have hC1 : 0 <= C1.
  apply: mulr_ge0 (ler0n R 2) _.
  apply: addr_ge0 _ (@ler01 R).
  apply: divr_ge0 _ (ltW hAlpha).
  exact: addr_ge0 (mulr_ge0 (ler0n R 2) hM) (@ler01 R).
have hC2 : 0 <= C2.
  exact: mulr_ge0 (ler0n R 2) (divr_ge0 (addr_ge0 (ltW hAlpha) ler01) (sqr_ge0 alpha)).
have hCommB : (L*Num.sqrt d0)^+2 <= L^+2*d0 by rewrite exprMn sqr_sqrtr.
have hFinal := @giusti_10_3_uniform_step_bound R C1 C2 (Num.sqrt z0) (L*Num.sqrt d0)
  0 g0 L J0 d0 h hC1 hC2 (lexx 0) hgpos
  ltac:(by rewrite sqr_sqrtr) hCommB ltac:(by rewrite sqrtr0 add0r).
move=> C1' C2'.
exists h; split=> //.
by rewrite add0r in hFinal.
Qed.
End BoundaryVolumePatchEstimate.
