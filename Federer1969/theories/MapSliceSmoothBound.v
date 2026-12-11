(** Federer (1969), 4.3.1, p. 436: the case of a smooth map in the
    estimate

      [T restricted f^# phi](psi) <= Lip(f|K)^n ||T|| [(||phi|| o f) ||psi||].

    For a map g of class infinity on an open neighbourhood Z of spt T
    one has [g#(T restricted psi)](phi) = T(psi wedge g^# phi) and
    g^# phi(x) is a simple covector.  Hence 1.8.1, p. 39, gives
    ||psi(x) wedge g^# phi(x)|| <= ||psi(x)|| ||Dg(x)||^n ||phi(g x)||.
    The current pushed forward is the restriction to Z of
    T restricted psi; this is the current used in the smoothing of
    4.1.14, p. 371. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormRegularity InnerNorm HilbertFormCompactness
  FiniteCoordinates AlternatingProduct OneFormIdentification
  FiniteDualDimension ExteriorDeterminant ScalarCoefficients
  GrassmannAbbreviations EuclideanInnerProduct ExteriorGrading
  AlternatingForms AlternatingZero AlternatingDual AlternatingPairing
  CovectorProducts SimpleCovectors SimpleUnitContraction SimpleAdaptedBasis
  Comass ComassWedgeSymmetry CurrentFormBinomialWedge
  CurrentFormPullbackDifferenceBound CurrentDomain CurrentCoefficientNorms
  CurrentSpaces CurrentMultivectorDual MultivectorDualSealed ContinuousDualUP
  RealFunctionalNormUP CurrentIntegrationCriterion NormalisedCurrentSealed
  CurrentRadonSupport CurrentMapDifferential EuclideanHomOperator
  CurrentProperSupport CurrentProperSupportDomain CurrentPushforwardSealed
  CurrentPushforwardUP CurrentPushforwardCutoff CurrentScalarCutoffs
  CurrentContraction CurrentContractionSupport CurrentTestFormProduct
  CurrentOpenRestriction CurrentOpenRestrictionSupport SmoothCompactSet
  SmoothFormPullbackUP SmoothFormPullbackSealed SmoothFunctionSpaceUP
  SmoothTestSpaces SmoothTestEvaluation DistributionVariationDomain
  DistributionIntegrationRepresentationUP
  NormalisedDistributionRepresentationUP PartialFunctionBasic
  SummableRealFunctionUP MeasureUP MeasureAlmostUP MeasureAlmostBasic
  PartialExtendedOrderLoci MeasureIntegralUP MeasureIntegralComparison.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [map_slice_top_form_simple]: every n-covector of R^n
    is simple, Federer 1.6.1, p. 23, used in 4.3.1, p. 436.
    Supporting lemma. *)
Lemma map_slice_top_form_simple (R:realType) (h2:(1+1:R)!=0) n
    (w:A_m (R_n R n) R^o n):(0<n)%N->simple_covector h2 w.
Proof.
move=>hn.
rewrite (top_covector_expansion h2 (@coordinate_basisP R n) w).
apply:simple_covector_scale=>//.
by rewrite /omega_lambda;eexists.
Qed.

Section MapSliceWedgeComass.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation AN:=(fun d=>@current_form_comass R h2 N d).
Local Notation BN:=(@current_form_comass R h2 n n).
Local Notation Op:=(@euclidean_operator_norm R N n).

(** Source for [map_slice_wedge_pullback_comass]: for a k-covector a
    and a linear map F with ||F|| <= c, ||a wedge F^# w|| <=
    ||a|| ||w|| c^n, by 1.8.1, p. 39, since F^# w is simple, as used
    in 4.3.1, p. 436.  Supporting lemma. *)
Lemma map_slice_wedge_pullback_comass (a:A_m X R^o k) (F:Hom X Y) (c:R)
    (w:A_m Y R^o n):
  0<=c->Op F<=c->
  AN (k+n) (form_wedge h2 (scalar_bilinear R) a
    (@A_m_dual R X Y R^o (hom_as_linear F) n w))<=AN k a*(BN w*c^+n).
Proof.
move=>hc hF.
have hPull:=@current_form_linear_pullback_bound R h2 N n n F c w hc hF.
have hA:0<=AN k a:=real_seminorm_nonnegative
  (@current_form_comass_real_norm R h2 N k).1 a.
apply:le_trans (ler_wpM2l hA hPull).
case:k a hA=>[|k'] a hA.
  have h:=@current_comass_binomial_wedge R h2 N 0 n a
    (@A_m_dual R X Y R^o (hom_as_linear F) n w).
  by rewrite bin0 mul1r in h.
case:n w F hF hPull=>[|n'] w F hF hPull.
  have h:=@current_comass_binomial_wedge R h2 N k'.+1 0 a
    (@A_m_dual R X _ R^o (hom_as_linear F) 0 w).
  have hC:'C(k'.+1+0,k'.+1)= 1 by rewrite addn0 binn.
  by rewrite hC mul1r in h.
apply:(@comass_simple_wedge_bound R h2 X (@euclidean_inner_product R N)
  (@euclidean_inner_productP R N) N (@coordinate_basis R N)
  (@coordinate_basisP R N) k'.+1 n'.+1 (ltn0Sn k') (ltn0Sn n') a
  (@A_m_dual R X _ R^o (hom_as_linear F) n'.+1 w)
  (AN k'.+1 a) (AN n'.+1 (@A_m_dual R X _ R^o (hom_as_linear F) n'.+1 w))
  (AN (k'.+1+n'.+1) (form_wedge h2 (scalar_bilinear R) a
    (@A_m_dual R X _ R^o (hom_as_linear F) n'.+1 w)))).
- right;apply:simple_covector_pullback.
  exact:map_slice_top_form_simple.
- exact:comassP.
- exact:comassP.
- exact:comassP.
Qed.
End MapSliceWedgeComass.

Section MapSliceSmoothBound.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Full:=(fun _:Y=>True).
Local Notation hFull:=(fun (y:Y) (_:True)=>norm_full_domain_interior NY y).
Variables U Z:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Arguments hU : clear implicits.
Hypothesis hZ:forall x,Z x->norm_domain_interior NX Z x.
Arguments hZ : clear implicits.
Hypothesis hZU:forall x,Z x->U x.
Local Notation UT:=(current_domain R N U).
Local Notation AN:=(fun d=>@current_form_comass R h2 N d).
Local Notation BN:=(@current_form_comass R h2 n n).
Local Notation evU:=(fun d=>@current_test_value R h2 N U hU d).
Local Notation evZ:=(fun d=>@current_test_value R h2 N Z hZ d).
Local Notation evV:=(@current_test_value R h2 n Full hFull n).
Local Notation DV:=(@current_test_space R h2 n Full hFull n).
Local Notation inc d:=(smooth_test_inclusion
  (@current_smooth_space_laws R h2 N U hU d)).
Local Notation contract psi T:=(@current_contraction R h2 N k n U hU
  (inc k psi) T).
Variable T:@current_space R h2 N U hU (k+n).
Hypothesis hT:@is_integration_representable_current R h2 N (k+n) U hU T.
Local Notation mu:=(@NormalisedCurrent.measure R h2 N (k+n) U hU T hT).
Local Notation xi:=(@NormalisedCurrent.auxiliary_density R h2 N (k+n) U hU
  T hT).
Let hNormal:=@NormalisedCurrent.laws R h2 N (k+n) U hU T hT.
Let hBase:=normalised_distribution_representation_laws hNormal.
Let hm:=distribution_representation_measure hBase.
Variable K:smooth_compact_set hNX Z.
Hypothesis hK:@current_support R h2 N U hU (k+n) T `<=`
  smooth_compact_carrier K.
Variable chi:@current_test_space R h2 N U hU k.
Local Notation S:=(@current_open_restriction R h2 N n Z U hZ hU hZU
  (contract chi T)).
Variable g:X->Y.
Hypothesis hg:norm_class_all_orders hNX hNY Z g.
Hypothesis hgImage:forall x,Z x->Full (g x).
Hypothesis hp:@is_current_proper_on_support R h2 N n n Z hZ Full S g hgImage.
Local Notation Push:=(@CurrentPushforward.value R h2 N n n Z Full hZ hFull
  S g hgImage hg hp).
Variable L:R.
Hypothesis hL:0<=L.
Hypothesis hCap:forall x,@current_support R h2 N U hU (k+n) T x->
  @euclidean_operator_norm R N n (@current_map_differential R N n Z g x)<=L.

(** Source for [map_slice_smooth_support]: spt(T restricted psi)
    restricted to Z lies in spt T, Federer 4.1.7, pp. 355-356, as used
    in 4.3.1, p. 436.  Supporting lemma. *)
Lemma map_slice_smooth_support x:
  @current_support R h2 N Z hZ n S x->
  @current_support R h2 N U hU (k+n) T x.
Proof.
move=>hx.
apply:(@current_contraction_support_subset R h2 N k n U hU (inc k chi) T).
exact:(@current_open_restriction_support_subset R h2 N n Z U hZ hU hZU
  (contract chi T) x hx).
Qed.

(** Source for [map_slice_smooth_test_bound]: if g is of class
    infinity near spt T and ||Dg|| <= L on spt T, then
    [g#(T restricted psi)](phi) <= int h(g x) L^n ||psi(x)|| d||T|| x
    whenever ||phi|| <= h; this is the smooth case of the estimate of
    Federer 4.3.1, p. 436, with Lip(f|K) replaced by the bound L of
    ||Dg|| (1.8.1, p. 39).  Direct formalisation of the smooth case. *)
Theorem map_slice_smooth_test_bound (h:Y->R) (b:R):
  (forall y,0<=h y)->
  is_measure_integral mu (real_total_integrand
    (fun x:UT=>h (g (set_val x))*(L^+n*AN k (evU k chi (set_val x)))))
    b%:E->
  forall phi:DV,(forall y,BN (evV phi y)<=h y)->
  @current_value R h2 n Full hFull n Push phi<=b.
Proof.
move=>hPositive hIntegral phi hPhi.
have[gamma [W [hW [hKW [hWZ hOne]]]]]:=
  @current_compact_scalar_cutoff R h2 N Z hZ K.
rewrite (@current_pushforward_original_cutoff_formula R h2 N n n Z Full hZ
  hFull S g hgImage hg hp phi gamma); last first.
  move=>x hx _.
  have hxT:=map_slice_smooth_support hx.
  apply:(@filterS _ _ _ W);first by move=>z hz;exact:hOne z hz.
  have hxW:W x by apply:hKW;apply:hK.
  by apply:open_nbhs_nbhs;split.
rewrite current_open_restriction_evaluation current_contraction_evaluation.
set rho:=current_pushforward_cutoff_test _ _ _ _.
pose psi:=@current_test_form_product R h2 N k n U hU (inc k chi)
  (@current_open_test_extension R h2 N n Z U hZ hU hZU rho).
change (@current_value R h2 N U hU (k+n) T psi<=b).
have hSource:=distribution_representation_action hBase psi.
change (is_measure_integral mu (real_total_integrand
  (fun x:UT=>@MultivectorDual.evaluation R X (k+n) (xi x)
    (evU (k+n) psi (set_val x))))
  (@current_value R h2 N U hU (k+n) T psi)%:E) in hSource.
have hSupport:measure_almost_everywhere mu
    [set x:UT|@current_support R h2 N U hU (k+n) T (set_val x)].
  exact:(@current_radon_outside_support_null R h2 N (k+n) U hU T hT).
have hPointwise x:@current_support R h2 N U hU (k+n) T (set_val x)->
    @MultivectorDual.evaluation R X (k+n) (xi x) (evU (k+n) psi (set_val x))<=
      h (g (set_val x))*(L^+n*AN k (evU k chi (set_val x))).
  move=>hx.
  have hxW:W (set_val x):=hKW _ (hK hx).
  have hxZ:Z (set_val x):=hWZ _ hxW.
  pose D:=@current_map_differential R N n Z g (set_val x).
  have hValue:evU (k+n) psi (set_val x)=form_wedge h2 (scalar_bilinear R)
      (evU k chi (set_val x))
      (@A_m_dual R X Y R^o (hom_as_linear D) n (evV phi (g (set_val x)))).
    rewrite /psi (@current_test_form_product_values R h2 N k n U hU
      (inc k chi) _ (set_val x) (set_valP x)).
    congr (form_wedge _ _ _ _).
    rewrite (@current_open_test_extension_values R h2 N n Z U hZ hU hZU).
    rewrite /rho (@current_pushforward_cutoff_test_values R h2 N n n Z Full
      hZ hFull g hgImage hg phi gamma (set_val x) hxZ).
    rewrite (hOne _ hxW) zero_formK scale1r.
    exact:(@smooth_form_pullback_values R N n n Z Full _ _ _ _ g _
      (@SmoothFormPullback.laws R h2 N n n Z Full hZ hFull
        g hgImage hg) _ (set_val x) D hxZ
      (@current_map_differential_actual R N n Z g hg (set_val x) hxZ)).
  rewrite hValue.
  have hPair:=real_functional_norm_bound
    (continuous_dual_norm_laws (@current_multivector_continuous_dual R h2 N
      (k+n)) (xi x))
    (form_wedge h2 (scalar_bilinear R) (evU k chi (set_val x))
      (@A_m_dual R X Y R^o (hom_as_linear D) n (evV phi (g (set_val x))))).
  have hUnit:=normalised_distribution_density_unit_bound hNormal x.
  have hWedge:=@map_slice_wedge_pullback_comass R h2 N n k
    (evU k chi (set_val x)) D L (evV phi (g (set_val x))) hL
    (hCap hx).
  have hA:0<=AN k (evU k chi (set_val x)):=real_seminorm_nonnegative
    (@current_form_comass_real_norm R h2 N k).1 _.
  have hW0:0<=AN (k+n) (form_wedge h2 (scalar_bilinear R)
      (evU k chi (set_val x))
      (@A_m_dual R X Y R^o (hom_as_linear D) n (evV phi (g (set_val x))))).
    exact:(real_seminorm_nonnegative
      (@current_form_comass_real_norm R h2 N (k+n)).1 _).
  apply:le_trans (ler_norm _) _.
  apply:le_trans hPair _.
  apply:le_trans (ler_wpM2r hW0 hUnit) _.
  rewrite mul1r;apply:le_trans hWedge _.
  rewrite mulrC mulrA;apply:(ler_wpM2r hA).
  apply:ler_wpM2r;first exact:exprn_ge0.
  exact:hPhi.
have hOrder:measure_almost_everywhere mu
    (partial_extended_le_locus
      (real_total_integrand (fun x:UT=>@MultivectorDual.evaluation R X (k+n)
        (xi x) (evU (k+n) psi (set_val x))))
      (real_total_integrand
        (fun x:UT=>
          h (g (set_val x))*(L^+n*AN k (evU k chi (set_val x)))))).
  apply:(@measure_almost_everywhere_mono R UT mu hm _ _ _ hSupport)=>x hx.
  exists (@MultivectorDual.evaluation R X (k+n) (xi x)
    (evU (k+n) psi (set_val x)))%:E,
    (h (g (set_val x))*(L^+n*AN k (evU k chi (set_val x))))%:E.
  split;first by rewrite real_total_integrand_graph.
  split;first by rewrite real_total_integrand_graph.
  rewrite lee_fin;exact:hPointwise x hx.
have hBound:=@measure_integral_monotone R UT mu hm _ _ _ _
  hSource hIntegral hOrder.
by rewrite lee_fin in hBound.
Qed.
End MapSliceSmoothBound.
