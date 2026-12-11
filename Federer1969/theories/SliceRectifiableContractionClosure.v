(** Federer (1969), 4.3.8 (1), p. 444, supplied proof detail for "every
    bounded Baire form phi": closure of (1) under bounded pointwise
    limits.  Fix psi in D^(m-n)(U) and let T be in F_(m,J)(U).  If
    bounded Baire forms phi_j satisfy (1) at psi, phi_j(f x) -> phi(f x)
    and ||phi_j(f x)|| <= D for x in J u K, and phi is a bounded Baire
    form, then phi satisfies (1) at psi.  The left side converges by
    4.3.1, p. 436 (map_slice_functional_sequence_limit); the right side
    by the bounded convergence theorem 2.4.9, p. 85, dominated through
    SliceRectifiableContractionDominator. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology lra ring.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormClassOneUP NormOpenDomainLaws NormDifferentialLinear InnerNorm
  InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct HausdorffMeasure MeasureUP MeasureIntegralUP
  ExteriorGrading ExteriorHomogeneousProducts AlternatingForms
  AlternatingDual AlternatingPairing AlternatingProduct ExteriorMaps
  LeftInterior ScalarCoefficients LipschitzUP
  SmoothCompactSet SmoothTestSpaces SmoothFormPullbackUP
  SmoothFormPullbackSealed SummableRealFunctionUP CurrentSpaces
  FlatCurrentsUP CurrentTestFormProduct CurrentContraction
  CurrentDegreeTransport CurrentCartesianZeroSwapSlice
  CurrentFlatLipschitzPushforwardSealed CurrentFlatLipschitzPushforwardBasic
  CurrentRectifiableFieldUP CurrentRectifiableSourceUP
  CurrentRectifiableSimpleDensityFlat CurrentRectifiableSourceSupport
  EuclideanBlockLinearMaps MapSliceTopAction MapSliceCurrent
  MapSliceSmoothContraction MapSliceSupport SliceGraphMaps
  SliceGraphCurrents SliceRectifiableAlgebra SliceRectifiableDifferential
  SliceRectifiableGraphAction SliceRectifiableProjectionAction
  SliceRectifiableTestBaire PartialFunctionPostcomposition
  PartialAbsolutePartsGraph MeasureIntegralAbsolute
  MeasureIntegralGraphEquivalence
  SummableRealArithmetic NormClassZeroWhole CurrentLipschitzCompactImage
  CurrentContinuousTestApproximation CurrentCoefficientNorms MapSliceBallForm
  SliceRectifiableContractionTest SliceRectifiableTopForm
  SliceRectifiableContractionScalar SliceRectifiableContractionDominator
  OpenLocalLipschitzCompact LipschitzConstant
  CurrentRectifiableSourceFiniteMass MapSliceImage MapSliceFormLimit
  RealTotalIntegralLimits
  MeasurableLowerLimit VectorDaniellPairingMeasurability CurrentSliceFlatLength
  ExtendedRealOrderLimit ExtendedIncreasingLimitSupremum.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [slice_rectifiable_real_order_limit]: u_j -> l whenever
    |u_j - l| <= C eps eventually for every eps > 0, Federer 2.1.1,
    p. 51 (limits in the extended reals); supplied detail for 4.3.8
    (1), p. 444.  Supporting lemma. *)
Lemma slice_rectifiable_real_order_limit (R:realType) (u:nat->R) (l C:R):
  (forall eps:R,0<eps->exists M:nat,forall j,(M<=j)%N->`|u j-l|<=C*eps)->
  extended_order_limit (fun j=>(u j)%:E) l%:E.
Proof.
move=>hu.
have hu' e:0<e->exists M:nat,forall j,(M<=j)%N->`|u j-l|<e.
  move=>he.
  have hC1:0<`|C|+1 by have:=normr_ge0 C;lra.
  have hq:`|C|/(`|C|+1)*(`|C|+1)=`|C| by rewrite divfK // gt_eqF.
  have hq1:`|C|/(`|C|+1)<1.
    move:hq;set q:=`|C|/(`|C|+1)=>hq;nra.
  have[M hM]:=hu (e/(`|C|+1)) (divr_gt0 he hC1).
  exists M=>j hj;apply:(le_lt_trans (hM j hj)).
  have hCe:C*(e/(`|C|+1))<=`|C|*(e/(`|C|+1)).
    by apply:ler_wpM2r;[rewrite divr_ge0 ?ltW|exact:ler_norm].
  apply:(le_lt_trans hCe).
  have->:`|C|*(e/(`|C|+1))=e*(`|C|/(`|C|+1)) by ring.
  by rewrite gtr_pMr.
split.
  case=>[r hr|//|_].
    have hlr:0<l-r by rewrite subr_gt0 -lte_fin.
    have[M hM]:=hu' _ hlr.
    exists M=>j hj;rewrite lte_fin.
    have:=hM j hj;have:`|l-u j|>=l-u j by exact:ler_norm.
    rewrite distrC;lra.
  by exists 0%N=>j _;exact:ltNyr.
case=>[r hr|_|//].
  have hlr:0<r-l by rewrite subr_gt0 -lte_fin.
  have[M hM]:=hu' _ hlr.
  exists M=>j hj;rewrite lte_fin.
  have:=hM j hj;have:`|u j-l|>=u j-l by exact:ler_norm.
  lra.
by exists 0%N=>j _;exact:ltry.
Qed.

Section SliceRectifiableContractionClosure.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables N n k:nat.
Local Notation X:=(R_n R N).
Local Notation Y:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R N)).
Local Notation NY:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R N)).
Local Notation hNY:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT:=(real_norm_metric_space hNX).
Local Notation YT:=(real_norm_metric_space hNY).
Local Notation Hm:=(@hausdorff_measure R
  (inner_metric_space (@euclidean_inner_productP R N)) (k+n)).
Local Notation A:=(A_m Y R^o n).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Variable K:smooth_compact_set hNX U.
Variable xi:X->exterior_power X (k+n).
Hypothesis hXi:@is_current_rectifiable_field R h2 N (k+n) U K xi.
Variable T:@current_space R h2 N U hU (k+n).
Hypothesis hT:@is_current_rectifiable_source R h2 N (k+n) U hU xi T.
Variable F:X->Y.
Hypothesis hF:@is_locally_metric_lipschitz R XT YT U F.
Local Notation DT d:=(@current_test_space R h2 N U hU d).
Local Notation tX d psi:=(@current_test_value R h2 N U hU d psi).
Local Notation hTF:=(@current_rectifiable_simple_density_flat R h2 N (k+n)
  U hU K xi T hXi hT).
Local Notation SF phi:=(@map_slice_form_contraction R h2 N n k U hU F hF
  T hTF phi).
Local Notation AN:=(@current_form_comass R h2 n n).
Local Notation hAN:=(@current_form_comass_real_norm R h2 n n).
Local Notation Omega:=(map_slice_volume_form h2 n).
Local Notation c:=(@slice_rectifiable_top_coefficient R n).
Local Notation eta:=(@slice_rectifiable_contraction_field R h2 N n k xi F).
Local Notation I phi psi x:=(pairing (eta phi x) (tX k psi x)).
Local Notation P phi psi:=(is_measure_integral Hm
  (real_total_integrand (fun x=>I phi psi x))
  (@current_value R h2 N U hU k (SF phi) psi)%:E).
Local Notation Fn phi psi:=(@map_slice_functional R h2 N n k U hU F hF T
  hTF phi psi).

(** Source for [slice_rectifiable_contraction_closure]: the class of
    bounded Baire forms phi satisfying (1) at psi, Federer 4.3.8 (1),
    p. 444, is closed under pointwise limits on f(J u K) with a common
    bound, by 4.3.1, p. 436, and 2.4.9, p. 85.  Supporting lemma (the
    induction step of the supplied extension to Baire forms). *)
Lemma slice_rectifiable_contraction_closure (J:smooth_compact_set hNX U)
    (hJ:@is_flat_current_supported_in R h2 N (k+n) U hU J T) (psi:DT k)
    (phis:nat->Y->A) (phi:Y->A) (D:R):
  (forall j,is_map_slice_bounded_baire_form h2 (phis j))->
  is_map_slice_bounded_baire_form h2 phi->
  (forall j,P (phis j) psi)->
  (forall j x,smooth_compact_carrier J x\/smooth_compact_carrier K x->
    AN (phis j (F x))<=D)->
  (forall x,smooth_compact_carrier J x\/smooth_compact_carrier K x->
    forall eps:R,0<eps->exists M:nat,forall j,(M<=j)%N->
      AN (phis j (F x)-phi (F x))<eps)->
  P phi psi.
Proof.
move=>hPhis hPhi hInt hBound hConv.
have hm:=@hausdorff_measure_is_measure R
  (inner_metric_space (@euclidean_inner_productP R N)) (k+n).
have[B [hB0 hB]]:=hPhi.2.
have[_ hO]:=slice_rectifiable_top_comass h2 Omega.
have hValue chi:is_map_slice_bounded_baire_form h2 chi->
    @current_value R h2 N U hU k (SF chi) psi=Fn chi psi.
  move=>hChi.
  exact:(@map_slice_form_contraction_value R h2 N n k U hU F hF T hTF chi
    hChi psi).
have hKL:=@norm_open_local_lipschitz_compact R X Y NX NY hNX hNY U F
  (smooth_compact_carrier J) hU hF (smooth_compact_is_compact J)
  (smooth_compact_in_domain J).
have hLeast:=metric_lipschitz_constant_specification hKL.
have hFin:=@current_rectifiable_source_finite_mass R h2 N (k+n) U hU K xi T
  hXi hT.
have hRho j:=map_slice_bounded_baire_difference (hPhis j) hPhi.
have hBD j x:smooth_compact_carrier J x->
    AN (phis j (F x)-phi (F x))<=D+B.
  move=>hx;apply:(le_trans (real_seminorm_triangle hAN.1 _ _)).
  rewrite (real_seminorm_negate hAN.1).
  by apply:lerD;[exact:hBound j x (or_introl hx)|exact:hB].
have hLim:=@map_slice_functional_sequence_limit R h2 N n k U hU F hF J _
  hLeast T hJ hFin hTF (fun j y=>phis j y-phi y) (D+B) hRho hBD
  (fun x hx=>hConv x (or_introl hx)).
have hLeft:extended_order_limit
    (fun j=>(@current_value R h2 N U hU k (SF (phis j)) psi)%:E)
    (@current_value R h2 N U hU k (SF phi) psi)%:E.
  apply:slice_rectifiable_real_order_limit=>eps heps.
  have[M hM]:=hLim eps heps.
  exists M=>j hj.
  rewrite (hValue _ (hPhis j)) (hValue _ hPhi).
  rewrite -(@map_slice_functional_difference R h2 N n k U hU F hF T hTF
    (phis j) phi psi (hPhis j) hPhi).
  exact:hM j hj psi.
have[H [[bH hbH] [hH0 hHd]]]:=@slice_rectifiable_contraction_dominator R h2
  N n k U hU K xi hXi T hT F hF psi.
pose G x:=(`|D|+B)*H x.
have hG:is_measure_integral Hm (real_total_integrand G) ((`|D|+B)*bH)%:E.
  exact:real_total_integral_scale.
have hGs:is_measure_summable Hm (real_total_integrand G).
  by exists ((`|D|+B)*bH).
have hDB:0<=`|D|+B by have:=normr_ge0 D;lra.
have hIa a x:AN a<=`|D|+B->`|I (fun=>a) psi x|<=G x.
  move=>ha;apply:(le_trans (hHd a x)).
  by rewrite /G ler_wpM2r.
have hfG j x:`|I (phis j) psi x|<=G x.
  have[hx|hx]:=pselect (smooth_compact_carrier K x).
    apply:(hIa (phis j (F x)) x).
    have:=hBound j x (or_intror hx);have:=ler_norm D;lra.
  rewrite (@slice_rectifiable_contraction_outside R h2 N n k U K xi hXi F
    (phis j) x _ hx) normr0.
  exact:mulr_ge0.
have hgG x:`|I phi psi x|<=G x.
  by apply:(hIa (phi (F x)) x);have:=hB (F x);have:=normr_ge0 D;lra.
have hCvg x:extended_order_limit (fun j=>(I (phis j) psi x)%:E)
    (I phi psi x)%:E.
  have[hx|hx]:=pselect (smooth_compact_carrier K x);last first.
    apply:(@slice_rectifiable_real_order_limit R _ _ 0)=>eps heps.
    exists 0%N=>j _.
    rewrite !(@slice_rectifiable_contraction_outside R h2 N n k U K xi hXi
      F _ x _ hx).
    by rewrite subrr normr0 mul0r.
  apply:(@slice_rectifiable_real_order_limit R _ _
    (`|I (fun=>Omega) psi x|/AN Omega))=>eps heps.
  have[M hM]:=hConv x (or_intror hx) eps heps.
  exists M=>j hj.
  rewrite (@slice_rectifiable_contraction_scalar R h2 N n k xi F (phis j) x).
  rewrite (@slice_rectifiable_contraction_scalar R h2 N n k xi F phi x).
  rewrite -mulrBl.
  have hd:=hM j hj.
  set d:=phis j (F x)-phi (F x).
  have hcd:c (phis j (F x))-c (phi (F x))=c d.
    have->:d=(-1)*:phi (F x)+phis j (F x) by rewrite /d scaleN1r addrC.
    by rewrite slice_rectifiable_top_coefficient_linear mulN1r addrC.
  rewrite hcd normrM.
  have[hdc _]:=slice_rectifiable_top_comass h2 d.
  have->:`|c d|=AN d/AN Omega by rewrite hdc mulfK // gt_eqF.
  set q:=`|I (fun=>Omega) psi x|.
  have->:AN d/AN Omega*q=q/AN Omega*AN d by ring.
  apply:ler_wpM2l;last exact:ltW.
  by rewrite divr_ge0 ?normr_ge0 ?ltW.
have hMeas:=measurable_partial_lower_limit hm (fun j=>(hInt j).1)
  (@real_total_pointwise_lower_limit R X (fun j x=>I (phis j) psi x)
    (fun x=>I phi psi x) hCvg).
have[b [hgb _]]:=real_total_dominated_integral hm hMeas hG hgG.
have hRight:=real_pointwise_dominated_known_integral_limit hm hGs hInt hgb
  hfG hCvg.
by case:(extended_order_limit_unique hLeft hRight)=>->.
Qed.
End SliceRectifiableContractionClosure.
