(** MK2, Lemma 4.7. Apply the differential of the cutoff times
    displacement to a test plane, retaining all three error terms. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology lra ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerProductLaws InnerNorm InnerNormInequalities HilbertFormCompactness HomInner AdjointLaws
  InnerNearestUP FiniteCoordinates EuclideanHomOperator HomOperatorNorm HomSpaceTopology
  EuclideanEndomorphismAlgebra AlgebraPowers RealNormUP NormMetric NormDifferentialUP
  NormDifferentialLocal NormBoundedLinearTopology NormRegularity NormClassOneUP NormRegularityOperations
  CompactSupportFunctionUP TangentConeUP NormalConeUP.
From Federer1959 Require Import NearestPointNormal.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors AllardOrthogonalComplement
  AllardProjectorProductTrace AllardFiniteSecondFundamentalForm AllardFiniteTangentProjector
  AllardFiniteMeanCurvature.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightCurvatureSecondForm HeightTube HeightNearestClass HeightDisplacementSeries HeightShapePairing HeightShapeEigenbasis HeightShapePowerBound HeightShapeSeriesBound HeightTraceNormBound HeightTestDerivative HeightPointwiseAlgebra.
From Allard Require Import AllardProjectionDifferenceNorm.
From MK2 Require Import ShapeOperatorContraction NormalFrameShapeDerivative HeightCurvatureBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightTestVectorEstimate.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation P := (@euclidean_inner_product R n).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation bP := (@coordinate_basisP R n).
Local Notation N := (inner_norm hP).
Local Notation NX := (inner_norm_real_norm hP).
Local Notation NR := (fun x : R^o=>`|x|).
Local Notation hNR := (@scalar_absolute_value_norm R).
Local Notation E := (real_norm_metric_space NX).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation IP := (hom_inner hP hP bP).
Local Notation U := (@mk2_height_tube R n m).
Local Notation tau := (@allard_finite_tangent_projector R n m).
Local Notation nu := (@allard_finite_normal_projector R n m).
Local Notation npp := (@federer1959_nearest_point R n).
Local Notation alpha := (@mk2_height_normal_displacement R n).
Local Notation kappa := (@mk2_height_curvature_bound R n m).
Local Notation Tan M a := (norm_tangent_cone N M a).
Local Notation Nor M a := (inner_normal_cone N P M a).
Local Notation proj t := (is_orthogonal_projector hP bP m t).

Theorem mk2_4_7_height_test_vector_estimate (M G : set X) (phi : X -> R)
    (Dphi : X -> Hom X R^o) (A : R) :
  (m<=n)%N -> @mk2_4_1_height_setup R n m M -> open (G : set E) -> G `<=` U M ->
  0<A -> norm_class_all_orders NX hNR G phi ->
  compact (@real_function_support R E phi) -> @real_function_support R E phi `<=` G ->
  (forall x, G x -> `|phi x|<=1) ->
  (forall x, G x -> has_norm_differential N NR G phi x (Dphi x)) ->
  (forall x u, G x -> `|Dphi x u|<=A*N u) ->
  forall x, G x ->
    let a := npp M x in
    let v := alpha M x in
    let k := fine (kappa M) in
    exists (h : X) (Dg : H), @allard_is_finite_mean_curvature R n m M a h /\
      has_norm_differential N N G (fun y=>phi y^+2*:alpha M y) x Dg /\
      forall s : H, proj s ->
        phi x^+2*ON (s-tau M a)^+2 <= IP Dg s +
          `|phi x|*N v*ON (s-tau M a)*(2*A+n%:R*k) +
          phi x^+2*N h*N v + m%:R*k^+2*N v^+2/(1-k*N v).
Proof.
move=> hmn [hM hK] hOpen hGU hA hSmooth hSupp hSuppG hPhi hDphi hAb x hx a v k.
have hxU := hGU x hx.
have hNear := (federer1959_nearest_point_specification (mk2_height_tube_nearest hxU)).1.
have ha : M a := inner_nearest_member_law hNear.
have hv : Nor M a v := federer1959_nearest_point_normal hNear.
have [B hB] := @allard_2_5_1_local_second_fundamental_form R n m M a hM ha.
have [h [hH hTrace]] := @allard_2_5_2_finite_mean_curvature R n m M a B hM ha hB.
have [d [D [g [j [Da [hd [hD [hGT [hBound [hJ [hDa [hDA hSeries]]]]]]]]]]]] :=
  @mk2_4_5_normal_displacement_inverse_series R n m M x (conj hM hK) hxU.
pose L := hom_comp j g.
pose t := tau M a.
pose p := nu M a.
have hDaG : has_norm_differential N N G (alpha M) x Da.
  apply: (norm_differential_restrict hGU _ hDa).
  apply/(norm_domain_interior_neighbourhood NX G x).
  exact: open_nbhs_nbhs (conj hOpen hx).
have [Dg [hDg hPg]] := @mk2_height_test_vector_differential R n m G phi (alpha M) x
  (Dphi x) Da (hDphi x hx) hDaG.
exists h,Dg; split=> //; split=> // s hS.
have hT : proj t := @allard_finite_tangent_projector_rank R n m M 2%N a isT hM ha.
have hPr : is_orthogonal_projector hP bP (n-m) p :=
  orthogonal_projector_perp_is_orthogonal_projector hmn hT.
have hK0 := @mk2_height_curvature_nonnegative R n m M.
have hFin : kappa M \is a fin_num by rewrite (ge0_fin_numE hK0).
have hKE : kappa M = k%:E := esym (fineK hFin).
have hk0 : 0<=k := fine_ge0 hK0.
have hR0 : 0<=k*N v := mulr_ge0 hk0 (inner_norm_nonnegative hP v).
have hR1 : k*N v<1.
  have he := @mk2_height_tube_curvature_product R n m M x hK hxU.
  by move: he; rewrite hKE -EFinM lte_fin.
have hG : ON g<=k*N v by move: hBound; rewrite hKE -EFinM lee_fin.
have [hPair [hSym hGT']] := @mk2_height_shape_pairing R n m M a v B d D g hM ha hv hB hd hD.
have hRange u : t (g u)=g u := height_projector_fixed hM ha (hGT u).
have [e [l [he [hFrame hEig]]]] := @mk2_height_shape_tangent_eigenbasis R n m t g hT hRange hSym.
have hTail := @mk2_height_shape_trace_series_tail R n m s g L (k*N v) hR0 hR1
  (@mk2_height_shape_power_trace_bound R n m s t g e l (k*N v) hS hT hGT' he hFrame hEig hG) hSeries.
have hDiag i : t (e i)=e i.
  rewrite hFrame frame_projectorE (bigD1 i) //= he eqxx scale1r big1 ?addr0 //.
  by move=> j' /negPf hji; rewrite he eq_sym hji scale0r.
have hMean : IP g t = P h v.
  have hh := hTrace e he hFrame.
  rewrite {1}hFrame (frame_projector_hom_inner hP bP) hh (inner_suml hP).
  apply: eq_bigr=> i _; by rewrite hPair !hDiag.
have hFirst : `|IP g s|<=N h*N v+n%:R*k*N v*ON (s-t).
  have hE : IP g s = IP g t+IP g (s-t).
    rewrite (bilBr (inner_bilinear (hom_inner_productP hP hP bP))) addrC subrK //.
  rewrite hE; apply: le_trans (ler_normD _ _) _.
  apply: lerD; first by rewrite hMean; exact: inner_cauchy.
  apply: le_trans (mk2_height_trace_operator_bound g (s-t)) _.
  have h0 := hom_operator_norm_nonnegative hP hP bP (s-t).
  have hh := ler_wpM2r h0 (ler_wpM2l (ler0n R n) hG).
  rewrite -(mulrA (n%:R : R) k (N v)).
  exact: hh.
have hGap : ON (s-t)^+2<=IP p s.
  rewrite (inner_symmetric (hom_inner_productP hP hP bP)) (allard_8_9_2 hS hPr).
  have hHS := (hom_operator_norm_comparison hP hP bP (hom_comp s p)).1.
  have [_ hOpp _ _ _] := allard_8_9_3 hS hT.
  rewrite hOpp.
  pose C := hom_comp s p.
  change (is_true ((ON C)^+2 <= (hom_norm hP hP bP C)^+2)).
  have hC0 := hom_operator_norm_nonnegative hP hP bP C.
  have hH0 := inner_norm_nonnegative (hom_inner_productP hP hP bP) C.
  exact: (lerXn2r 2%N hC0 hH0 hHS).
have hTV : t v=0.
  apply: (inner_vectors_ext hP)=> w.
  have [_ [W [hW [hMem _]]]] := @allard_finite_tangent_projector_specification R n m M 2%N a isT hM ha.
  have htW : Tan M a (t w) by rewrite hW.
  have hZero := (@mk2_submanifold_normal_pairing R n m M a v hM ha).1 hv (t w) htW.
  change (P w (t v) = P w 0).
  rewrite -(orthogonal_projector_symmetric hT w v) (bil0r (inner_bilinear hP)).
  exact: hZero.
have hSV : s v=(s-t) v by rewrite (linB (hom_eval_linear v)) hTV subr0.
have hCut : `|2*phi x*Dphi x (s v)|<=2*A*`|phi x|*N v*ON (s-t).
  have h1 := hAb x (s v) hx.
  have h2 : N (s v)<=ON (s-t)*N v.
    rewrite hSV.
    exact: hom_operator_norm_bound.
  have h3 := le_trans h1 (ler_wpM2l (ltW hA) h2).
  rewrite !normrM (ger0_norm (ler0n R 2)).
  have hp0 := mulr_ge0 (ler0n R 2) (normr_ge0 (phi x)).
  have h4 := ler_wpM2l hp0 h3.
  have hCutScale : (2*`|phi x|)*(A*(ON (s-t)*N v)) = 2*A*`|phi x|*N v*ON (s-t) by ring.
  by rewrite -hCutScale.
have hDFormula : Da=p-L.
  by apply: hom_ext=> u; rewrite hDA (linB (hom_eval_linear u)) addrC.
have hBy : IP Dg s = 2*phi x*Dphi x (s v)+phi x^+2*(IP p s-IP L s).
  by rewrite (hPg s hS) hDFormula (bilBl (inner_bilinear (hom_inner_productP hP hP bP))).
exact: (@mk2_height_pointwise_algebra R (phi x) A k (N v) (ON (s-t)) (N h) (IP Dg s)
  (2*phi x*Dphi x (s v)) (IP L s) (IP g s) (IP p s) n m hk0
  (inner_norm_nonnegative hP v) (hom_operator_norm_nonnegative hP hP bP (s-t))
  (inner_norm_nonnegative hP h) hR1 (hPhi x hx) hGap hBy hCut hFirst hTail).
Qed.
End HeightTestVectorEstimate.
