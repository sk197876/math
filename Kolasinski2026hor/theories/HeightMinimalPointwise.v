(** MK2, Corollary 4.8. The mean-curvature term vanishes and
    the radius hypothesis bounds the geometric tail by twice its numerator. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal ereal topology lra ring.
From Federer Require Import TensorUP Hom GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm HilbertFormCompactness RealNormUP NormMetric
  InnerNearestUP FiniteCoordinates EuclideanHomOperator HomInner NormDifferentialUP
  NormDifferentialDirectional NormRegularity NormClassOneUP CompactSupportFunctionUP.
From Allard Require Import AllardOrthogonalProjectors AllardFiniteTangentProjector
  AllardFiniteMeanCurvature.
From Federer1959 Require Import NearestPointContinuity.
From MK2 Require Import HeightNearestClass HeightTube HeightTestVectorEstimate.
From MK2 Require Import HeightCurvatureBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightMinimalPointwise.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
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
Local Notation npp := (@federer1959_nearest_point R n).
Local Notation alpha := (@mk2_height_normal_displacement R n).
Local Notation kappa := (@mk2_height_curvature_bound R n m).

Lemma mk2_height_minimal_pointwise (M G : set X) (phi : X -> R)
    (Dphi : X -> Hom X R^o) (Dg : X -> H) (A : R) :
  (m<=n)%N -> @mk2_4_1_height_setup R n m M -> open (G : set E) -> G `<=` U M ->
  0<A -> norm_class_all_orders NX hNR G phi ->
  compact (@real_function_support R E phi) -> @real_function_support R E phi `<=` G ->
  (forall x, G x -> `|phi x|<=1) ->
  (forall x, G x -> has_norm_differential N NR G phi x (Dphi x)) ->
  (forall x u, G x -> `|Dphi x u|<=A*N u) ->
  (forall x, G x -> @allard_is_finite_mean_curvature R n m M (npp M x) 0) ->
  (forall x, G x -> fine (kappa M)*N (alpha M x)<=1/2) ->
  is_norm_class_one_field N N G (fun x=>phi x^+2*:alpha M x) Dg ->
  forall x, G x -> forall s : H, is_orthogonal_projector hP bP m s ->
    let t := `|phi x|*ON (s-tau M (npp M x)) in
    let d := N (alpha M x) in
    let k := fine (kappa M) in
    is_true (t^+2 <= IP (Dg x) s+(2*A+n%:R*k)*(t*d)+(2 * m%:R*k^+2)*d^+2).
Proof.
move=> hmn hM hOpen hGU hA hSmooth hSupp hComp hBound hDphi hAb hFlat hHalf hClass x hx s hS t d k.
have [h [L [hH [hD hI]]]] := @mk2_4_7_height_test_vector_estimate R n m M G phi Dphi A
  hmn hM hOpen hGU hA hSmooth hSupp hComp hBound hDphi hAb x hx.
have hNear := (federer1959_nearest_point_specification (mk2_height_tube_nearest (hGU x hx))).1.
have h0 := @allard_finite_mean_curvature_unique R n m M (npp M x) h 0 hM.1
  (inner_nearest_member_law hNear) hH (hFlat x hx).
have hL := @norm_differential_unique R X X N N NX NX G (fun y=>phi y^+2*:alpha M y) x
  L (Dg x) hD (norm_class_one_differential hClass hx).
have hPoint := hI s hS.
rewrite hL h0 inner_norm0 mulr0 mul0r addr0 in hPoint.
pose c := m%:R*k^+2*d^+2.
have hc : 0<=c := mulr_ge0 (mulr_ge0 (ler0n R m) (sqr_ge0 k)) (sqr_ge0 d).
have hHD : k*d<=1/2 := hHalf x hx.
have hDen : 0<1-k*d by rewrite subr_gt0; lra.
have hTail : c/(1-k*d)<=2*c.
  rewrite ler_pdivrMr //.
  have he : 1<=2*(1-k*d) by lra.
  have hSide := ler_wpM2r hc he.
  by rewrite mul1r mulrAC in hSide.
have hT : t^+2 = phi x^+2*ON (s-tau M (npp M x))^+2.
  by rewrite /t exprMn -normrX (ger0_norm (sqr_ge0 (phi x))).
rewrite hT.
apply: le_trans hPoint _.
change (is_true (IP (Dg x) s+`|phi x|*d*ON (s-tau M (npp M x))*(2*A+n%:R*k)+c/(1-k*d)
  <= IP (Dg x) s+(2*A+n%:R*k)*(t*d)+(2 * m%:R*k^+2)*d^+2)).
rewrite /t /c in hTail *.
nra.
Qed.
End HeightMinimalPointwise.
