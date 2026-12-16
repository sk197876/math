(** MK2, Remark 5.2. Combine the original slope, inverse projection,
    and Hessian formulas on the domain of the tangent graph. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets reals lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness RealNormUP FiniteCoordinates EuclideanHomOperator
  HomSpaceTopology NormDifferentialUP NormDifferentialLipschitzBound.
From Allard Require Import AllardOrthogonalProjectors.
From MK2 Require Import RegraphBaseAngle RegraphSlopeConstants RegraphSlopeEstimates
  RegraphSecondDerivative RegraphCurvatureEstimate.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section RegraphLocalBounds.
Variables (R : realType) (n m : nat).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation H := (Hom X X).
Local Notation J := (Hom Y X).
Local Notation N := (inner_norm hP).
Local Notation NY := (inner_norm hB).
Local Notation hNY := (inner_norm_real_norm hB).
Local Notation OJ := (@euclidean_operator_norm R m n).
Local Notation hOJ := (@euclidean_operator_norm_is_norm R m n).
Local Notation OYY := (@euclidean_operator_norm R m m).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation bP := (@coordinate_basisP R n).
Local Notation bB := (@coordinate_basisP R m).
Local Notation Id := (hom_of_linear (linear_id X)).
Local Notation proj := (is_orthogonal_projector hP bP m).

Theorem mk2_5_2_tangent_graph_slope (f : Y -> X) (D : Y -> J)
    (P Q : H) (p q : Hom X Y) (j k : J) (gamma : R) :
  proj P -> proj Q -> 0<=gamma<1 -> P = hom_comp j p -> Q = hom_comp k q ->
  cancel j p -> cancel f p -> (forall u, N (j u) = NY u) -> (forall u, N (k u) = NY u) ->
  (forall z, Q z = z <-> range (D 0) z) ->
  (forall x, has_norm_differential NY N setT f x (D x)) ->
  (forall u v, N ((f u-j u)-(f v-j v))<=gamma*NY (u-v)) ->
  forall x (I : Hom Y Y), cancel I (hom_comp q (D x)) ->
  let C := mk2_regraph_slope_bound gamma in
  let L := hom_comp (Id-Q) (hom_comp (D x) (hom_comp I q)) in
  [ /\ OYY I<=Num.sqrt (1+gamma^+2)/(1-gamma^+2),
    OJ (hom_comp (D x) I-k)<=C & ON L<=C ].
Proof.
move=> hP0 hQ0 /andP [hGamma hSmall] hPj hQk hjp hfp hJ hK hIm hD hLip x I hI C L.
have hd z := @mk2_5_2_original_graph_derivative_bound R n m f p j (D z) z gamma
  hGamma hfp (hD z) hLip.
have hGap := @mk2_5_2_original_graph_angle R n m Q P p j (D 0) gamma
  hQ0 hP0 hGamma hPj hjp (hd 0).1 hJ hIm (hd 0).2.
pose F := D x-j.
have hSum : j+F = D x by rewrite /F addrC subrK.
have hJFix u : P (j u) = j u by rewrite hPj hom_compE hjp.
have hFNormal u : P (F u) = 0.
  rewrite hPj hom_compE /F (linB (hom_eval_linear _)) (linB (hom_linear p)) (hd x).1 hjp.
  by rewrite subrr (lin0 (hom_linear j)).
have hFB u : N (F u)<=gamma*NY u.
  have he := @hom_operator_norm_bound R Y X _ _ hB hP m _ bB F u.
  exact: le_trans he (ler_wpM2r (inner_norm_nonnegative hB u) (hd x).2).
have [hInv hSlope hL] := @mk2_5_2_regraph_slope_estimates R n m Q P j k F q I gamma
  hQ0 hP0 hGamma hSmall hGap hJFix hJ hFNormal hFB hQk hK (ltac:(by rewrite hSum)).
by rewrite hSum in hSlope hL; split.
Qed.

Theorem mk2_5_2_tangent_graph_curvature (V : set Y) (G : Y -> Y)
    (D : Y -> J) (DG : Y -> Hom Y Y) (K : Y -> Hom Y J)
    (Q : H) (q : Hom X Y) (j : J) (gamma s : R) :
  proj Q -> Q = hom_comp j q -> 0<=gamma<1 -> 0<s ->
  (forall y, V y -> cancel (hom_comp q (D (G y))) (DG y) /\
    cancel (DG y) (hom_comp q (D (G y)))) ->
  (forall y, V y -> has_norm_differential NY NY V G y (DG y)) ->
  (forall x, has_norm_differential NY OJ setT D x (K x)) ->
  (forall u v, OJ (D u-D v)<=s^-1*NY (u-v)) ->
  let C := mk2_regraph_slope_bound gamma in
  let L y := hom_comp (Id-Q) (hom_comp (D (G y)) (hom_comp (DG y) q)) in
  (forall y, V y -> OYY (DG y)<=Num.sqrt (1+gamma^+2)/(1-gamma^+2) /\ ON (L y)<=C) ->
  forall y, V y -> exists B : Hom Y J,
    has_norm_differential NY OJ V (fun z=>hom_comp (D (G z)) (DG z)) y B /\
    (forall u v, B v u = (Id-Q-L y) (K (G y) (DG y v) (DG y u))) /\
    (forall u v, N (B v u)<=((1+C)*(1+gamma^+2)/(s*(1-gamma^+2)^+2))*(NY u*NY v)) /\
    ((forall a, Q (D (G y) a) = D (G y) a) ->
      L y = 0 /\ forall u v, N (B v u)<=((1+gamma^+2)/(s*(1-gamma^+2)^+2))*(NY u*NY v)).
Proof.
move=> hQ hQj /andP [hGamma hSmall] hs hInv hDG hK hLip C L hNorm y hy.
have [B [hB' hBval]] := @mk2_5_2_regraph_second_differential R n m setT V G D DG q y (K (G y))
  hy (fun _ _=>Logic.I) hInv (hDG y hy) (hK (G y)).
have [hN hZ] := @mk2_5_2_regraph_normal_correction R n m Q q j (D (G y)) (DG y)
  hQj (hInv y hy).2.
have hEq u v : B v u = (Id-Q-L y) (K (G y) (DG y v) (DG y u)).
  by rewrite hBval hN.
have hBound a b : N (K (G y) a b)<=s^-1*(NY a*NY b).
  have ha := @norm_differential_global_lipschitz_bound R Y J NY OJ hNY hOJ D (G y) (K (G y)) s^-1
    (hK (G y)) hLip a.
  have hb := @hom_operator_norm_bound R Y X _ _ hB hP m _ bB (K (G y) a) b.
  rewrite mulrA; exact: le_trans hb (ler_wpM2r (inner_norm_nonnegative hB b) ha).
have hC : 0<=C.
  have h0 : 0<=ON (L y) := hom_operator_norm_nonnegative hP hP bP (L y).
  exact: le_trans h0 (hNorm y hy).2.
exists B; split=> //; split=> //; split.
- move=> u v; rewrite hEq [NY u*NY v]mulrC.
  exact: (@mk2_5_2_regraph_curvature_bound R n m Q (L y) (DG y) (K (G y)) gamma s C
    hQ hGamma hSmall hs hC (hNorm y hy).2 (hNorm y hy).1 hBound v u).
- move=> h; have h0 := hZ h; split; first exact h0.
  have hL0 : ON (L y)<=0.
    by rewrite /L h0 (real_seminorm_zero (@euclidean_operator_norm_is_norm R n n).1).
  move=> u v; rewrite hEq [NY u*NY v]mulrC.
  have hB0 := @mk2_5_2_regraph_curvature_bound R n m Q (L y) (DG y) (K (G y)) gamma s 0
    hQ hGamma hSmall hs (lexx 0) hL0 (hNorm y hy).1 hBound v u.
  by rewrite addr0 mul1r in hB0.
Qed.
End RegraphLocalBounds.
