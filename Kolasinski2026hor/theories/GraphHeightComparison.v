(** MK2, Lemma 5.4. Compare the vertical graph height with
    distance to the graph and bound the horizontal displacement. *)
From mathcomp Require Import all_boot all_order all_algebra classical_sets
  reals lra ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerNorm InnerNormInequalities HilbertFormCompactness RealNormUP
  FiniteCoordinates EuclideanHomOperator HomSpaceTopology NormDifferentialUP
  OrthogonalMaps AdjointUP AdjointCriteria InnerNearestUP NormDifferentialLinear
  NormDifferentialSubtraction NormDifferentialArithmetic NormDifferentialLocalMaximum
  NormDifferentialBilinearProduct NormBilinearDifferentialAlgebra NormOpenDomainLaws.
From MK2 Require Import RegraphBaseAngle GraphHeightScalars.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section GraphHeightComparison.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation J := (Hom Y X).
Local Notation P := (@euclidean_inner_product R n).
Local Notation B := (@euclidean_inner_product R m).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation hB := (@euclidean_inner_productP R m).
Local Notation N := (inner_norm hP).
Local Notation NY := (inner_norm hB).
Local Notation OJ := (@euclidean_operator_norm R m n).

Theorem mk2_5_4_height_comparison (f : Y -> X) (p : Hom X Y) (j : J)
    (gamma : R) (a b c : X) :
  is_orthogonal_map B P (hom_as_linear j) -> is_adjoint B P (hom_as_linear j) (hom_as_linear p) ->
  cancel f p -> 0<gamma -> (forall u v, N ((f u-j u)-(f v-j v))<=gamma*NY (u-v)) ->
  let M := f @` setT in
  M b -> is_inner_nearest hP a M c -> p (a-b) = 0 ->
  (a!=c -> exists D : J, has_norm_differential NY N setT f (p c) D) ->
  let W := Num.sqrt (1+gamma^+2) in
  [ /\ N (a-c)<=N (a-b), N (a-b)<=W*N (a-c), N (b-c)<=gamma*N (a-c),
    gamma*N (a-c)<=gamma*W*N (a-c) & NY (p (a-c))<=gamma*W^-1*N (a-c) ].
Proof.
move=> hj hAdj hSection hGamma hLip M hb hc hVertical hDiff W.
have hjp : cancel j p := (orthogonal_iff_adjoint_left_inverse hB hAdj).1 hj.
have hFeet x : M x -> f (p x) = x.
  by move=> [u _ <-]; rewrite hSection.
have hp : p a = p b.
  by apply/eqP; rewrite -subr_eq0 -(linB (hom_linear p)) hVertical.
have hB' : b=f (p a) by rewrite hp hFeet.
have hC' : c=f (p c) := esym (hFeet c (inner_nearest_member_law hc)).
have hNear := inner_nearest_minimal_law hc hb.
have hG : 0<=gamma := ltW hGamma.
have hW0 : 0<=W := sqrtr_ge0 _.
have hWS : W^+2 = 1+gamma^+2 by rewrite /W sqr_sqrtr ?addr_ge0 ?ler01 ?sqr_ge0.
have hW1 : 1<=W.
  rewrite -(@ler_pXn2r R 2%N isT 1 W ler01 hW0) expr1n hWS lerDl.
  exact: sqr_ge0.
have hLast : gamma*N (a-c)<=gamma*W*N (a-c).
  have h := ler_wpM2r (inner_norm_nonnegative hP (a-c)) hW1.
  rewrite mul1r in h.
  by move: (ler_wpM2l hG h); rewrite mulrA.
case: (eqVneq a c)=> [he|hne].
- have hAB : b=c by rewrite hB' he -hC'.
  by rewrite he hAB !subrr (lin0 (hom_linear p)) !inner_norm0 !mulr0; constructor.
pose u := p (a-c).
pose v := (a-c)-j u.
have hPyth x : N x ^+2 = NY (p x)^+2+N (x-j (p x))^+2.
  pose y := x-j (p x).
  have hpY : p y = 0 by rewrite /y (linB (hom_linear p)) hjp subrr.
  have hy : P (j (p x)) y = 0.
    rewrite -(hAdj (p x) y); change (B (p x) (p y)=0).
    by rewrite hpY (bil0r (inner_bilinear hB)).
  have hDec : x = j (p x)+y by rewrite /y addrC subrK.
  have hJ : P (j (p x)) (j (p x)) = B (p x) (p x) := hj (p x) (p x).
  have hSum := congr1 (fun t=>N t ^+2) hDec.
  rewrite hSum -/y !inner_norm_sqr.
  rewrite (bilDl (inner_bilinear hP) (j (p x)) y (j (p x)+y)).
  rewrite (bilDr (inner_bilinear hP) (j (p x)) (j (p x)) y)
    (bilDr (inner_bilinear hP) y (j (p x)) y).
  by rewrite (inner_symmetric hP y (j (p x))) !hy addr0 add0r hJ.
have hSquare : N (a-c)^+2=NY u^+2+N v^+2 := hPyth (a-c).
have [D hD] := hDiff hne.
have [hPD hOp] := @mk2_5_2_original_graph_derivative_bound R n m f p j D (p c) gamma
  hG hSection hD hLip.
have hZero z : P (a-c) (D z)=0.
  pose GN := inner_norm_real_norm hP.
  pose GY := inner_norm_real_norm hB.
  pose NR := fun t : R^o=>`|t|.
  pose GR := @scalar_absolute_value_norm R.
  have hConst := @norm_differential_constant R Y X NY N GY GN setT (p c) a
    (norm_full_domain_interior NY (p c)).
  have hResidual := norm_differential_subtract GY GN hConst hD.
  have hBound x y : NR (P x y)<=1*(N x*N y) by rewrite mul1r; exact: inner_cauchy hP x y.
  have hSqr := @norm_differential_bilinear_product R Y X X R^o NY N N NR GY GN GN GR
    P (inner_bilinear hP) 1 setT (fun x=>a-f x) (fun x=>a-f x) (p c) (0-D) (0-D)
    ler01 hBound hResidual hResidual.
  have hNeg := @norm_differential_scale R Y R^o NY NR GY GR setT _ (p c) _ (-1) hSqr.
  have hMax : exists r : R, 0<r /\ forall w, NY w<r ->
      (-1)*P (a-f (p c+w)) (a-f (p c+w))<=(-1)*P (a-f (p c)) (a-f (p c)).
    exists 1; split; first exact: ltr01.
    move=> w _.
    have hF : M (f (p c+w)) by exists (p c+w).
    have he := inner_nearest_minimal_law hc hF.
    have hh := lerXn2r 2%N (inner_norm_nonnegative hP _) (inner_norm_nonnegative hP _) he.
    rewrite -hC' !mulN1r lerN2 -!(inner_norm_sqr hP).
    exact hh.
  have h := @norm_differential_local_maximum_zero R Y NY GY setT _ (p c) _ hNeg hMax z.
  rewrite hom_scaleE in h.
  change ((-1)*((P ((0-D) z) (a-f (p c)))+P (a-f (p c)) ((0-D) z))=0) in h.
  rewrite -hC' (linB (hom_eval_linear _)) hom_zeroE sub0r -[(-D z)]scaleN1r
    (bilZl (inner_bilinear hP)) (bilZr (inner_bilinear hP))
    (inner_symmetric hP (D z) (a-c)) in h.
  change ((-1)*((-1)*P (a-c) (D z)+(-1)*P (a-c) (D z))=0) in h.
  lra.
pose L := D-j.
have hLin : N (L u)<=gamma*NY u.
  have hbL : N (L u)<=OJ L*NY u :=
    @hom_operator_norm_bound R Y X _ _ hB hP m _ (@coordinate_basisP R m) L u.
  have hL : OJ L<=gamma := hOp.
  exact: le_trans hbL (ler_wpM2r (inner_norm_nonnegative hB u) hL).
have hVp : p v = 0 by rewrite /v (linB (hom_linear p)) hjp -/u subrr.
have hPair : NY u^+2 = -P v (L u).
  have hAC : a-c=j u+v by rewrite /v [RHS]addrC subrK.
  have hDU : D u=j u+L u by rewrite /L (linB (hom_eval_linear _)) addrC subrK.
  have hJV : P v (j u)=0.
    rewrite (inner_symmetric hP) -(hAdj u v); change (B u (p v)=0).
    by rewrite hVp (bil0r (inner_bilinear hB)).
  have hJDU : P (j u) (D u)=B u u.
    rewrite -(hAdj u (D u)); change (B u (p (D u))=B u u).
    by rewrite hPD.
  have h := hZero u.
  rewrite hAC (bilDl (inner_bilinear hP)) hJDU {1}hDU (bilDr (inner_bilinear hP)) hJV add0r in h.
  rewrite inner_norm_sqr; lra.
have hSmall : NY u<=gamma*N v.
  case: (eqVneq (NY u) 0)=> [->|hu]; first exact: mulr_ge0 hG (inner_norm_nonnegative hP _).
  have ht := le_trans (inner_cauchy hP v (L u)) (ler_wpM2l (inner_norm_nonnegative hP v) hLin).
  have hS : NY u^+2<=N v*(gamma*NY u).
    apply: le_trans _ ht.
    rewrite hPair; by move: (ler_norm (-P v (L u))); rewrite normrN.
  have hu0 : 0<NY u by rewrite lt_neqAle inner_norm_nonnegative andbT eq_sym.
  by move: hS; rewrite [N v*_]mulrA [N v*gamma]mulrC expr2 ler_pM2r.
have [hU hWorld hCauchy] := @mk2_5_4_split_height_scalars R (NY u) (N v) (N (a-c)) gamma
  (inner_norm_nonnegative hB _) (inner_norm_nonnegative hP _) (inner_norm_nonnegative hP _) hG hSquare hSmall.
have hBase : p a-p c=u by rewrite /u (linB (hom_linear p)).
pose w := (b-c)-j u.
have hWlip : N w<=gamma*NY u.
  have he := hLip (p a) (p c).
  rewrite hBase in he.
  have hE : (f (p a)-j (p a))-(f (p c)-j (p c))=w.
    rewrite -hB' -hC' /w -hBase (linB (hom_linear j)) !opprB.
    by rewrite [j (p c)-c]addrC addrACA [j (p c)-j (p a)]addrC.
  by rewrite hE in he.
have hBC : N (b-c)<=W*NY u.
  rewrite -(@ler_pXn2r R 2%N isT (N (b-c)) (W*NY u) (inner_norm_nonnegative hP _)
    (mulr_ge0 hW0 (inner_norm_nonnegative hB _))) hPyth (linB (hom_linear p)) -hp hBase -/w.
  have ht := lerXn2r 2%N (inner_norm_nonnegative hP w) (mulr_ge0 hG (inner_norm_nonnegative hB u)) hWlip.
  rewrite exprMn in ht.
  rewrite exprMn hWS mulrDl mul1r.
  exact: lerD (lexx _) ht.
have hAB : N (a-b)<=W*N (a-c).
  have he : a-b=v-w by rewrite /v /w opprB addrA subrK opprB addrA subrK.
  rewrite he.
  have ht := inner_norm_triangle hP v (-w).
  rewrite inner_normN in ht.
  exact: le_trans ht (le_trans (lerD (lexx _) hWlip) hCauchy).
by split=> //; exact: le_trans hBC hWorld.
Qed.
End GraphHeightComparison.
