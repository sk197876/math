(** Federer (1969), 5.2.6, p. 541. The common
    pointwise bounds on two successive coordinate
    derivatives supply a common Hölder constant and
    an L² bound for the applications of 5.2.2. *)
From mathcomp Require Import all_boot all_order all_algebra reals boolp classical_sets topology ring.
From Federer Require Import Hom GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  EuclideanStiefelInnerSplitting InnerNorm InnerMetric ScalarInnerProduct HilbertFormCompactness
  HomInner HomInnerCoordinates RealNormUP NormDifferentialUP NormRegularity RealPower
  RealMetricBackground MetricClosedBalls HolderConstant EllipticScalarGradient
  EllipticScalarFamilyModulus EllipticFamilyLocalLipschitz.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section ScalarWordModuli.
Variables (R : realType) (m : nat).
Local Notation X := (R_n R m).
Local Notation H := (Hom X R^o).
Local Notation hX := (@euclidean_inner_productP R m).
Local Notation hS := (scalar_inner_productP R).
Local Notation hH := (@elliptic_scalar_gradient_productP R m).
Local Notation NH := (inner_norm hH).
Local Notation NX := (inner_norm hX).
Local Notation NS := (fun a : R^o => `|a|).
Local Notation GX := (inner_norm_real_norm hX).
Local Notation GS := (@scalar_absolute_value_norm R).
Local Notation T := (inner_metric_space hX).
Local Notation e := (@coordinate_basis R m).

(** Source for [elliptic_scalar_gradient_coordinates_bound]:
    the coordinate expression for a scalar first
    differential via 1.7.9, p. 35, gives a bound from
    the higher coordinate estimates of Federer 5.2.6,
    p. 541. *)
Lemma elliptic_scalar_gradient_coordinates_bound (G : H) (B : R) :
  0 <= B -> (forall i, `|G (e i)| <= B) ->
  NH G <= Num.sqrt (m%:R : R)*B.
Proof.
move=> hB hG.
have hR : 0 <= Num.sqrt (m%:R : R)*B := mulr_ge0 (sqrtr_ge0 _) hB.
rewrite -(ler_sqr (inner_norm_nonnegative hH G) hR) exprMn (sqr_sqrtr (ler0n R m)).
rewrite inner_norm_sqr /elliptic_scalar_gradient_product.
rewrite (@hom_inner_orthonormal_sum R X R^o _ _ hX hS
  m e (@coordinate_basisP R m) m e (@coordinate_basisP R m)
  (@euclidean_coordinate_orthonormal_family R m)).
have hSum : (\sum_(i < m) G (e i)*G (e i)) <=
    \sum_(i < m) B^+2.
  apply: ler_sum=> i _.
  have hAbs : `|G (e i)|^+2 = (G (e i))^+2.
    by rewrite -normrX (ger0_norm (sqr_ge0 _)).
  rewrite -expr2 -hAbs (ler_sqr (normr_ge0 _) hB).
  exact (hG i).
have hC : (\sum_(i < m) B^+2) = (m%:R : R)*B^+2.
  by rewrite sumr_const card_ord -(@mulr_natl R (B^+2) m).
by rewrite hC in hSum.
Qed.

Variables (U : set X) (f : X -> R^o) (p : 'I_m -> X -> R^o).
Local Notation grad u := (elliptic_scalar_gradient U u).
Variable b : T.
Variable r : R.
Local Notation K := (metric_closed_ball b r).

(** Source for [elliptic_scalar_word_modulus]:
    the common constants for the first derivatives
    in the use of 5.2.2 in Federer 5.2.6, p. 541.
    The scalar coordinate estimates on the ball
    give a Lipschitz constant for the matrix field. *)
Theorem elliptic_scalar_word_modulus (B C : R) :
  K `<=` [set x : T | U x] ->
  0 <= B -> 0 <= C ->
  (forall i, norm_class GX GS U (p i) 1%N) ->
  (forall x, K x -> forall i, grad f x (e i) = p i x) ->
  (forall x, K x -> forall i, `|p i x| <= B) ->
  (forall x, K x -> forall i j, `|grad (p i) x (e j)| <= C) ->
  (forall x, K x -> NH (grad f x) <= Num.sqrt (m%:R : R)*B) /\
  @is_holder_bound R T (inner_metric_space hH) K (grad f) 1
    (Num.sqrt (m%:R : R)*(Num.sqrt (m%:R : R)*C)).
Proof.
move=> hKU hB hC hClass hValues hBound hNext.
split.
- move=> x hx; apply: (@elliptic_scalar_gradient_coordinates_bound (grad f x) B hB)=> i.
  rewrite (hValues x hx i); exact (hBound x hx i).
- have hM0 := sqrtr_ge0 (m%:R : R).
  have hM := mulr_ge0 hM0 hC.
  split; first exact: mulr_ge0 hM0 hM.
  move=> x y hx hy.
  rewrite (@real_power_one_exponent R (mdist x y) (mdist_ge0 x y)).
  rewrite [mdist (grad f x : inner_metric_space hH) _]inner_metric_distanceE.
  have hMC : 0 <= Num.sqrt (m%:R : R)*C*mdist x y := mulr_ge0 hM (mdist_ge0 x y).
  have hScale : (Num.sqrt (m%:R : R)*(Num.sqrt (m%:R : R)*C))*mdist x y =
      Num.sqrt (m%:R : R)*((Num.sqrt (m%:R : R)*C)*mdist x y) by ring.
  rewrite hScale.
  apply: (@elliptic_scalar_gradient_coordinates_bound (grad f x-grad f y) _ hMC)=> i.
  rewrite -[(- grad f y)%R]scaleN1r hom_addE hom_scaleE scaleN1r
    (hValues x hx i) (hValues y hy i).
  pose F (_ : nat) (z : T) := (p i z : inner_metric_space hS).
  pose D (_ : nat) := grad (p i).
  have hDifferential n z (hz : U z) : has_norm_differential NX (inner_norm hS) U (F n) z (D n z).
    have hNorm : inner_norm hS = NS.
      apply: funext=> v; exact: scalar_inner_normE.
    rewrite hNorm.
    exact: (@elliptic_scalar_family_actual_differential R m U
      (fun _ => p i) (fun _ => hClass i) n z hz).
  have hField n z v (hz : K z) : inner_norm hS (D n z v) <= (Num.sqrt (m%:R : R)*C)*NX v.
    rewrite scalar_inner_normE.
    have hApply := @elliptic_scalar_gradient_apply_bound R m (D n z) v.
    have hGrad := @elliptic_scalar_gradient_coordinates_bound (D n z) C hC (hNext z hz i).
    exact (le_trans hApply (ler_wpM2r (inner_norm_nonnegative hX v) hGrad)).
  have hLip := @elliptic_family_ball_lipschitz R X R^o _ _ hX hS U F D hDifferential
    b r (Num.sqrt (m%:R : R)*C) hKU hM hField 0%N x y hx hy.
  by rewrite inner_metric_distanceE scalar_inner_normE in hLip.
Qed.
End ScalarWordModuli.
