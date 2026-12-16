(** MK2, Lemma 4.7. Sum the scalar contractions of the
    positive powers starting at the second power. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals topology lra ring.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerProductLaws FiniteCoordinates EuclideanHomOperator HomSpaceTopology
  EuclideanEndomorphismAlgebra AlgebraPowers RealNormUP NormMetric NormDifferentialUP
  NormBoundedLinearTopology NormSequenceConvergence NormGeometricIncrementLimit HomInner.
From MK2 Require Import HeightTraceNormBound.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section HeightShapeSeriesBound.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation bP := (@coordinate_basisP R n).
Local Notation IP := (hom_inner hP hP bP).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation hON := (@euclidean_operator_norm_is_norm R n n).
Local Notation O := (real_norm_metric_space hON).
Local Notation NR := (fun x : R^o=>`|x|).
Local Notation hNR := (@scalar_absolute_value_norm R).
Local Notation K := (real_norm_metric_space hNR).
Local Notation Pow := (@algebra_power R (@euclidean_endomorphism_algebra R n)).

Lemma mk2_height_shape_trace_series_tail (s g L : H) (rho : R) :
  0<=rho -> rho<1 ->
  (forall j, `|IP (Pow g j.+1) s|<=m%:R*rho^+j.+1) ->
  (fun k : nat=>(\sum_(i<k) Pow g i.+1 : O)) @ \oo --> (L : O) ->
  `|IP L s-IP g s| <= m%:R*rho^+2/(1-rho).
Proof.
move=> hR0 hR1 hBound hCvg.
have hd : 0<1-rho by rewrite subr_gt0.
have hd0 : 1-rho != 0 := lt0r_neq0 hd.
pose p k := \sum_(i<k) Pow g i.+1.
have hLinear : linear (fun A : H=>(IP A s : R^o)).
  move=> c A B; rewrite (bilDl (inner_bilinear (hom_inner_productP hP hP bP)))
    (bilZl (inner_bilinear (hom_inner_productP hP hP bP))).
  by [].
pose J := @HomMap R H R^o (fun A=>IP A s) (introT (asboolP _) hLinear).
have hJ : norm_bounded_linear ON NR J.
  exists (n%:R*ON s); split.
  - rewrite mulr_ge0 ?ler0n //; exact: hom_operator_norm_nonnegative.
  - move=> A; rewrite (mulrAC (n%:R : R)); exact: mk2_height_trace_operator_bound.
have hJC := @norm_bounded_linear_continuous R H R^o ON NR hON hNR J hJ.
have hJCvg : (fun k=>(J (p k) : K)) @ \oo --> (J L : K).
  move=> V hV; exact: hCvg _ (hJC L V hV).
pose t k := m%:R*rho^+k.+1/(1-rho).
have ht k : 0<=t k := divr_ge0 (mulr_ge0 (ler0n R m) (exprn_ge0 _ hR0)) (ltW hd).
have hInc k : `|J (p k.+1)-J (p k)|<=t k-t k.+1.
  have hp : p k.+1 = p k+Pow g k.+1 by rewrite /p big_ord_recr.
  have hSub : (J (p k.+1) : R)-J (p k)=J (Pow g k.+1).
    rewrite hp (linD (hom_linear J)).
    change ((J (p k) : R)+J (Pow g k.+1)-J (p k)=J (Pow g k.+1)).
    by rewrite (addrC (J (p k) : R)) addrK.
  rewrite hSub.
  have he : t k-t k.+1 = m%:R*rho^+k.+1.
    rewrite /t -mulrBl [rho^+k.+2]exprS.
    have he : m%:R*rho^+k.+1-m%:R*(rho*rho^+k.+1) =
        (m%:R*rho^+k.+1)*(1-rho) by ring.
    rewrite he mulfK //.
  rewrite he; exact: hBound.
have hFinite k (hk : (1<=k)%N) : `|J (p k)-J g|<=t 1%N.
  have h := @norm_increment_tail_bound R R^o NR hNR (fun k=>J (p k)) t ht hInc 1%N k hk.
  have hP1 : p 1%N=g by rewrite /p big_ord1 algebra_power1.
  by rewrite hP1 in h.
change (is_true (`|J L-J g|<=t 1%N)).
case: (lerP `|J L-J g| (t 1%N))=> // hNot.
pose eps := `|J L-J g| - t 1%N.
have heps : 0<eps by rewrite /eps subr_gt0.
have [k hk] := (@norm_sequence_convergence_epsilon R R^o NR hNR (fun k=>J (p k)) (J L)).1 hJCvg eps heps.
pose q := k.+1.
have hNear := hk q (leqnSn k).
change (is_true (`|J (p q)-J L|<eps)) in hNear.
have hEq : `|J (p q)-J L| = `|J L-J (p q)| by rewrite -[J L-J (p q)]opprB normrN.
rewrite hEq in hNear.
have hF := hFinite q (leq0n k).
have hTr := ler_normD (J L-J (p q)) (J (p q)-J g).
rewrite addrA subrK in hTr.
rewrite /eps in hNear.
lra.
Qed.
End HeightShapeSeriesBound.
