(** MK2, Lemma 4.7, the estimate on the contraction of the
    positive powers of the shape operator with a test projector. *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerProductLaws InnerNorm InnerNormInequalities FiniteCoordinates
  EuclideanHomOperator HomSpaceTopology EuclideanEndomorphismAlgebra AlgebraPowers
  OrthonormalFamilies HomInner.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors.
From Allard Require Import AllardProjectionGapDecomposition.
From MK2 Require Import HeightShapeEigenbasis.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section HeightShapePowerBound.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation H := (Hom X X).
Local Notation hP := (@euclidean_inner_productP R n).
Local Notation P := (@euclidean_inner_product R n).
Local Notation bP := (@coordinate_basisP R n).
Local Notation IP := (hom_inner hP hP bP).
Local Notation N := (inner_norm hP).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation Pow := (@algebra_power R (@euclidean_endomorphism_algebra R n)).
Local Notation proj t := (is_orthogonal_projector hP bP m t).

Lemma mk2_height_shape_power_trace_bound (s t g : H)
    (e : 'I_m -> X) (l : 'I_m -> R) (rho : R) :
  proj s -> proj t -> (forall x, g (t x)=g x) ->
  orthonormal_family P e -> t=frame_projector hP e ->
  (forall i, g (e i)=l i*:e i) -> ON g<=rho ->
  forall j, `|IP (Pow g j.+1) s|<=m%:R*rho^+j.+1.
Proof.
move=> hS hT hG he hFrame hEig hR j.
have hSN := orthogonal_projector_symmetric hS.
have hSI := orthogonal_projector_idempotent hS.
have heN i : N (e i) = 1 by apply: inner_norm_value; rewrite ?ler01 // he eqxx expr1n.
have hW0 i : 0<=P (s (e i)) (e i).
  rewrite -{1}(hSI (e i)) (hSN (s (e i)) (e i)).
  by rewrite -(inner_norm_sqr hP) sqr_ge0.
have hW1 i : P (s (e i)) (e i)<=1.
  have h := inner_cauchy_upper hP (s (e i)) (e i).
  rewrite heN mulr1 in h.
  have h' := (@allard_projector_nonexpansion R n s hSI hSN (e i)).1.
  by rewrite heN in h'; exact: le_trans h h'.
have hL i : `|l i|<=rho.
  have h := hom_operator_norm_bound hP hP bP g (e i).
  rewrite hEig inner_normZ heN !mulr1 in h.
  exact: le_trans h hR.
rewrite (@mk2_height_shape_power_trace R n m s t g e l hS hT hG hFrame hEig).
apply: le_trans (ler_norm_sum _ _ _) _.
have hConst : (\sum_(i < m) rho^+j.+1)=m%:R*rho^+j.+1.
  rewrite sumr_const card_ord.
  by rewrite mulr_natl.
rewrite -hConst.
apply: ler_sum=> i _.
rewrite normrM normrX (ger0_norm (hW0 i)).
apply: le_trans (ler_wpM2r (hW0 i) (lerXn2r j.+1 (normr_ge0 _)
  (le_trans (normr_ge0 _) (hL i)) (hL i))) _.
have h := ler_wpM2l (exprn_ge0 j.+1 (le_trans (normr_ge0 _) (hL i))) (hW1 i).
by rewrite mulr1 in h.
Qed.
End HeightShapePowerBound.
