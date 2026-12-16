(** MK2, Lemma 4.7, the tangent eigenbasis of the normal shape
    operator and the trace formula for its positive powers. *)
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets reals lra.
From Federer Require Import TensorUP Hom Bilinear GrassmannAbbreviations EuclideanInnerProduct
  InnerProductUP InnerProductLaws InnerNorm InnerNormInequalities FiniteCoordinates
  EuclideanHomOperator HomSpaceTopology EuclideanEndomorphismAlgebra AlgebraPowers
  Adjoint AdjointUP OrthogonalMaps OrthonormalFamilies OrthonormalParseval
  OrthonormalBilinearCoordinates SymmetricEigenbasis EigenbasisUP
  HomInner TraceCyclic.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors AllardProjectionFormula.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section HeightShapeEigenbasis.
Variables (R : realType) (n m : nat).
Local Notation X := (R_n R n).
Local Notation Y := (R_n R m).
Local Notation H := (Hom X X).
Local Notation P d := (@euclidean_inner_product R d).
Local Notation hP d := (@euclidean_inner_productP R d).
Local Notation bP d := (@coordinate_basisP R d).
Local Notation IP := (hom_inner (hP n) (hP n) (bP n)).
Local Notation N := (inner_norm (hP n)).
Local Notation ON := (@euclidean_operator_norm R n n).
Local Notation Pow := (@algebra_power R (@euclidean_endomorphism_algebra R n)).
Local Notation proj t := (is_orthogonal_projector (hP n) (bP n) m t).

Lemma mk2_height_shape_tangent_eigenbasis (t g : H) :
  proj t -> (forall x, t (g x)=g x) -> (forall x y, (P n) (g x) y=(P n) x (g y)) ->
  exists (e : 'I_m -> X) (l : 'I_m -> R),
    orthonormal_family (P n) e /\ t=frame_projector (hP n) e /\
    forall i, g (e i)=l i*:e i.
Proof.
move=> hT hG hSym.
have [f [j [_ _ hJ _ [hFactor hFixed]]]] := @orthogonal_projector_frame_map R n m t hT.
pose J := hom_of_linear j.
pose L := hom_of_linear (inner_adjoint (hP m) (hP n) (bP m) j).
have hL x y : (P m) x (L y)=(P n) (J x) y := inner_adjointP (hP m) (hP n) (bP m) j x y.
have hF x : t x=J (L x) := hFactor x.
pose K := hom_comp L (hom_comp g J).
have hK x y : (P m) (K x) y=(P m) x (K y).
  rewrite !hom_compE (inner_symmetric (hP m) (L (g (J x)))) !hL.
  by rewrite (inner_symmetric (hP n) (J y)) hSym.
have [b [l [hb hOb hEig]]] := @symmetric_orthonormal_eigenbasis R Y (P m) (hP m)
  (hom_as_linear K) hK m (@coordinate_basis R m) (bP m).
pose e i := J (b i).
have he : orthonormal_family (P n) e := orthogonal_map_orthonormal hJ hOb.
exists e,l; split=> //; split.
- apply: hom_ext=> x.
  rewrite hF frame_projectorE.
  have heX := orthonormal_expansion (hP m) hb hOb (L x).
  rewrite {1}heX (linear_sum j) /=.
  apply: eq_bigr=> i _.
  change (J ((P m) (L x) (b i)*:b i) = (P n) x (J (b i))*:J (b i)).
  rewrite (linZ (hom_linear J)); congr (_ *: _).
  by rewrite (inner_symmetric (hP m) (L x)) hL (inner_symmetric (hP n)).
- move=> i; have hh := congr1 J (hEig i).
  change (J (K (b i)) = J (l i *: b i)) in hh.
  rewrite /K !hom_compE -hF hG (linZ (hom_linear J)) in hh.
  exact: hh.
Qed.

Lemma mk2_height_shape_power_trace (s t g : H)
    (e : 'I_m -> X) (l : 'I_m -> R) :
  proj s -> proj t -> (forall x, g (t x)=g x) ->
  t=frame_projector (hP n) e -> (forall i, g (e i)=l i*:e i) ->
  forall j, IP (Pow g j.+1) s = \sum_i (l i)^+j.+1 * (P n) (s (e i)) (e i).
Proof.
move=> hS hT hFix hFrame hEig j.
have hPow i k : Pow g k (e i)=(l i)^+k*:e i.
  elim: k=> [|k ih].
  - change (hom_of_linear (linear_id X) (e i) = (l i)^+0*:e i).
    by rewrite hom_of_linearE expr0 scale1r.
  - change (g (Pow g k (e i)) = (l i)^+k.+1*:e i).
    by rewrite ih (linZ (hom_linear g)) hEig scalerA exprS mulrC.
have hp x : Pow g j.+1 (t x)=Pow g j.+1 x.
  elim: j=> [|j ih].
  - by rewrite algebra_power1 hFix.
  - change (g (Pow g j.+1 (t x))=g (Pow g j.+1 x)).
    by rewrite ih.
pose F := Pow g j.+1.
have hTrace : IP F s = IP (hom_comp s F) t.
  rewrite (allard_2_3_5 hS F).2 (allard_2_3_5 hT (hom_comp s F)).2.
  have -> : hom_comp (hom_comp s F) t=hom_comp s F.
    apply: hom_ext=> x.
    change (s (Pow g j.+1 (t x)) = s (Pow g j.+1 x)).
    by rewrite hp.
  exact: trace_cyclic _ _ F s.
rewrite hTrace hFrame (frame_projector_hom_inner (hP n) (bP n)).
apply: eq_bigr=> i _.
by rewrite hom_compE /F hPow (linZ (hom_linear s)) (inner_scalel (hP n)).
Qed.
End HeightShapeEigenbasis.
