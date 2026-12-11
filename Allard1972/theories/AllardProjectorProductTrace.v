(** Allard (1972), 8.9(2). The scalar product of two
    orthogonal projectors is the squared Hilbert norm
    of their composition. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp reals.
From Federer Require Import TensorUP Hom Bilinear InnerProductUP InnerNorm HomInner HomInnerTrace
  LinearBasis AdjointUP AdjointLaws TraceDefinition TraceCyclic GammaIntrinsic ComplexCharacteristic.
From Allard Require Import AllardHomInnerProduct AllardOrthogonalProjectors.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section AllardProjectorProductTrace.
Variable R : realType.
Variable V : lmodType R.
Variables (P : V -> V -> R) (hP : is_inner_product P).
Variable n : nat.
Variables (b : 'I_n -> V) (hb : is_basis b).
Local Notation H := (Hom V V).
Local Notation tr := (@trace_Hom R (AllardHomInnerProduct.real_two_nonzero R) V (Finite.clone 'I_n _) b hb).
Local Notation scalar := (hom_inner hP hP hb).
Local Notation norm := (hom_norm hP hP hb).

Theorem allard_8_9_2 k l (S T : H) :
  is_orthogonal_projector hP hb k S -> is_orthogonal_projector hP hb l T ->
  scalar S T = norm (hom_comp S T)^+2.
Proof.
move=> hS hT.
have hSS := orthogonal_projector_symmetric hS.
have hTS := orthogonal_projector_symmetric hT.
have hAdj : is_adjoint P P (hom_as_linear (hom_comp S T)) (hom_as_linear (hom_comp T S)).
  move=> u v; change (P u (T (S v)) = P (S (T u)) v).
  by rewrite hSS hTS.
rewrite (inner_norm_sqr (hom_inner_productP hP hP hb)).
have hSq := @hom_inner_adjoint_trace R (AllardHomInnerProduct.real_two_nonzero R) V V P P hP hP n b hb
  (hom_comp S T) (hom_comp S T) (hom_as_linear (hom_comp T S)) hAdj.
change (scalar (hom_comp S T) (hom_comp S T) =
  tr (hom_comp (hom_comp T S) (hom_comp S T))) in hSq.
have hLeft : hom_comp (hom_comp T S) (hom_comp S T) = hom_comp T (hom_comp S T).
  by apply: hom_ext=> x; rewrite !hom_compE (orthogonal_projector_idempotent hS).
have hRight : hom_comp (hom_comp S T) T = hom_comp S T.
  by apply: hom_ext=> x; rewrite !hom_compE (orthogonal_projector_idempotent hT).
rewrite hSq hLeft (trace_cyclic _ _ T (hom_comp S T)) hRight.
exact ((@allard_2_3_5 R V P hP n b hb l T hT S).2).
Qed.
End AllardProjectorProductTrace.
