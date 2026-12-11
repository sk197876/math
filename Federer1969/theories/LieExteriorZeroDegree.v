(** Federer (1969), 4.1.34, p. 394: in degree
    zero the exterior formula is just the original
    directional derivative of the scalar coefficient.
    The double bracket sum is empty.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import Hom RealNormUP GrassmannAbbreviations
  EuclideanInnerProduct InnerNorm HilbertFormCompactness AlternatingForms
  FormEvaluation CurrentCoefficientNorms CurrentCoefficientCompleteness
  NormDifferentialUP NormDifferentialFiniteCalculus NormClassOneUP NormRegularity
  ExteriorDifferentialUP ExteriorDifferentialNormBound ExteriorDifferentialSealed
  LieScalarDifferential LieExteriorDerivativeActual.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

Section LieExteriorZeroDegree.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Y:=(A_m X R^o 0%N).
Local Notation NY:=(@current_form_comass R h2 n 0%N).
Local Notation hNY:=(@current_form_comass_real_norm R h2 n 0%N).
Local Notation abs:=(fun t:R^o=>`|t|).
Variable U:set X.
Variable psi:X->Y.

(** Source for [lie_exterior_zero_degree]: the p=0
    case of the original display in Federer 4.1.34,
    p. 394. It retains the literal empty tuple
    and uses the actual original exterior derivative. *)
Theorem lie_exterior_zero_degree:
  norm_class hNX hNY U psi 1%N->forall alpha:X->X,forall x,U x->
    @lie_exterior_derivative R h2 n 0%N U psi x [tuple alpha x]=
      @lie_scalar_operator R n U alpha (fun y=>psi y [tuple]) x.
Proof.
move=>hPsi alpha x hx.
have [D hD]:=(@norm_class_firstP R X Y NX NY hNX hNY U psi).1 hPsi.
have hL:=norm_class_one_differential hD hx.
pose M:Hom Y R^o:=@HomMap R Y R^o (fun phi=>phi [tuple])
  (introT (asboolP _) (@form_evaluate_linear R X R^o 0%N [tuple])).
have hM:=@current_form_linear_bounded R h2 n 0%N R^o abs
  (@scalar_absolute_value_norm R) M.
have hScalar:=@norm_differential_postcompose R X Y R^o NX NY abs hNX U
  psi x (D x) M hL hM.
rewrite /lie_scalar_operator (@lie_scalar_differential_unique R n U
  (fun y=>psi y [tuple]) x (hom_comp M (D x)) hScalar) hom_compE.
rewrite (@lie_exterior_derivative_from_differential R h2 n 0%N U psi x (D x) hL).
rewrite (@ExteriorDifferential.laws R h2 n R^o 0%N (D x))
  exterior_differential_trace_tuple_values big_ord1 expr0 scale1r.
have hArgument:tnth [tuple alpha x] ord0=alpha x by rewrite tnth0.
have hEmpty:exterior_omitted_tuple [tuple alpha x] ord0=[tuple].
  exact: tuple0.
by rewrite hArgument hEmpty.
Qed.
End LieExteriorZeroDegree.
