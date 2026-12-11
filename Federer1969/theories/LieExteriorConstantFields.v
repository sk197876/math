(** Federer (1969), 4.1.34, p. 394: the
    displayed exterior-derivative identity for constant
    vector fields is the original signed omission
    definition. Their actual Lie products vanish.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals.
From Federer Require Import Hom RealNormUP GrassmannAbbreviations
  EuclideanInnerProduct InnerNorm HilbertFormCompactness AlternatingForms
  AlternatingWords ExteriorDifferentialUP CurrentCoefficientNorms
  NormDifferentialUP NormDifferentialLinear NormRegularity NormRegularityOperations
  CurrentMapDifferential LieProductActual LieScalarDifferential
  LieExteriorDerivativeActual FormEvaluation NormClassOneUP
  NormDifferentialFiniteCalculus CurrentCoefficientCompleteness
  ExteriorDifferentialNormBound ExteriorDifferentialSealed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

Section LieExteriorConstantFields.
Variable R:realType.
Variable n:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.

(** Source for [lie_product_constant_zero]: constant
    vector fields have zero actual Lie product,
    as used in the first step of the proof
    in Federer 4.1.34, p. 394. *)
Lemma lie_product_constant_zero a b x:U x->
  @lie_product_vectorfield R n U (fun _=>a) (fun _=>b) x=0.
Proof.
move=>hx.
have hA:=@norm_class_constant R X X NX NX hNX hNX U a 1%N hU.
have hB:=@norm_class_constant R X X NX NX hNX hNX U b 1%N hU.
have hDA:=@norm_differential_constant R X X NX NX hNX hNX U x a (@hU x hx).
have hDB:=@norm_differential_constant R X X NX NX hNX hNX U x b (@hU x hx).
rewrite (@lie_product_vectorfield_value R n U (fun _=>a) (fun _=>b)
  hA hB x hx)
  (@current_map_differential_unique R n n U (fun _=>a) x 0 hDA)
  (@current_map_differential_unique R n n U (fun _=>b) x 0 hDB).
by rewrite !hom_zeroE subrr.
Qed.

Hypothesis h2:(1+1:R)!=0.
Variable p:nat.
Variable psi:X->A_m X R^o p.
Local Notation NY:=(@current_form_comass R h2 n p).
Local Notation hNY:=(@current_form_comass_real_norm R h2 n p).

(** Source for [lie_exterior_constant_fields]: for
    constant xi_i, the full formula reduces exactly
    to the original defining omitted-tuple sum,
    Federer 4.1.34, p. 394, referring to
    4.1.6, p. 352. No higher regularity is used. *)
Theorem lie_exterior_constant_fields:
  norm_class hNX hNY U psi 1%N->forall x,U x->forall t:p.+1.-tuple X,
    @lie_exterior_derivative R h2 n p U psi x t=
    \sum_(i:'I_p.+1) (-1:R)^+(val i)*
      @lie_scalar_operator R n U (fun _=>tnth t i)
        (fun y=>psi y (exterior_omitted_tuple t i)) x.
Proof.
move=>hPsi x hx t.
have [D hD]:=(@norm_class_firstP R X (A_m X R^o p) NX NY hNX hNY U psi).1 hPsi.
have hL:=norm_class_one_differential hD hx.
rewrite (@lie_exterior_derivative_from_differential R h2 n p U psi x (D x) hL)
  (@ExteriorDifferential.laws R h2 n R^o p (D x) t)
  exterior_differential_trace_tuple_values.
apply:eq_bigr=>i _.
pose u:=exterior_omitted_tuple t i.
pose E:Hom (A_m X R^o p) R^o:=@HomMap R (A_m X R^o p) R^o
  (@form_evaluate R X R^o p u) (introT (asboolP _) (@form_evaluate_linear R X R^o p u)).
have hE:=@current_form_linear_bounded R h2 n p R^o (fun c:R^o=>`|c|)
  (@scalar_absolute_value_norm R) E.
have hCoeff:has_norm_differential NX (fun c:R^o=>`|c|) U
    (fun y=>psi y u) x (hom_comp E (D x)):=
  @norm_differential_postcompose R X (A_m X R^o p) R^o NX NY (fun c:R^o=>`|c|)
    hNX U psi x (D x) E hL hE.
by rewrite /lie_scalar_operator
  (@lie_scalar_differential_unique R n U (fun y=>psi y u) x _ hCoeff) hom_compE.
Qed.
End LieExteriorConstantFields.
