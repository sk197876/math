(** Federer (1969), 4.1.34, p. 394: the full
    original exterior-derivative formula on class-one vector
    fields. The first sum differentiates the omitted
    coefficient; the second contains every i<j Lie bracket.
    Indices start at zero, so the first sign is
    (-1)^i and the bracket sign is (-1)^(i+j).
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals.
From Federer Require Import Hom Bilinear RealNormUP TensorFamilyUP FamilyUpdate
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm HilbertFormCompactness
  AlternatingForms AlternatingWords AlternatingFormNormBound CurrentCoefficientNorms
  NormDifferentialUP NormClassOneUP NormRegularity CurrentMapDifferential
  CurrentClassOneMapDifferential ExteriorDifferentialUP
  ExteriorDifferentialNormBound ExteriorDifferentialSealed LieProductActual
  LieScalarDifferential LieExteriorDerivativeActual LieOmittedCoefficientDifferential
  LieExteriorBracketCancellation LieOmittedTupleSlots LieExteriorConstantFields
  NormRegularityOperations.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

Section LieExteriorFieldFormula.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n p:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Y:=(A_m X R^o p).
Local Notation NY:=(@current_form_comass R h2 n p).
Local Notation hNY:=(@current_form_comass_real_norm R h2 n p).
Variable U:set X.
Variable psi:X->Y.

(** Source for [lie_exterior_field_rhs]: the complete
    right-hand side of the original exterior-derivative
    display in Federer 4.1.34, p. 394. Every
    omission keeps the increasing order of the remaining
    fields. No bracket sum is suppressed at low degree. *)
Definition lie_exterior_field_rhs (xi:'I_p.+1->X->X) (x:X):R^o:=
  (\sum_(i:'I_p.+1) (-1:R)^+(val i)*
    @lie_scalar_operator R n U (xi i)
      (lie_omitted_form_coefficient psi xi i) x)+
  (\sum_(i:'I_p.+1) \sum_(j:'I_p.+1 | (i<j)%N) (-1:R)^+(val i+val j)*
    form_words (psi x)
      (@lie_product_vectorfield R n U (xi i) (xi j) x::
        lie_double_omitted_values [tuple xi k x|k<p.+1] i j)).

(** Source for [lie_exterior_field_rhs_trace]: the signed sum in
    4.1.34, p. 394, depends only on the field values at the point.
    In the differentiated coefficients every derivative of a vector field
    cancels against the corresponding term from its Lie products. *)
Lemma lie_exterior_field_rhs_trace (xi:'I_p.+1->X->X) x (L:Hom X Y):
  U x->has_norm_differential NX NY U psi x L->
  (forall i,norm_class hNX hNX U (xi i) 1%N)->
  lie_exterior_field_rhs xi x=exterior_differential_trace L [tuple xi i x|i<p.+1].
Proof.
move=>hx hL hXi.
pose A (i:'I_p.+1):=@current_map_differential R n n U (xi i) x.
have hA i:has_norm_differential NX NX U (xi i) x (A i).
  exact:(@current_class_one_map_differential R n n U (xi i) (hXi i) x hx).
pose t:p.+1.-tuple X:=[tuple xi i x|i<p.+1].
pose C (i j:'I_p.+1):=A j (xi i x).
have hTuple i:tnth t i=xi i x by rewrite /t tnth_mktuple.
have hCoefficient i:
    form_ordered_value (L (xi i x)) [ffun k=>xi (lift i k) x]=
      (L (tnth t i)) (exterior_omitted_tuple t i).
  rewrite hTuple.
  exact:(@lie_omitted_form_coefficient_values R X p
    (fun _=>L (xi i x)) xi i x).
have hDirection (i:'I_p.+1):
    (-1:R)^+(val i)*@lie_scalar_operator R n U (xi i)
      (lie_omitted_form_coefficient psi xi i) x=
    (-1:R)^+(val i)*(L (tnth t i)) (exterior_omitted_tuple t i)+
      \sum_(j:'I_p.+1 | j!=i) lie_reordered_slot_term (psi x) t C i j.
  rewrite (@lie_omitted_coefficient_differential R h2 n p U psi xi x L A hL hA i)
    mulrDr hCoefficient mulr_sumr lie_omission_sum.
  congr (_+_);apply:eq_bigr=>k _.
  have hSigned:=@lie_signed_omitted_replaced_front R X p (psi x) t C i k.
  have hOmitted:[ffun q=>tnth t (lift i q)]=[ffun q=>xi (lift i q) x].
    by apply/ffunP=>q;rewrite !ffunE hTuple.
  by rewrite hOmitted in hSigned.
have hDirectionalSum:
    (\sum_(i:'I_p.+1) (-1:R)^+(val i)*@lie_scalar_operator R n U (xi i)
      (lie_omitted_form_coefficient psi xi i) x)=
    exterior_differential_trace L t+
      \sum_(i:'I_p.+1) \sum_(j:'I_p.+1 | j!=i)
        lie_reordered_slot_term (psi x) t C i j.
  under [LHS]eq_bigr do rewrite hDirection.
  by rewrite big_split exterior_differential_trace_tuple_values.
have hBracketSum:
    (\sum_(i:'I_p.+1) \sum_(j:'I_p.+1 | (i<j)%N) (-1:R)^+(val i+val j)*
      form_words (psi x)
        (@lie_product_vectorfield R n U (xi i) (xi j) x::
          lie_double_omitted_values t i j))=
    \sum_(i:'I_p.+1) \sum_(j:'I_p.+1 | (i<j)%N) (-1:R)^+(val i+val j)*
      lie_bracket_front_map (psi x) t i j (C i j-C j i).
  apply:eq_bigr=>i _;apply:eq_bigr=>j _.
  rewrite (@lie_product_vectorfield_value R n U (xi i) (xi j)
    (hXi i) (hXi j) x hx).
  by [].
have hCancellation:=@lie_exterior_bracket_cancellation R X p p.+1 (psi x) t C.
by rewrite /lie_exterior_field_rhs hDirectionalSum hBracketSum
  -addrA hCancellation addr0.
Qed.

(** Source for [lie_exterior_field_rhs_frozen]: the last lines of
    4.1.34, p. 394, reduce the identity to constant fields. At x the
    complete right side retains its value when each field is replaced
    by the constant field with that value at x. *)
Lemma lie_exterior_field_rhs_frozen (xi:'I_p.+1->X->X):
  norm_class hNX hNY U psi 1%N->
  (forall i,norm_class hNX hNX U (xi i) 1%N)->forall x,U x->
  lie_exterior_field_rhs xi x=lie_exterior_field_rhs (fun i _=>xi i x) x.
Proof.
move=>hPsi hXi x hx.
have [D hD]:=(@norm_class_firstP R X Y NX NY hNX hNY U psi).1 hPsi.
have hL:=norm_class_one_differential hD hx.
have hU y (hy:U y):norm_domain_interior NX U y.
  exact:norm_differential_interior (norm_class_one_differential hD hy).
have hConst (i:'I_p.+1):norm_class hNX hNX U (fun _=>xi i x) 1%N.
  exact:(@norm_class_constant R X X NX NX hNX hNX U (xi i x) 1%N hU).
by rewrite (@lie_exterior_field_rhs_trace xi x (D x) hx hL hXi)
  (@lie_exterior_field_rhs_trace (fun i _=>xi i x) x (D x) hx hL hConst).
Qed.

(** Source for [lie_exterior_field_rhs_constant]: with constant
    arguments the Lie products in 4.1.34, p. 394, vanish. The remaining
    scalar derivatives evaluate the form on the fixed omitted tuples. *)
Lemma lie_exterior_field_rhs_constant
    (hU:forall y,U y->norm_domain_interior NX U y) (t:p.+1.-tuple X) x:
  U x->lie_exterior_field_rhs (fun i _=>tnth t i) x=
    \sum_(i:'I_p.+1) (-1:R)^+(val i)*
      @lie_scalar_operator R n U (fun _=>tnth t i)
        (fun y=>psi y (exterior_omitted_tuple t i)) x.
Proof.
move=>hx.
have hTuple:[tuple tnth t i|i<p.+1]=t.
  by apply:eq_from_tnth=>i;rewrite tnth_mktuple.
rewrite /lie_exterior_field_rhs hTuple.
have hBrackets:(\sum_(i:'I_p.+1) \sum_(j:'I_p.+1 | (i<j)%N)
    (-1:R)^+(val i+val j)*form_words (psi x)
      (@lie_product_vectorfield R n U (fun _=>tnth t i) (fun _=>tnth t j) x::
        lie_double_omitted_values t i j))=0.
  apply:big1=>i _;apply:big1=>j _.
  rewrite (@lie_product_constant_zero R n U hU (tnth t i) (tnth t j) x hx).
  have hZero:form_words (psi x) (0::lie_double_omitted_values t i j)=0.
    change (lie_bracket_front_map (psi x) t i j 0=0).
    exact: (lin0 (hom_linear (lie_bracket_front_map (psi x) t i j))).
  by rewrite hZero mulr0.
rewrite hBrackets addr0;apply:eq_bigr=>i _.
have hCoefficient:lie_omitted_form_coefficient psi (fun j _=>tnth t j) i=
    (fun y=>psi y (exterior_omitted_tuple t i)).
  by apply:funext=>y;rewrite lie_omitted_form_coefficient_values hTuple.
by rewrite hCoefficient.
Qed.

(** Source for [federer_4_1_34_exterior]: the displayed formula for
    d psi in 4.1.34, p. 394, for every class-one form and class-one
    vector fields on their original domain. At each x the right side
    reduces to constant fields; their signed sum is the definition of
    the exterior derivative in 4.1.6, p. 352. *)
Theorem federer_4_1_34_exterior (xi:'I_p.+1->X->X):
  norm_class hNX hNY U psi 1%N->
  (forall i,norm_class hNX hNX U (xi i) 1%N)->forall x,U x->
    @lie_exterior_derivative R h2 n p U psi x [tuple xi i x|i<p.+1]=
      lie_exterior_field_rhs xi x.
Proof.
move=>hPsi hXi x hx.
have [D hD]:=(@norm_class_firstP R X Y NX NY hNX hNY U psi).1 hPsi.
have hU y (hy:U y):norm_domain_interior NX U y.
  exact:norm_differential_interior (norm_class_one_differential hD hy).
pose t:p.+1.-tuple X:=[tuple xi i x|i<p.+1].
have hFamily:(fun i (_:X)=>xi i x)=(fun i (_:X)=>tnth t i).
  by apply:funext=>i;apply:funext=>y;rewrite /t tnth_mktuple.
rewrite (@lie_exterior_field_rhs_frozen xi hPsi hXi x hx) hFamily
  (@lie_exterior_field_rhs_constant hU t x hx).
exact (@lie_exterior_constant_fields R n U h2 p psi hPsi x hx t).
Qed.
End LieExteriorFieldFormula.
