(** Federer (1969), 4.1.34, p. 394: replacing
    any one vector field by f times that field
    multiplies both sides of the original formula by
    f. The previous scalar bracket laws and exact
    exterior formula retain every C1 scalar multiplier.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import RealNormUP TensorFamilyUP FamilyUpdate
  MultilinearFamilyAlgebra GrassmannAbbreviations EuclideanInnerProduct
  InnerNorm HilbertFormCompactness AlternatingForms AlternatingFormNormBound
  CurrentCoefficientNorms NormRegularity NormRegularityBilinear
  ExteriorDifferentialSealed NormClassOneUP
  LieExteriorFieldFormula LieProductScalarRules.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

(** Source for [lie_field_scalar_replacement]: the
    original replacement xi_k by f xi_k in the
    proof of Federer 4.1.34, p. 394. *)
Definition lie_field_scalar_replacement (K:fieldType) (V:lmodType K) N
    (xi:'I_N->V->V) (k:'I_N) (f:V->K^o):'I_N->V->V:=
  fun i y=>if i==k then f y*:xi i y else xi i y.

Section LieExteriorScalarReplacement.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n p:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hAbs:=(@scalar_absolute_value_norm R).
Local Notation hNY:=(@current_form_comass_real_norm R h2 n p).
Variables (U:set X) (psi:X->A_m X R^o p) (xi:'I_p.+1->X->X).
Hypotheses (hPsi:norm_class hNX hNY U psi 1%N)
  (hXi:forall i,norm_class hNX hNX U (xi i) 1%N).
Variables (k:'I_p.+1) (f:X->R^o).
Hypothesis hf:norm_class hNX hAbs U f 1%N.
Local Notation eta:=(lie_field_scalar_replacement xi k f).

(** Source for [lie_field_scalar_replacement_class_one]:
    the scalar replacement preserves the printed C1
    hypotheses, by the product law of 3.1.11,
    p. 220, in 4.1.34, p. 394. *)
Lemma lie_field_scalar_replacement_class_one i:
  norm_class hNX hNX U (eta i) 1%N.
Proof.
rewrite /lie_field_scalar_replacement;case hIK:(i==k).
- exact:(@norm_class_scalar_product R X X NX NX hNX hNX U f (xi i) 1%N hf (hXi i)).
- exact:hXi i.
Qed.

(** Source for [lie_exterior_scalar_replacement]: both
    sides are multiplied by f(x) under replacement
    of any field, Federer 4.1.34, p. 394.
    This is an equality of the complete original
    directional and double-bracket sums, including every
    derivative of f; none is removed by hypothesis. *)
Theorem lie_exterior_scalar_replacement x:U x->
  @lie_exterior_field_rhs R n p U psi eta x=
    f x*@lie_exterior_field_rhs R n p U psi xi x.
Proof.
move=>hx.
have [D hD]:=(@norm_class_firstP R X (A_m X R^o p) NX
  (@current_form_comass R h2 n p) hNX hNY U psi).1 hPsi.
have hL:=norm_class_one_differential hD hx.
pose dPsi:=@ExteriorDifferential.value R h2 n R^o p (D x).
have hRhs (z:'I_p.+1->X->X) (hz:forall i,norm_class hNX hNX U (z i) 1%N):
    @lie_exterior_field_rhs R n p U psi z x=dPsi [tuple z i x|i<p.+1].
  rewrite (@lie_exterior_field_rhs_trace R h2 n p U psi z x (D x) hx hL hz).
  exact:esym (@ExteriorDifferential.laws R h2 n R^o p (D x) _).
rewrite (hRhs eta lie_field_scalar_replacement_class_one) (hRhs xi hXi).
pose t:p.+1.-tuple X:=[tuple xi i x|i<p.+1].
pose u:p.+1.-tuple X:=[tuple eta i x|i<p.+1].
have hFamily:[ffun i=>tnth u i]=
    family_with (i:=k) [ffun i=>tnth t i] (f x*:tnth t k).
  apply/ffunP=>i;rewrite ffunE /u /t !tnth_mktuple /lie_field_scalar_replacement.
  case hIK:(i==k).
  - move/eqP:hIK=>->;by rewrite family_with_in.
  - have hKI:k!=i by rewrite eq_sym hIK.
    rewrite family_with_out // ffunE.
    exact: esym (tnth_mktuple (fun j=>xi j x) i).
have hSelf:family_with (i:=k) [ffun i=>tnth t i] (tnth t k)=[ffun i=>tnth t i].
  have h:=@family_with_id p.+1 (fun _:'I_p.+1=>X) [ffun i=>tnth t i] k.
  by rewrite ffunE in h.
have hNew:=@form_ordered_value_tuple R X R^o p.+1 dPsi u.
have hOld:=@form_ordered_value_tuple R X R^o p.+1 dPsi t.
rewrite -hNew hFamily
  (@multilinear_family_scale R p.+1 (fun _:'I_p.+1=>X) R^o
    (form_ordered_value dPsi) (form_ordered_value_multilinear dPsi))
  hSelf hOld.
by [].
Qed.
End LieExteriorScalarReplacement.
