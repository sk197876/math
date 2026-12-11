(** Federer (1969), 4.1.34, p. 394: the
    directional derivative of psi on its original
    omitted vector fields. Every coefficient and vector
    derivative is actual on U.  *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import Hom RealNormUP TensorFamilyUP FamilyUpdate
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm HilbertFormCompactness
  AlternatingForms AlternatingFormNormBound CurrentCoefficientNorms
  ExteriorDifferentialUP NormDifferentialUP LieScalarDifferential
  LieVaryingFormEvaluation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

(** Source for [lie_omitted_form_coefficient]: the
    scalar function <xi^(i),psi> in the original
    formula of Federer 4.1.34, p. 394. *)
Definition lie_omitted_form_coefficient (K:fieldType) (V:lmodType K) p
    (psi:V->A_m V K^o p) (xi:'I_p.+1->V->V) (i:'I_p.+1):V->K^o:=
  fun y=>form_ordered_value (psi y) [ffun k=>xi (lift i k) y].

(** Source for [lie_omitted_form_coefficient_values]: the
    coefficient retains the literal ordered tuple xi^(i),
    Federer 4.1.34, p. 394. *)
Lemma lie_omitted_form_coefficient_values (K:fieldType) (V:lmodType K) p
    (psi:V->A_m V K^o p) (xi:'I_p.+1->V->V) (i:'I_p.+1) y:
  lie_omitted_form_coefficient psi xi i y=
    psi y (exterior_omitted_tuple [tuple xi j y|j<p.+1] i).
Proof.
rewrite /lie_omitted_form_coefficient.
have hTuple:[ffun k=>xi (lift i k) y]=
    [ffun k=>tnth (exterior_omitted_tuple [tuple xi j y|j<p.+1] i) k].
  by apply/ffunP=>k;rewrite !ffunE /exterior_omitted_tuple !tnth_mktuple.
by rewrite hTuple form_ordered_value_tuple.
Qed.

(** Source for [lie_omitted_coefficient_differential]:
    the coefficient derivative in 4.1.34, p. 394,
    is its original D psi term plus all derivatives
    of the p remaining fields. Degree zero is included. *)
Theorem lie_omitted_coefficient_differential (R:realType) (h2:(1+1:R)!=0)
    n p (U:set (R_n R n)) (psi:R_n R n->A_m (R_n R n) R^o p)
    (xi:'I_p.+1->R_n R n->R_n R n) x
    (L:Hom (R_n R n) (A_m (R_n R n) R^o p))
    (A:'I_p.+1->Hom (R_n R n) (R_n R n)):
  has_norm_differential
    (inner_norm (@euclidean_inner_productP R n)) (@current_form_comass R h2 n p)
    U psi x L->
  (forall j,has_norm_differential (inner_norm (@euclidean_inner_productP R n))
    (inner_norm (@euclidean_inner_productP R n)) U (xi j) x (A j))->
  forall i,
    @lie_scalar_operator R n U (xi i) (lie_omitted_form_coefficient psi xi i) x=
    form_ordered_value (L (xi i x)) [ffun k=>xi (lift i k) x]+
      \sum_(k:'I_p) form_ordered_value (psi x)
        (family_with (i:=k) [ffun q=>xi (lift i q) x] (A (lift i k) (xi i x))).
Proof.
move=>hL hA i.
exact:(@lie_varying_form_evaluation_differential R h2 n p U psi
  (fun k=>xi (lift i k)) x L (fun k=>A (lift i k)) hL
  (fun k=>hA (lift i k)) (xi i x)).
Qed.
