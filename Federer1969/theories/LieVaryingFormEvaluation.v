(** Federer (1969), 4.1.34, p. 394: differentiate
    a form evaluated on the original varying vector
    fields. The coefficient term and all single-field
    terms follow from the previously proved multilinear
    and bilinear product rules, 3.1.1(3)–(4), p. 210.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp reals.
From Federer Require Import FamilyUpdate
  Hom TensorUP Bilinear RealNormUP
  GrassmannAbbreviations EuclideanInnerProduct InnerNorm HilbertFormCompactness
  ExteriorGrading FiniteExteriorPowers InnerExteriorPositivity ExteriorNorm
  AlternatingForms AlternatingPairing AlternatingIsomorphism
  AlternatingFormNormBound CurrentCoefficientNorms CurrentCoefficientCompleteness
  CurrentVectorSpaces NormDifferentialUP NormFiniteBilinearBound
  NormBoundedBilinearUP NormBilinearDifferentialAlgebra
  NormDifferentialBilinearProduct LieScalarDifferential LieExteriorWordDifferential.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section LieVaryingFormEvaluation.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n p:nat.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation Y:=(A_m X R^o p).
Local Notation NY:=(@current_form_comass R h2 n p).
Local Notation hNY:=(@current_form_comass_real_norm R h2 n p).
Local Notation E:=(exterior_power X p).
Local Notation NE:=(@exterior_norm R h2 X (@euclidean_inner_product R n)
  (@euclidean_inner_productP R n) p).
Local Notation hNE:=(inner_norm_real_norm
  (@exterior_inner_productP R h2 X (@euclidean_inner_product R n)
    (@euclidean_inner_productP R n) p)).
Local Notation abs:=(fun t:R^o=>`|t|).
Local Notation hAbs:=(@scalar_absolute_value_norm R).
Variables (U:X->Prop) (psi:X->Y) (xi:'I_p->X->X) (x:X).
Variables (L:Hom X Y) (A:'I_p->Hom X X).

(** Source for [lie_varying_form_evaluation_differential]:
    the full first-order evaluation product rule used in
    Federer 4.1.34, p. 394. The p=0 sum
    is empty. All differentials are actual derivatives
    on the original open domain. *)
Theorem lie_varying_form_evaluation_differential:
  has_norm_differential NX NY U psi x L ->
  (forall i,has_norm_differential NX NX U (xi i) x (A i)) ->
  forall v,
    @lie_scalar_differential R n U
      (fun y=>form_ordered_value (psi y) [ffun i=>xi i y]) x v=
    form_ordered_value (L v) [ffun i=>xi i x]+
      \sum_(i:'I_p) form_ordered_value (psi x)
        (family_with (i:=i) [ffun j=>xi j x] (A i v)).
Proof.
move=>hL hA v.
have [D [hD hValues]]:=@lie_exterior_word_differential R h2 n p U xi x A
  (norm_differential_interior hL) hA.
pose B (a:Y) (e:E):R^o:=pairing e a.
have hB:bilinear B.
  split;[exact:(@pairing_bilinear R X R^o p).2|
    exact:(@pairing_bilinear R X R^o p).1].
have [kY [bY hbY]]:=@current_form_finite_basis R h2 n p.
have [kE [bE hbE]]:=@current_vector_finite_basis R h2 n p.
have hBound:=@norm_finite_bilinear_bounded R Y E R^o NY NE abs hNY hNE hAbs
  kY kE bY bE hbY hbE B hB.
have [C [hC hCValues]]:=hBound.2.
have hProduct:=@norm_differential_bilinear_product R X Y E R^o
  NX NY NE abs hNX hNY hNE hAbs B hB C U psi
  (fun y=>e_lambda [ffun i=>xi i y] (ord_tuple p)) x L D
  hC hCValues hL hD.
rewrite (@lie_scalar_differential_unique R n U
  (fun y=>form_ordered_value (psi y) [ffun i=>xi i y]) x _ hProduct).
change (pairing (e_lambda [ffun i=>xi i x] (ord_tuple p)) (L v)+
  pairing (D v) (psi x) = form_ordered_value (L v) [ffun i=>xi i x] +
    \sum_(i:'I_p) form_ordered_value (psi x)
      (family_with (i:=i) [ffun j=>xi j x] (A i v))).
rewrite hValues.
change (form_ordered_value (L v) [ffun i=>xi i x]+
  form_to_hom (psi x) (\sum_(i:'I_p)
    e_lambda (family_with (i:=i) [ffun j=>xi j x] (A i v)) (ord_tuple p)) = form_ordered_value (L v) [ffun i=>xi i x] +
    \sum_(i:'I_p) form_ordered_value (psi x)
      (family_with (i:=i) [ffun j=>xi j x] (A i v))).
by rewrite (linear_sum (hom_as_linear (form_to_hom (psi x)))).
Qed.
End LieVaryingFormEvaluation.
