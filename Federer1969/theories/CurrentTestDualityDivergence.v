(** Federer (1969), 4.1.33, p. 394: the original
    compact-test identity d(D_p xi)=(-1)^(n-p)
    D_(p-1)(div xi). Apply the already proved 4.1.6
    algebra to the actual first differential. All compact
    tests and natural-degree identifications remain explicit.
     *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions classical_sets reals.
From Federer Require Import Bilinear BoundedHom AlternatingSum ComassWedgeSymmetry
  Hom RealNormUP NormDifferentialUP
  NormDifferentialFiniteCalculus NormDifferentialLocal NormDifferentialDirectional
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorSealed ExteriorGrading AlternatingForms ExteriorHomogeneousProducts
  CurrentCoefficientNorms CurrentSpaces CurrentVectorSpaces CurrentDegreeTransport
  CurrentDualityCoefficients CurrentComplementaryVectorTests CurrentVectorTestDivergence
  CurrentTestExteriorDerivative CurrentTestValueLaws SmoothTestSpaces SmoothTestEvaluation
  ExteriorDerivativeUP ExteriorDifferentialUP ExteriorDifferentialSealed
  DivergenceUP DivergenceSealed DivergenceDualityAlgebra.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.

Section CurrentTestDualityDivergence.
Variable R:realType.
Hypothesis h2:(1+1:R)!=0.
Variables n p:nat.
Hypothesis hp:(p.+1<=n)%N.
Local Notation X:=(R_n R n).
Local Notation NX:=(inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX:=(inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation q:=(n-p.+1)%N.
Local Notation hp0:=(leq_trans (leqnSn p) hp).
Variable U:set X.
Hypothesis hU:forall x,U x->norm_domain_interior NX U x.
Local Notation lower:=(@current_vector_test_duality_lower R h2 n U hU p.+1 hp).
Local Notation lower0:=(@current_vector_test_duality_lower R h2 n U hU p hp0).
Local Notation div:=(@current_vector_test_divergence R h2 n p U hU).
Local Notation d:=(@current_test_exterior_derivative R h2 n q U hU).
Local Notation cast:=(@current_test_degree_transport R h2 n U hU (n-p) q.+1
  (esym (subnSK hp))).
Local Notation DLower:=(@current_duality_lower_coefficient R h2 n p.+1 hp).

(** Source for [current_test_duality_divergence]: the last
    test-form equality used in Federer 4.1.33, p. 394.
    Its exponent q is the printed m-1 when the current
    S has degree q+1. Positive vector degree is explicit. *)
Theorem current_test_duality_divergence
    (xi:@current_vector_test_space R h2 n U hU p.+1):
  d (lower xi)=(-1:R)^+q *: cast (lower0 (div xi)).
Proof.
apply:(smooth_test_values_extensional
  (@current_smooth_space_laws R h2 n U hU q.+1))=>x hx.
change (@current_test_value R h2 n U hU q.+1 (d (lower xi)) x =
  @current_test_value R h2 n U hU q.+1
    ((-1:R)^+q *: cast (lower0 (div xi))) x).
rewrite (@current_test_scale_value R h2 n q.+1 U hU)
  current_test_degree_transport_values current_vector_test_duality_lower_values //.
have[L [hL hDiv]]:=@current_vector_test_divergence_actual R h2 n p U hU xi x hx.
have hPost:=@norm_differential_postcompose R X (exterior_power X p.+1)
  (A_m X R^o q) NX (@current_vector_mass R h2 n p.+1)
  (@current_form_comass R h2 n q) hNX U
  (@current_vector_test_value R h2 n U hU p.+1 xi) x L DLower
  hL (@current_duality_lower_bounded R h2 n p.+1 hp).
have hActual:has_norm_differential NX (@current_form_comass R h2 n q) U
    (@current_test_value R h2 n U hU q (lower xi)) x (hom_comp DLower L).
  apply:(@norm_differential_domain_agreement R X (A_m X R^o q)
    NX (@current_form_comass R h2 n q) hNX U
    (fun z=>DLower (@current_vector_test_value R h2 n U hU p.+1 xi z))
    (@current_test_value R h2 n U hU q (lower xi)) x (hom_comp DLower L) _ hPost).
  move=>z hz;exact:esym (@current_vector_test_duality_lower_values R h2 n U hU
    p.+1 hp xi z hz).
have[M [hM hExterior]]:=@current_test_exterior_derivative_actual R h2 n q U hU
  (lower xi) x hx.
have hSame:=norm_differential_unique hNX (@current_form_comass_real_norm R h2 n q)
  hM hActual.
rewrite hSame in hExterior.
have hExteriorValue:=exterior_differential_value_unique hExterior
  (@ExteriorDifferential.laws R h2 n R^o q (hom_comp DLower L)).
have hDivValue:=divergence_value_unique hDiv (@Divergence.laws R h2 n p L).
apply:(can_inj (@form_includeK R X R^o q.+1)).
rewrite hExteriorValue hDivValue.
change (form_include (@ExteriorDifferential.value R h2 n R^o q (hom_comp DLower L)) =
  form_include ((-1:R)^+q *: form_reindex (esym (subnSK hp))
    (@current_duality_lower_coefficient R h2 n p hp0 (@Divergence.value R h2 n p L)))).
have hScale := @linZ R (A_m X R^o q.+1)
  [the lmodType R of Hom_finite R^o (exterior_grading X)]
  (@form_include R X R^o q.+1) (@form_include_linear R X R^o q.+1)
  ((-1:R)^+q) (form_reindex (esym (subnSK hp))
    (@current_duality_lower_coefficient R h2 n p hp0 (@Divergence.value R h2 n p L))).
rewrite hScale form_reindex_include.
exact:(@exterior_differential_duality_divergence R h2 n p hp L).
Qed.
End CurrentTestDualityDivergence.
