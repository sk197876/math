(** Federer (1969), 4.3.20, p. 461. The smooth factor
    E^n restricted to psi is the original Lebesgue current
    of the complementary multivector field D^(n-l) psi. *)
From mathcomp Require Import all_boot all_order all_algebra finmap boolp
  classical_sets reals constructive_ereal.
From Federer Require Import Hom BoundedHom HomogeneousHom GradedComponents RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading FiniteCoordinates FiniteExteriorPowers AlternatingForms
  AlternatingPairing AlternatingProduct AlternatingSum ScalarCoefficients ExteriorHomogeneousProducts
  CurrentSpaces CurrentEvaluation CurrentContraction CurrentTestFormProduct
  SmoothCurrentFormProduct SmoothTestSpaces SmoothTestEvaluation CurrentDegreeTransport
  CurrentDualityDiagram CurrentSmoothDuality CurrentSmoothLebesgue
  CurrentDensityAction EuclideanFundamentalCurrent EuclideanLebesgueDimensions
  MeasureIntegralUniqueness MapSliceContractionLaw.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentIntersectionSmoothDensity.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation U := (@setT X).
Local Notation hU := (fun x : X => fun _ : True =>
  @norm_full_domain_interior R X (inner_norm (@euclidean_inner_productP R n)) x).
Local Notation C p := (@current_space R h2 n U hU p).
Local Notation Ev p := (@current_value R h2 n U hU p).
Local Notation E p := (@current_smooth_space R h2 n U hU p).
Local Notation ev p := (@current_smooth_value R h2 n U hU p).
Local Notation tv p := (@current_test_value R h2 n U hU p).
Local Notation CT a b e := (@current_degree_transport R h2 n U hU a b e).
Local Notation TT a b e := (@current_test_degree_transport R h2 n U hU a b e).
Local Notation Contract a b phi := (@current_contraction R h2 n a b U hU phi).
Local Notation Test a b phi := (@current_test_form_product R h2 n a b U hU phi).
Local Notation Wedge a b phi := (@smooth_current_form_product R h2 n a b U hU phi).
Local Notation Top := (@euclidean_fundamental_current R h2 n).

(** Source for [current_intersection_fundamental_density]: the
    substitution eta = D^(n-l) psi in Federer 4.3.20, p. 461,
    using the duality pairing in 4.1.7, p. 356, and the coordinate
    density defining E^n on p. 357. *)
Theorem current_intersection_fundamental_density l (hl : (l<=n)%N) (psi : E (n-l)) :
  Contract (n-l)%N l psi (CT n (n-l+l)%N (esym (subnK hl)) Top) =
  @current_smooth_lebesgue_map R h2 n l (@current_smooth_duality_upper R h2 n l hl U hU psi).
Proof.
apply: (@current_values_extensional R h2 n l U hU)=> rho.
rewrite current_contraction_evaluation current_degree_reverse_evaluation.
pose tau := TT (n-l+l)%N n (subnK hl) (Test (n-l)%N l psi rho).
have hL := @euclidean_fundamental_current_action R h2 n tau.
have hR := @current_duality_lebesgue_pairing R h2 n l hl psi rho.
have eF : (fun x => pairing (e_lambda (@coordinate_basis R n) (ord_tuple n)) (tv n tau x)) =
    (fun x => alternating_wedge h2 (scalar_bilinear R) (form_include (ev (n-l)%N psi x))
      (form_include (tv l rho x)) (component_val (e_lambda (@coordinate_basis R n) (ord_tuple n)))).
  apply: funext=> x.
  rewrite /tau current_test_degree_transport_values current_test_form_product_values //
    pairing_form_homogeneous /pairing_homogeneous form_reindexE.
  pose a := ev (n-l)%N psi x; pose b := tv l rho x.
  pose z := component_val (e_lambda (@coordinate_basis R n) (ord_tuple n)).
  change (form_include (form_wedge h2 (scalar_bilinear R) a b) z =
    alternating_wedge h2 (scalar_bilinear R) (form_include a) (form_include b) z).
  by rewrite form_wedge_include.
rewrite eF in hL.
exact: (EFin_inj (measure_integral_unique hL hR)).
Qed.

(** Source for [current_intersection_smooth_contractions]: the
    contraction of the two smooth factors in Federer 4.3.20, p. 461,
    from the alternating associativity of 1.4.2, p. 18, and the
    contraction definition in 4.1.7, p. 355. *)
Lemma current_intersection_smooth_contractions a b d (phi : E a) (psi : E b)
    (T : C (a+b+d)%N) :
  Contract b d psi
    (Contract a (b+d)%N phi (CT (a+b+d)%N (a+(b+d))%N (esym (addnA a b d)) T)) =
  Contract (a+b)%N d (Wedge a b phi psi) T.
Proof.
apply: (@current_values_extensional R h2 n d U hU)=> rho.
rewrite !current_contraction_evaluation
  (@current_degree_reverse_evaluation R h2 n U hU _ _ (addnA a b d)).
congr (Ev (a+b+d)%N T _).
apply: (smooth_test_values_extensional (@current_smooth_space_laws R h2 n U hU (a+b+d)%N))=> x _.
change (tv (a+b+d)%N
  (TT (a+(b+d))%N (a+b+d)%N (addnA a b d)
    (Test a (b+d)%N phi (Test b d psi rho))) x =
  tv (a+b+d)%N (Test (a+b)%N d (Wedge a b phi psi) rho) x).
rewrite current_test_degree_transport_values !current_test_form_product_values //
  smooth_current_form_product_values //.
exact: map_slice_form_wedge_assoc.
Qed.
End CurrentIntersectionSmoothDensity.
