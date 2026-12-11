(** Federer (1969), 4.5.9 (10), p. 488. Smoothing commutes with
    contraction by a fixed covector. The boundary contraction in the
    subgraph comparison therefore uses the original smoothing of the
    unsmoothed boundary contraction. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct EuclideanLebesgueDimensions AlternatingForms
  CurrentSpaces CurrentEvaluation CurrentConstantFields
  CurrentContraction CurrentTestFormProduct CurrentTranslations
  SmoothTestEvaluation SmoothingKernelUP SmoothingDilationUP
  CurrentSmoothingOperators CurrentSmoothingTranslationAverage
  MeasureIntegralUniqueness CurrentBoundary CurrentDomainTransport
  CurrentDegreeTransport CurrentDegreeTransportIdentity
  CurrentSmoothingExteriorDerivative CurrentSmoothingRepresentable
  SmoothingDilationSealed CurrentIntegrationCriterion NormalTopCoefficient
  CurrentOpenAmbientVariationSealed CurrentOpenAmbientVariationLaws
  RadonCompactScalarIntegral FunctionLatticeUP CompactSupportFunctionUP
  SubgraphSmoothingEvenKernel SubgraphSmoothingFunction
  SubgraphSmoothingBoundaryVariation.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section SmoothingConstantContraction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k m : nat.
Local Notation X := (R_n R n).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X
    (inner_norm (@euclidean_inner_productP R n)) x).
Local Notation C j := (@current_space R h2 n setT hFull j).
Local Notation D j := (@current_test_space R h2 n setT hFull j).
Local Notation cv j := (@current_value R h2 n setT hFull j).
Local Notation tv j := (@current_test_value R h2 n setT hFull j).
Local Notation hE j := (@current_smooth_space_laws R h2 n setT hFull j).
Local Notation const eta := (@current_constant_form R h2 n setT hFull k eta).
Local Notation con eta :=
  (@current_contraction R h2 n k m setT hFull (const eta)).
Local Notation wedge eta := (@current_test_form_product R h2 n k m
  setT hFull (const eta)).
Local Notation tr j z := (@current_translation_test R h2 n j z).
Local Notation push j z := (@current_translation_pushforward R h2 n j z).

(** Source for [subgraph_translation_constant_test_product]: a
    translation leaves a constant form unchanged, so multiplying a
    test by it commutes with translation in the average of Federer
    4.1.18, p. 374, used in 4.5.9(10), p. 488. *)
Local Lemma subgraph_translation_constant_test_product
    (eta : A_m X R^o k) (psi : D m) (z : X) :
  tr (k + m) z (wedge eta psi) = wedge eta (tr m z psi).
Proof.
apply: (smooth_test_values_extensional (hE (k + m))) => x _.
change (tv (k + m) (tr (k + m) z (wedge eta psi)) x =
  tv (k + m) (wedge eta (tr m z psi)) x).
rewrite current_translation_test_values !current_test_form_product_values //.
by rewrite !current_constant_form_values // current_translation_test_values.
Qed.

Variables (phi : X -> R) (family : R -> X -> R).
Hypotheses (hPhi : is_smoothing_kernel phi)
  (hFamily : is_smoothing_dilation phi family).
Local Notation Sm j := (@current_smoothing R h2 n j phi family hPhi hFamily).

(** Source for [subgraph_smoothing_constant_contraction]: the
    smoothing of the fixed-covector contraction used in Federer
    4.5.9(10), p. 488, is obtained by the translation average of
    4.1.18, p. 374. The two averages have equal scalar integrands. *)
Lemma subgraph_smoothing_constant_contraction (eta : A_m X R^o k)
    (Q : C (k + m)) (e : R) :
  0 < e -> con eta (Sm (k + m) Q e) = Sm m (con eta Q) e.
Proof.
move=> he; apply: (@current_values_extensional R h2 n m setT hFull) => psi.
rewrite current_contraction_evaluation.
have hL := @current_smoothing_translation_average R h2 n (k + m)
  phi family hPhi hFamily e he Q (wedge eta psi).
have hR := @current_smoothing_translation_average R h2 n m
  phi family hPhi hFamily e he (con eta Q) psi.
have eTest :
    (fun z => family e (-z) * cv (k + m) (push (k + m) z Q) (wedge eta psi)) =
    (fun z => family e (-z) * cv m (push m z (con eta Q)) psi).
  apply: funext => z.
  rewrite !current_translation_pushforward_action
    current_contraction_evaluation.
  by rewrite subgraph_translation_constant_test_product.
rewrite eTest in hL.
exact: EFin_inj (measure_integral_unique hL hR).
Qed.

End SmoothingConstantContraction.

Section SubgraphBoundaryConstantContraction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C h j := (@current_space R h2 n setT h j).
Local Notation bd h := (@current_boundary R h2 n d setT h).
Local Notation tr h h' j := (@current_domain_transport R h2 n setT h
  setT (erefl setT) h' j).
Local Notation trd h a b eq := (@current_degree_transport R h2 n setT h a b eq).
Local Notation const h eta := (@current_constant_form R h2 n setT h d eta).
Local Notation con h eta :=
  (@current_contraction R h2 n d 0 setT h (const h eta)).
Local Notation Bc h T eta := (con h eta
  (trd h d (d + 0) (esym (addn0 d)) (bd h T))).
Local Notation rep h j :=
  (@is_integration_representable_current R h2 n j setT h).
Local Notation Phi := (@subgraph_smoothing_even_kernel R n).
Local Notation hPhi := (@subgraph_smoothing_even_kernel_laws R n).
Local Notation dil := (@SmoothingDilation.value R n Phi).
Local Notation hDil := (@SmoothingDilation.laws R n Phi).
Local Notation Sm j := (@current_smoothing R h2 n j Phi dil hPhi hDil).
Local Notation Smoothed h j T e :=
  (tr hFull h j (Sm j (tr h hFull j T) e)).
Local Notation smooth := (@subgraph_smoothed_current R h2 n).

(** Source for [subgraph_smoothing_constant_degree_transport]:
    identifying equal degrees preserves the smoothing in Federer
    4.1.18, p. 374, which lets the constant contraction in 4.5.9(10),
    p. 488, use the actual boundary degree. *)
Local Lemma subgraph_smoothing_constant_degree_transport a b (eq : a = b)
    (Q : C hFull a) e :
  trd hFull a b eq (Sm a Q e) = Sm b (trd hFull a b eq Q) e.
Proof. by case: b / eq; rewrite !current_degree_transport_identity. Qed.

(** Source for [subgraph_smoothing_boundary_contraction_commutation]:
    the contracted boundary of the regularisation is the original
    regularisation of the contracted boundary in Federer 4.5.9(10),
    p. 488, by the two commutations with smoothing in 4.1.18. *)
Local Lemma subgraph_smoothing_boundary_contraction_commutation
    (h : forall x : X, setT x -> norm_domain_interior NX setT x)
    (T : C h n) (eta : A_m X R^o d) e :
  0 < e -> Bc h (Smoothed h n T e) eta = Smoothed h 0 (Bc h T eta) e.
Proof.
have hEq : h = hFull by exact: Prop_irrelevance.
subst h.
rewrite !current_domain_transport_refl => he.
rewrite (@current_smoothing_boundary_commutation R h2 n d
  Phi dil hPhi hDil e he T)
  subgraph_smoothing_constant_degree_transport.
exact: subgraph_smoothing_constant_contraction.
Qed.

(** Source for [subgraph_smoothed_boundary_contraction_representable]:
    the constant contraction of the original smoothed boundary in
    Federer 4.5.9(10), p. 488, is representable by the smooth density
    of 4.1.18, p. 375. *)
Lemma subgraph_smoothed_boundary_contraction_representable
    (T : C hV n) (eta : A_m X R^o d) e :
  0 < e -> rep hV 0 (Bc hV (smooth T e) eta).
Proof.
have hFrom (h : forall x : X, setT x -> norm_domain_interior NX setT x)
    (Q : C h 0) : 0 < e -> rep h 0 (Smoothed h 0 Q e).
  have hEq : h = hFull by exact: Prop_irrelevance.
  subst h.
  rewrite !current_domain_transport_refl => he.
  exact: (@current_smoothing_representable R h2 n 0 Phi dil hPhi hDil Q e he).
move=> he; rewrite /subgraph_smoothed_current
  (@subgraph_smoothing_boundary_contraction_commutation hV T eta e he).
exact: hFrom.
Qed.

Local Notation rho Q hQ :=
  (@CurrentOpenAmbientVariation.value R h2 n 0 setT hV Q hQ).
Local Notation hm Q hQ :=
  (@current_open_ambient_variation_measure R h2 n 0 setT hV Q hQ).
Local Notation hr Q hQ := (@subgraph_base_variation_radon R h2 n 0 Q hQ).
Local Notation F Q hQ :=
  (@radon_positive_compact_integral R XT (rho Q hQ) (hm Q hQ) (hr Q hQ)).
Local Notation Kplus :=
  (positive_function_lattice (@compactly_supported_continuous_functions R XT)).

(** Source for [subgraph_smoothed_boundary_contraction_weak_variation]:
    the contracted base-boundary variations in Federer 4.5.9(10),
    p. 488, converge on compact positive tests by 4.1.18, p. 375,
    since the smoothed contraction is the contraction of the smooth
    boundary. Every proof of its representation gives that limit. *)
Lemma subgraph_smoothed_boundary_contraction_weak_variation
    (T : C hV n) (eta : A_m X R^o d) (hB : rep hV 0 (Bc hV T eta))
    (f : XT -> R) :
  Kplus f -> forall eps : R, 0 < eps -> exists r : R, 0 < r /\
    forall e : R, 0 < e -> e < r ->
    forall hBe : rep hV 0 (Bc hV (smooth T e) eta),
      `|F (Bc hV (smooth T e) eta) hBe f - F (Bc hV T eta) hB f| < eps.
Proof.
move=> hf eps hEps.
have [r [hr0 hLimit]] :=
  @SubgraphSmoothingBoundaryVariation.subgraph_smoothed_degree_weak_variation
    R h2 n 0 hV (Bc hV T eta) hB f hf eps hEps.
exists r; split=> // e he her hBe.
have hTransfer (P : C hV 0) (hP : rep hV 0 P) :
  P = Smoothed hV 0 (Bc hV T eta) e ->
    `|F P hP f - F (Bc hV T eta) hB f| < eps.
  move=> eP; subst P; exact: hLimit e he her hP.
apply: (hTransfer _ hBe).
exact: subgraph_smoothing_boundary_contraction_commutation.
Qed.

End SubgraphBoundaryConstantContraction.
