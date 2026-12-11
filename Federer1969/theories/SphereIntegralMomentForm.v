(** Federer (1969), 5.2.9, p. 545, last sentence: if lambda = d is an
    even integer, then
      P(x) = int_{S^(m-1)} beta (x . u)^d T(u) dH^(m-1) u
    is a homogeneous polynomial function of degree d (1.10.4, p. 46).
    The associated symmetric d-linear form is
      (t_1, ..., t_d) |-> int (t_1 . u) ... (t_d . u) T(u) dH^(m-1) u,
    multiplied by beta d!. This file also shows that the hyperplane
    sections {u in S^(m-1) : x . u = 0}, x <> 0, are H^(m-1) null. *)
From HB Require Import structures.
From mathcomp Require Import all_boot all_order all_algebra boolp classical_sets
  reals constructive_ereal topology normedtype lra.
From Federer Require Import Hom RealMetricBackground RealNormUP NormMetric
  NormDifferentialUP GrassmannAbbreviations FiniteCoordinates
  EuclideanInnerProduct InnerProductUP InnerNorm InnerNormInequalities
  InnerMetric HilbertFormCompactness Bilinear NormClassOneUP
  NormClassZeroTopology NormClassZeroTotalMeasurable CompleteMetricUP
  VectorDaniellHypotheses NormCompactFunctionBound NormDirectionalLimitation
  TopologicalBorel HausdorffMeasure MeasureUP MeasurableFunctionUP
  PartialFunctionUP PartialFunctionBasic MeasurableTotalCutoff MeasureIntegralUP
  SummableRealFunctionUP SummableRealArithmetic TotalScalarLpUP
  TotalScalarMeasurability MeasureVectorIntegralUP TotalVectorIntegralArithmetic
  TotalVectorIntegralDomination MeasurableScalarVectorProduct
  EuclideanSphereMeasurable KernelSphereVectorIntegral AlternatingForms TensorUP
  GradedComponents SymmetricAlgebra SymmetricGrading SymmetricLowPowers
  SymmetricForms SymmetricFormIsomorphism PolynomialDiagonalNorm
  HomMonomorphisms PolynomialFunctions HomogeneousPolynomialFunctions
  EuclideanPolynomialSphereNull RealPower SphereIntegralWeight.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section LinearNull.
Variable R : realType.
Variable m : nat.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation dot := (@euclidean_inner_product R m).
Local Notation N := (inner_norm ip).
Local Notation H := (@hausdorff_measure R (inner_metric_space ip) (m-1)).

(** Source for [linear_functional_homogeneous]: a linear map of R^m
    into R is a homogeneous polynomial function of degree 1, Federer
    1.10.4, p. 46. *)
Lemma linear_functional_homogeneous (f : {linear X -> R^o}) :
  @is_homogeneous_polynomial R X R^o 1 f.
Proof.
pose h : Hom (symmetric_power X 1) R^o :=
  hom_comp (hom_of_linear f) (hom_of_linear (symmetric_first_inverse X)).
exists (hom_to_sform h)=> x.
rewrite sform_polynomial_diagonal_value.
have h1 : (1`!%:R : R) = 1 by rewrite /= mulr1n.
rewrite h1 invr1 scale1r hom_to_sformE /h hom_compE !hom_of_linearE.
congr (f _).
change (x = symmetric_degree_one X
  (component_val (symmetric_tuple_component [tuple x | _ < 1]))).
rewrite symmetric_tuple_componentE symmetric_degree_one_word.
have he : enum 'I_1 = [:: ord0].
  by apply: (inj_map val_inj); rewrite val_enum_ord.
by rewrite /= he.
Qed.

Variable x : X.

(** Source for [sphere_dot_functional]: the linear functional
    u |-> x . u of R^m. *)
Definition sphere_dot_functional (u : X) : R^o := dot x u.

(** Source for [sphere_dot_functional_linear]: Federer 1.7.1,
    p. 28: the inner product is bilinear. *)
Lemma sphere_dot_functional_linear : linear sphere_dot_functional.
Proof.
move=> a v w; rewrite /sphere_dot_functional.
by rewrite (bilDr (inner_bilinear ip)) (bilZr (inner_bilinear ip)).
Qed.
HB.instance Definition _ := GRing.isLinear.Build R X R^o *:%R
  sphere_dot_functional sphere_dot_functional_linear.

(** Source for [sphere_hyperplane_null]: Federer 5.2.9, p. 545:
    for x <> 0 the set {u in S^(m-1) : x . u = 0} is H^(m-1) null
    (3.2.13 and 2.10.45 through the null theorem for homogeneous
    polynomials). *)
Lemma sphere_hyperplane_null :
  x != 0 -> H [set u : X | dot x u = 0 /\ N u = 1] = 0%:E.
Proof.
move=> hx.
have hPoly : is_polynomial_function (sphere_dot_functional : X -> R^o).
  exact: (polynomial_linear (sphere_dot_functional : {linear X -> R^o})).
pose P := @PolynomialMap R X R^o _ (introT (asboolP _) hPoly).
have hHom : @is_homogeneous_polynomial R X R^o 1 P.
  exact: (linear_functional_homogeneous sphere_dot_functional).
have hNonzero : exists v, P v <> 0.
  exists x; change (dot x x <> 0); apply/eqP.
  by rewrite -(inner_norm_sqr ip) sqrf_eq0 (inner_norm_eq0 ip).
exact: (@euclidean_homogeneous_polynomial_unit_sphere_null R m 1 P hHom
  hNonzero).
Qed.
End LinearNull.

Section MomentForm.
Variable R : realType.
Variable n : nat.
Local Notation m := n.+1.
Local Notation X := (R_n R m).
Local Notation ip := (@euclidean_inner_productP R m).
Local Notation dot := (@euclidean_inner_product R m).
Local Notation N := (inner_norm ip).
Local Notation hN := (inner_norm_real_norm ip).
Local Notation M := (inner_metric_space ip).
Local Notation H := (@hausdorff_measure R M (m - 1)).
Local Notation hH := (@hausdorff_measure_is_measure R M (m - 1)).
Local Notation S := ([set u : X | N u = 1]).
Local Notation punctured := (fun x : X => is_true (x != 0)).
Local Notation NR := (fun t : R^o => `|t|).
Local Notation hNR := (scalar_absolute_value_norm R).
Variable V : lmodType R.
Variable NV : V -> R.
Hypothesis hNV : is_real_norm NV.
Local Notation Vm := (real_norm_metric_space hNV).
Hypothesis hVs : is_separable_normed_space hNV.
Hypothesis hVc : is_complete_metric_space Vm.
Variable T : X -> V.
Hypothesis hT : norm_class_zero N NV punctured T.

(** Source for [sphere_dot_measurable]: u |-> z . u is continuous,
    hence H^(m-1) measurable (2.3.2, p. 73). *)
Lemma sphere_dot_measurable (z : X) :
  is_measure_measurable_function H (total_scalar_function (fun u => dot z u)).
Proof.
have hOpen (A : set X) : @open (real_norm_metric_space hN) A ->
    measure_measurable H A.
  by move=> hA; exact: (@kernel_sphere_borel_measurable R m (m - 1) A
    (open_borel_set hA)).
apply: (@norm_class_zero_total_measurable R X R^o N NR hN hNR H hH hOpen).
move=> a _; split.
  by exists 1; split=> //; exact: ltr01.
move=> e he.
have hz : 0 < N z + 1 by rewrite ltr_wpDl // inner_norm_nonnegative.
exists (e / (N z + 1)); split; first by rewrite divr_gt0.
move=> h _ hh.
rewrite (bilDr (inner_bilinear ip)) addrAC subrr add0r.
apply: le_lt_trans (inner_cauchy ip z h) _.
have hNh := inner_norm_nonnegative ip h.
apply: (@le_lt_trans _ _ ((N z + 1) * N h)).
  by rewrite ler_wpM2r // lerDl ler01.
by rewrite -ltr_pdivlMl // mulrC.
Qed.

(** Source for [sphere_monomial]: the product
    (t_1 . u) ... (t_d . u) for a list t of vectors of R^m. *)
Definition sphere_monomial (s : seq X) (u : X) : R := \prod_(z <- s) dot z u.

(** Source for [sphere_monomial_measurable]: products of
    measurable real functions are measurable, Federer 2.3.3,
    p. 74. *)
Lemma sphere_monomial_measurable (s : seq X) :
  is_measure_measurable_function H
    (total_scalar_function (sphere_monomial s)).
Proof.
elim: s=> [|z s ih].
  have h0 := sphere_dot_measurable 0.
  have hc := @total_scalar_continuous_operation R X H hH _
    (fun _ : real_line_metric R => (1 : R)) (@cst_continuous _ _ _) h0.
  have he : sphere_monomial [::] = (fun _ => 1).
    by apply: funext=> u; rewrite /sphere_monomial big_nil.
  by rewrite he.
have hm := @total_scalar_continuous_binary_operation R X H hH
  (fun u => dot z u) (sphere_monomial s)
  (fun p : real_line_metric R * real_line_metric R => (p.1 * p.2 : R)) _
  (sphere_dot_measurable z) ih.
have he : sphere_monomial (z :: s) =
    (fun u => (fun p : real_line_metric R * real_line_metric R =>
      (p.1 * p.2 : R)) (dot z u, sphere_monomial s u)).
  by apply: funext=> u; rewrite /sphere_monomial big_cons.
rewrite he; apply: hm.
change (continuous (fun p : R^o * R^o => p.1 * p.2)).
exact: mul_continuous.
Qed.

(** Source for [sphere_monomial_bound]: |(t_1 . u) ... (t_d . u)|
    <= |t_1| ... |t_d| for |u| = 1, by Cauchy's inequality. *)
Lemma sphere_monomial_bound (s : seq X) (u : X) :
  N u = 1 -> `|sphere_monomial s u| <= \prod_(z <- s) N z.
Proof.
move=> hu; rewrite /sphere_monomial normr_prod.
apply: ler_prod=> z _; rewrite normr_ge0 /=.
by have h := inner_cauchy ip z u; rewrite hu mulr1 in h.
Qed.

(** Source for [sphere_bounded_weight_integral]: Federer 2.4.12,
    p. 87. If h is H^(m-1) measurable, |h| <= C on S^(m-1) and h = 0
    off S^(m-1), then int h(u) T(u) dH^(m-1) u exists. *)
Lemma sphere_bounded_weight_integral (h : X -> R) (C : R) :
  is_measure_measurable_function H
    (partial_function_total (h : X -> real_line_metric R)) ->
  (forall u, S u -> `|h u| <= C) -> (forall u, ~ S u -> h u = 0) ->
  exists v, is_measure_vector_integral H
    (partial_function_total (fun u => (h u *: T u : Vm))) v.
Proof.
move=> hM hC hOff.
have hS := @finite_norm_unit_sphere_compact R X N hN m
  (@coordinate_basis R m) (@coordinate_basisP R m).
have hSP : S `<=` punctured.
  move=> u hu; rewrite -(inner_norm_gt0 ip).
  by rewrite [N u]hu ltr01.
have [B [hB hBound]] := @norm_class_zero_compact_bounded R X V N NV hN hNV
  punctured S T hS hSP hT.
have hMT := @kernel_sphere_punctured_measurable R m (m - 1) V NV hNV T hT.
have hMeas := @measurable_scalar_vector_product R X V NV hNV H hH h T hVs
  hM hMT.
have [c hc] := @sphere_coordinate_moment_total R m ord0 0 (@ltrN10 R).
have hBc := real_total_integral_scale hH (C * B) hc.
have hDom : forall u, NV (h u *: T u) <=
    C * B * (if pselect (S u) then real_power `|u ord0| 0 else 0).
  move=> u; rewrite (real_seminorm_scale hNV.1).
  case: pselect=> hu.
    rewrite real_power_zero_exponent mulr1.
    exact: (ler_pM (normr_ge0 _) (real_seminorm_nonnegative hNV.1 _) (hC u hu)
      (hBound u hu)).
  by rewrite hOff // normr0 mul0r mulr0.
have [v [hv _]] := @dominated_total_vector_integral_exists R X V NV hNV hVc
  H hH _ _ _ hVs hMeas hBc hDom.
by exists v.
Qed.

(** Source for [sphere_moment_weight]: the function equal to
    (t_1 . u) ... (t_d . u) on S^(m-1) and 0 off S^(m-1). *)
Definition sphere_moment_weight (s : seq X) (u : X) : R :=
  if pselect (S u) then sphere_monomial s u else 0.

(** Source for [sphere_moment_form]: the value
    int_{S^(m-1)} (t_1 . u) ... (t_d . u) T(u) dH^(m-1) u. *)
Definition sphere_moment_form d (t : d.-tuple X) : V :=
  if pselect (exists v, is_measure_vector_integral H
    (partial_function_total (fun u => (sphere_moment_weight t u *: T u : Vm)))
    v) is left e then projT1 (cid e) else 0.

(** Source for [sphere_moment_form_spec]: Federer 2.4.12, p. 87. *)
Lemma sphere_moment_form_spec d (t : d.-tuple X) :
  is_measure_vector_integral H
    (partial_function_total (fun u => (sphere_moment_weight t u *: T u : Vm)))
    (sphere_moment_form t).
Proof.
have hM : is_measure_measurable_function H (partial_function_total
    (sphere_moment_weight t : X -> real_line_metric R)).
  have h := @total_scalar_real_measurable R X H hH _
    (sphere_monomial_measurable t).
  exact: (@measurable_total_cutoff R X (real_line_metric R) H hH S
    (sphere_monomial t : X -> real_line_metric R) 0
    (@euclidean_norm_sphere_hausdorff_measurable R m (m - 1) 1) h).
have hBd : forall u, S u -> `|sphere_moment_weight t u| <= \prod_(z <- t) N z.
  move=> u hu; rewrite /sphere_moment_weight.
  case: pselect=> [hSu|hSu]; last by case: hSu.
  exact: sphere_monomial_bound.
have hOff : forall u, ~ S u -> sphere_moment_weight t u = 0.
  by move=> u hu; rewrite /sphere_moment_weight; case: pselect.
have [v hv] := @sphere_bounded_weight_integral (sphere_moment_weight t)
  (\prod_(z <- t) N z) hM hBd hOff.
rewrite /sphere_moment_form; case: pselect=> [e|ne].
  exact: (projT2 (cid e)).
by case: ne; exists v.
Qed.

(** Source for [sphere_moment_formE]: uniqueness of the integral,
    Federer 2.4.12, p. 87. *)
Lemma sphere_moment_formE d (t : d.-tuple X) (v : V) :
  is_measure_vector_integral H
    (partial_function_total (fun u => (sphere_moment_weight t u *: T u : Vm)))
    v -> sphere_moment_form t = v.
Proof.
move=> hv; exact: (measure_vector_integral_unique (sphere_moment_form_spec t)
  hv).
Qed.

(** Source for [sphere_moment_form_multilinear]: the moment form is
    d-linear, Federer 1.10.1, p. 43, by linearity of the integral. *)
Lemma sphere_moment_form_multilinear d : m_linear (@sphere_moment_form d).
Proof.
move=> s t hst a v w.
apply: sphere_moment_formE.
have h1 := sphere_moment_form_spec (context_tuple s t hst v).
have h2 := sphere_moment_form_spec (context_tuple s t hst w).
have hS := @total_vector_integral_add R X V NV hNV H hH _ _ _ _
  (@total_vector_integral_scale R X V NV hNV H hH _ _ a h1) h2.
have hEq : (fun u => sphere_moment_weight (context_tuple s t hst (a *: v + w)) u
    *: T u) = (fun u => a *: (sphere_moment_weight (context_tuple s t hst v) u
    *: T u) + sphere_moment_weight (context_tuple s t hst w) u *: T u).
  apply: funext=> u; rewrite /sphere_moment_weight.
  case: pselect=> [hSu|hSu]; last by rewrite !scale0r scaler0 addr0.
  rewrite /sphere_monomial !context_tupleE !big_cat !big_cons.
  rewrite (bilDl (inner_bilinear ip)) (bilZl (inner_bilinear ip)).
  rewrite scalerA -scalerDl; congr (_ *: _).
  change ((\prod_(z <- s) dot z u) * ((a * dot v u + dot w u) *
    \prod_(z <- t) dot z u) = a * ((\prod_(z <- s) dot z u) * (dot v u *
    \prod_(z <- t) dot z u)) + (\prod_(z <- s) dot z u) * (dot w u *
    \prod_(z <- t) dot z u)).
  by rewrite mulrDl mulrDr -mulrA mulrCA !mulrA.
by rewrite hEq.
Qed.

(** Source for [sphere_moment_form_symmetric]: the moment form is
    symmetric, Federer 1.10.1, p. 43. *)
Lemma sphere_moment_form_symmetric d : tuple_symmetric (@sphere_moment_form d).
Proof.
move=> s t hp.
have hw : sphere_moment_weight s = sphere_moment_weight t.
  apply: funext=> u; rewrite /sphere_moment_weight /sphere_monomial.
  by rewrite (perm_big _ hp).
by rewrite /sphere_moment_form hw.
Qed.

(** Source for [sphere_moment_sform]: the symmetric d-linear form
    (t_1, ..., t_d) |-> int (t_1 . u) ... (t_d . u) T(u) dH^(m-1) u,
    Federer 1.10.1, p. 43. *)
Definition sphere_moment_sform d : S_m X V d :=
  @SymmetricForm R X V d (@sphere_moment_form d)
    (introT (asboolP _) (conj (@sphere_moment_form_multilinear d)
      (@sphere_moment_form_symmetric d))).

(** Source for [sphere_moment_monomial_diagonal]: the diagonal value
    (x . u)^d of the monomial. *)
Lemma sphere_moment_monomial_diagonal d (x u : X) :
  sphere_monomial [tuple x | _ < d] u = dot x u ^+ d.
Proof.
rewrite /sphere_monomial /= big_map.
by rewrite big_const_seq count_predT size_enum_ord iter_mulr_1.
Qed.

(** Source for [sphere_moment_polynomial]: Federer 5.2.9, p. 545:
    x |-> c int (x . u)^d T(u) dH^(m-1) u is a homogeneous polynomial
    function of degree d (1.10.4, p. 46). *)
Lemma sphere_moment_polynomial d (c : R) :
  @is_homogeneous_polynomial R X V d
    (fun x => c *: sphere_moment_form [tuple x | _ < d]).
Proof.
exists ((c * d`!%:R) *: sphere_moment_sform d)=> x.
rewrite sform_polynomial_diagonal_value sform_scaleE scalerA.
have hd : (d`!%:R : R) != 0 by rewrite pnatr_eq0 -lt0n fact_gt0.
by rewrite mulrCA mulVf // mulr1.
Qed.
End MomentForm.
