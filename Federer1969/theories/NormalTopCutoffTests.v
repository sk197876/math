(** Federer (1969), 4.5.8, pp. 481-482: the cutoff test forms of the
    boundary formula, n = d + 1, for psi in D^{n-1}(R^n):
    theta_j = b_j p^# psi, omega_j = c_j p^# psi with
    c_j = Y_{n+1} (beta_j' o Y_{n+1}), and the 0-form
    g_j = b_j (f_{d psi} o p), where b_j = beta_{j+1} o Y_{n+1} and
    f_phi(y) = <e_1 ^ ... ^ e_n, phi(y)>.  They are products of smooth
    forms (4.1.7, p. 355) with compact support in
    p^{-1}(spt psi) /\ {x : |Y_{n+1}(x)| <= 2 (j + 1)}.  Supplied proof
    details. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormDifferentialLinear NormFiniteLinearBound NormOpenDomainLaws
  NormRegularity NormRegularityLinearMaps NormHigherCurveDerivativeUP
  InnerNorm InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct AlternatingForms AlternatingZero AlternatingProduct
  Bilinear ScalarCoefficients
  ZeroFormScalarProduct RealFunctionalNormUP ContinuousRealFunctional
  ContinuousDualUP MultivectorDualSealed CurrentMultivectorDual
  EuclideanTopCurrentMass CurrentCoefficientNorms CurrentDomain
  CurrentSpaces SmoothFunctionSpaceUP SmoothTestSpaces SmoothTestEvaluation
  DistributionVariationDomain CurrentZeroCovectorMaps
  SmoothCurrentFormProduct CompactContinuousVectorFields
  CurrentTestExteriorDerivative FiniteCoordinates
  NormalTopCutoff NormalTopSlab NormalTopSlabForm NormalTopForms
  NormalTopCoefficient NormalTopIntegrable NormalTopPullbackField
  NormalTopCutoffBound NormalTopPullbackForm NormalTopCutoffDerivative
  NormalTopCutoffSupport.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalTopCutoffTests.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation X := (R_n R (n + 1)).
Local Notation NX := (inner_norm (@euclidean_inner_productP R (n + 1))).
Local Notation hNX :=
  (inner_norm_real_norm (@euclidean_inner_productP R (n + 1))).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation UT := (current_domain R (n + 1) setT).
Local Notation E m := (@current_smooth_space R h2 (n + 1) setT hU m).
Local Notation ev m := (@current_smooth_value R h2 (n + 1) setT hU m).
Local Notation hE m := (@current_smooth_space_laws R h2 (n + 1) setT hU m).
Local Notation DTX m := (@current_test_space R h2 (n + 1) setT hU m).
Local Notation dvaluesX m := (@distribution_domain_values R XT setT
  (A_m X R^o m) (DTX m) (smooth_test_values_hom (hE m))).
Local Notation N0 := (@current_form_comass R h2 (n + 1) 0).
Local Notation hN0 := (@current_form_comass_real_norm R h2 (n + 1) 0).
Local Notation zf := (@current_scalar_zero_form R (n + 1)).
Local Notation zc := (@current_zero_form_coefficient R (n + 1)).
Local Notation Z := (R_n R n).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation NA := (@current_form_comass R h2 n n).
Local Notation hNA := (@current_form_comass_real_norm R h2 n n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation EZ m := (@current_smooth_space R h2 n setT hV m).
Local Notation evZ m := (@current_smooth_value R h2 n setT hV m).
Local Notation hEZ m := (@current_smooth_space_laws R h2 n setT hV m).
Local Notation DTZ m := (@current_test_space R h2 n setT hV m).
Local Notation dtest := (@current_test_exterior_derivative R h2 n d setT hV).
Local Notation p := (@normal_top_projection R n).
Local Notation Y := (@normal_top_height R n).
Local Notation coef := (@normal_top_coefficient R h2 n).
Local Notation ed := (@MultivectorDual.evaluation R Z n).
Local Notation hDual := (@current_multivector_continuous_dual R h2 n n).
Local Notation prod k q := (@smooth_current_form_product R h2 (n + 1) k q
  setT hU).
Local Notation bf := (@normal_top_cutoff_form R h2 n).
Local Notation dirf := (@normal_top_cutoff_direction R h2 n).
Local Notation Yf := (@normal_top_height_form R h2 n).
Local Notation field := (@normal_top_pullback_field R h2 n d).
Local Notation spt := (@normal_top_pullback_support R h2 n).
Local Notation cyl := (@normal_top_cylinder R n).

Variable psi : DTZ d.
Local Notation Psi := (@normal_top_pullback_form R h2 d psi).

(** Source for [normal_top_zero_wedge]: the product with a 0-form c is
    multiplication by c, Federer 1.4.2, p. 18, as used for the forms
    b_j p^# psi of 4.5.8, p. 481.  Supporting lemma. *)
Lemma normal_top_zero_wedge m (c : R) (a : A_m X R^o m) :
  form_wedge h2 (@scalar_bilinear R) (zf c) a = c *: a.
Proof. exact: original_zero_form_wedge_scalar. Qed.

(** Source for [normal_top_unit_functional_bounded]: |<e_1 ^ ... ^ e_n,
    a>| <= ||a|| for a in A^n(R^n), Federer 1.8.1, p. 38, as in the bound
    of f_phi in 4.5.8, p. 482.  Supporting lemma. *)
Lemma normal_top_unit_functional_bounded :
  norm_bounded_linear NA (fun t : R^o => `|t|)
    (ed (@normal_top_unit_vector R n)).
Proof.
exists 1; split; first exact: ler01.
move=> a; have hb := real_functional_norm_bound
  (continuous_dual_norm_laws hDual (@normal_top_unit_vector R n)) a.
rewrite hom_as_linearE /normal_top_unit_vector in hb.
by rewrite euclidean_top_current_vector_mass_one in hb.
Qed.

(** Source for [normal_top_coefficient_form_exists]: f_{d psi} o p
    belongs to E^0(R^{n+1}), Federer 4.5.8, p. 482 (f_phi of the last
    display; composition of the smooth d psi with linear maps).
    Supplied proof detail. *)
Lemma normal_top_coefficient_form_exists :
  exists g : E 0, forall x, ev 0 g x = zf (coef (dtest psi) (p x)).
Proof.
pose L := hom_comp zf (ed (@normal_top_unit_vector R n)).
have hL : norm_bounded_linear NA N0 L.
  apply: norm_bounded_linear_compose; first exact:
    normal_top_unit_functional_bounded.
  exact: (@current_scalar_zero_form_bounded R h2 (n + 1)).
have hc : norm_class_all_orders hNX hN0 setT
    (fun x => L (evZ n (smooth_test_inclusion (hEZ n) (dtest psi)) (p x))).
  move=> k; apply: (@norm_class_postcompose_linear R X (A_m Z R^o n)
    (A_m X R^o 0) NX NA N0 hNX hNA hN0 setT _ L k hL).
  apply: (@norm_class_precompose_linear R X Z (A_m Z R^o n) NX NZ NA
    hNX hNZ hNA setT _ p k
    (norm_finite_linear_bounded hNX hNZ (@coordinate_basisP R (n + 1)) p)).
  exact: (smooth_function_evaluation_smooth (hEZ n)).
have [g hg] := smooth_function_evaluation_surjective (hE 0) hc.
by exists g => x; rewrite hg.
Qed.

(** Source for [normal_top_coefficient_form]: the form f_{d psi} o p in
    E^0(R^{n+1}), Federer 4.5.8, p. 482.  Definition. *)
Definition normal_top_coefficient_form : E 0 :=
  projT1 (cid normal_top_coefficient_form_exists).

(** Source for [normal_top_cutoff_rate]: the coefficient c_j(x) =
    Y_{n+1}(x) beta_{j+1}'(Y_{n+1}(x)), Federer 4.5.8, p. 481 ("S
    restricted (beta_j' o Y_{n+1}) DY_{n+1}" and "|r beta_j'(r)| <= 2").
    Definition. *)
Definition normal_top_cutoff_rate (j : nat) (x : UT) : R :=
  Y (set_val x) * zc (ev 0 (dirf j) (set_val x)).

(** Source for [normal_top_cutoff_smooth_forms]: the smooth forms
    b_j p^# psi, (Y_{n+1} D_{n+1} b_j) p^# psi and b_j (f_{d psi} o p),
    Federer 4.5.8, pp. 481-482, have the values b_j(x) (p^# psi)(x),
    c_j(x) (p^# psi)(x) and b_j(x) f_{d psi}(p x).  Supplied proof
    detail. *)
Lemma normal_top_cutoff_smooth_forms j (x : UT) :
  [/\ ev d (prod 0 d (bf j) Psi) (set_val x) =
      normal_top_slab_cutoff j.+1 (set_val x) *: field psi x,
    ev d (prod 0 d (prod 0 0 Yf (dirf j)) Psi) (set_val x) =
      normal_top_cutoff_rate j x *: field psi x &
    ev 0 (prod 0 0 (bf j) normal_top_coefficient_form) (set_val x) =
      normal_top_slab_cutoff j.+1 (set_val x) *:
        zf (coef (dtest psi) (p (set_val x)))].
Proof.
have hG := projT2 (cid normal_top_coefficient_form_exists).
have [v [_ _ hv]] := @normal_top_cutoff_derivative R h2 n j (set_val x).
have hp k q (a : E k) (b : E q) y : ev (k + q) (prod k q a b) y =
    form_wedge h2 (@scalar_bilinear R) (ev k a y) (ev q b y).
  exact: (@smooth_current_form_product_values R h2 (n + 1) k q setT hU
    a b y I).
rewrite (hp 0 d) (hp 0 d) !(hp 0 0) !normal_top_cutoff_form_value.
rewrite !normal_top_zero_wedge normal_top_pullback_form_value.
rewrite /normal_top_coefficient_form hG normal_top_height_form_value.
rewrite normal_top_zero_wedge /normal_top_cutoff_rate hv.
split=> //.
by rewrite current_scalar_zero_form_inverse -[_ *: zf _]linearZ
  normal_top_zero_wedge.
Qed.

End NormalTopCutoffTests.
