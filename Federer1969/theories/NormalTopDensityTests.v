(** Federer (1969), 4.5.8, pp. 481-482: the test 0-forms of the
    density formula "T = E^n restricted gamma with gamma(x) =
    <S,p,x>(Y_{n+1})", n = d + 1, for phi in D^n(R^n):
    beta_r = b_r Y_{n+1} (f_phi o p) and g_r = b_r (f_phi o p)^2, where
    b_r = beta_{r+1} o Y_{n+1} and f_phi(y) = <e_1 ^ ... ^ e_n, phi(y)>.
    They are products of smooth forms (4.1.7, p. 355) with compact
    support in p^{-1}(spt phi) /\ {x : |Y_{n+1}(x)| <= 2 (r + 1)}.
    Supplied proof details for the use of 4.3.2 (1), (2) in 4.5.8. *)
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
  NormalTopCutoffSupport NormalTopCutoffTests NormalTopCutoffLifts.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalTopDensityTests.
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
Local Notation Yf := (@normal_top_height_form R h2 n).
Local Notation spt := (@normal_top_pullback_support R h2 n).
Local Notation pt x := (exist _ x (in_setT x) : UT).

Variable phi : DTZ n.

(** Source for [normal_top_density_coefficient_form_exists]: f_phi o p
    belongs to E^0(R^{n+1}), Federer 4.5.8, p. 482 (f_phi of the last
    display; composition of the smooth phi with linear maps).
    Supplied proof detail. *)
Lemma normal_top_density_coefficient_form_exists :
  exists g : E 0, forall x, ev 0 g x = zf (coef phi (p x)).
Proof.
pose L := hom_comp zf (ed (@normal_top_unit_vector R n)).
have hL : norm_bounded_linear NA N0 L.
  apply: norm_bounded_linear_compose; first exact:
    normal_top_unit_functional_bounded.
  exact: (@current_scalar_zero_form_bounded R h2 (n + 1)).
have hc : norm_class_all_orders hNX hN0 setT
    (fun x => L (evZ n (smooth_test_inclusion (hEZ n) phi) (p x))).
  move=> k; apply: (@norm_class_postcompose_linear R X (A_m Z R^o n)
    (A_m X R^o 0) NX NA N0 hNX hNA hN0 setT _ L k hL).
  apply: (@norm_class_precompose_linear R X Z (A_m Z R^o n) NX NZ NA
    hNX hNZ hNA setT _ p k
    (norm_finite_linear_bounded hNX hNZ (@coordinate_basisP R (n + 1)) p)).
  exact: (smooth_function_evaluation_smooth (hEZ n)).
have [g hg] := smooth_function_evaluation_surjective (hE 0) hc.
by exists g => x; rewrite hg.
Qed.

(** Source for [normal_top_density_coefficient_form]: the form f_phi o p
    in E^0(R^{n+1}), Federer 4.5.8, p. 482.  Definition. *)
Definition normal_top_density_coefficient_form : E 0 :=
  projT1 (cid normal_top_density_coefficient_form_exists).

Local Notation G := normal_top_density_coefficient_form.

(** Source for [normal_top_density_form_values]: the smooth forms
    b_r Y_{n+1} (f_phi o p) and b_r (f_phi o p)^2 have the values
    b_r(x) Y_{n+1}(x) f_phi(p x) and b_r(x) f_phi(p x)^2, Federer 4.5.8,
    pp. 481-482.  Supplied proof detail. *)
Lemma normal_top_density_form_values r x :
  ev 0 (prod 0 0 (bf r) (prod 0 0 Yf G)) x =
    zf (normal_top_slab_cutoff r.+1 x * (Y x * coef phi (p x))) /\
  ev 0 (prod 0 0 (bf r) (prod 0 0 G G)) x =
    zf (normal_top_slab_cutoff r.+1 x * (coef phi (p x) * coef phi (p x))).
Proof.
have hG := projT2 (cid normal_top_density_coefficient_form_exists).
have hp k q (a : E k) (b : E q) y : ev (k + q) (prod k q a b) y =
    form_wedge h2 (@scalar_bilinear R) (ev k a y) (ev q b y).
  exact: (@smooth_current_form_product_values R h2 (n + 1) k q setT hU
    a b y I).
have hz (b c : R) : b *: zf c = zf (b * c) by rewrite -linearZ.
rewrite !(hp 0 0) normal_top_cutoff_form_value normal_top_height_form_value.
rewrite /G hG !normal_top_zero_wedge.
by rewrite !hz.
Qed.

(** Source for [normal_top_density_lift]: a smooth 0-form whose values
    vanish unless b_r(x) f_phi(p x) <> 0 belongs to D^0(R^{n+1}), since
    then p x lies in spt phi and |Y_{n+1}(x)| <= 2 (r + 1), Federer
    4.5.8, p. 481.  Supplied proof detail. *)
Lemma normal_top_density_lift r (F : E 0) (c : X -> R) :
  (forall x, ev 0 F x =
    zf (normal_top_slab_cutoff r.+1 x * (c x * coef phi (p x)))) ->
  exists g : DTX 0, smooth_test_inclusion (hE 0) g = F.
Proof.
move=> hF; apply: (normal_top_test_lift (r := 2 * r.+1%:R)
  (@normal_top_pullback_support_compact R h2 n n phi)) => x.
rewrite hF.
case: (eqVneq (normal_top_slab_cutoff r.+1 x) 0) => [->|hb].
  by rewrite mul0r linear0 eqxx.
case: (eqVneq (coef phi (p x)) 0) => [->|hf].
  by rewrite mulr0 mulr0 linear0 eqxx.
move=> _; split; last exact: normal_top_slab_cutoff_vanish.
exists (@normal_top_point R n (p x)) => //.
case: (pselect (spt phi (@normal_top_point R n (p x)))) => // hs.
by move/eqP: hf; case; exact: normal_top_coefficient_support.
Qed.

(** Source for [normal_top_density_test]: the test 0-form
    beta_r = b_r Y_{n+1} (f_phi o p) in D^0(R^{n+1}), Federer 4.5.8,
    pp. 481-482.  Definition. *)
Definition normal_top_density_test r : DTX 0 :=
  projT1 (cid (normal_top_density_lift (F := prod 0 0 (bf r) (prod 0 0 Yf G))
    (c := Y) (fun x => proj1 (normal_top_density_form_values r x)))).

(** Source for [normal_top_density_weight]: the test 0-form
    g_r = b_r (f_phi o p)^2 in D^0(R^{n+1}), Federer 4.5.8, pp. 481-482.
    Definition. *)
Definition normal_top_density_weight r : DTX 0 :=
  projT1 (cid (normal_top_density_lift (F := prod 0 0 (bf r) (prod 0 0 G G))
    (c := fun x => coef phi (p x))
    (fun x => proj2 (normal_top_density_form_values r x)))).

(** Source for [normal_top_density_test_values]: beta_r(x) =
    b_r(x) Y_{n+1}(x) f_phi(p x) and g_r(x) = b_r(x) f_phi(p x)^2,
    Federer 4.5.8, pp. 481-482.  Supporting lemma. *)
Lemma normal_top_density_test_values r x :
  dvaluesX 0 (normal_top_density_test r) x =
    zf (normal_top_slab_cutoff r.+1 (set_val x) *
      (Y (set_val x) * coef phi (p (set_val x)))) /\
  dvaluesX 0 (normal_top_density_weight r) x =
    zf (normal_top_slab_cutoff r.+1 (set_val x) *
      (coef phi (p (set_val x)) * coef phi (p (set_val x)))).
Proof.
have [h1 h2'] := normal_top_density_form_values r (set_val x).
split; [rewrite -h1 /normal_top_density_test | rewrite -h2'
  /normal_top_density_weight].
- by case: cid => g /= <-.
- by case: cid => g /= <-.
Qed.

End NormalTopDensityTests.
