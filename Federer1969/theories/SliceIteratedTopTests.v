(** Federer (1969), 4.3.5, p. 442: reading top-degree test forms
    by their scalar coordinate for the two successive averages. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormOpenDomainLaws NormClassZeroTopology InnerNorm HilbertFormCompactness GrassmannAbbreviations
  FiniteCoordinates EuclideanInnerProduct ExteriorGrading FiniteExteriorPowers
  ExteriorDeterminant AlternatingForms AlternatingPairing PairingLinear
  CovectorProducts EuclideanCoordinateForms EuclideanTopCurrentMass RealMetricBackground
  BaireFunctions BairePostcomposition CurrentDualNorm ContinuousRealFunctional RealFunctionalNormUP
  CurrentCoefficientNorms CurrentSpaces
  MapSliceBallForm MapSliceTestDense SlicePropertiesIntegral SliceRectifiableTestBaire
  CurrentEuclideanLinearSmooth BaireRealAlgebra SlicePropertiesRestrictionFunction
  EuclideanBlockLinearMaps.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.

Section SliceIteratedTopTests.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation X := (R_n R d).
Local Notation N := (inner_norm (@euclidean_inner_productP R d)).
Local Notation M := (real_norm_metric_space (inner_norm_real_norm
  (@euclidean_inner_productP R d))).
Local Notation A := (A_m X R^o d).
Local Notation V := (exterior_power X d).
Local Notation top := (e_lambda (@coordinate_basis R d) (ord_tuple d)).
Local Notation Omega := (map_slice_volume_form h2 d).
Local Notation AN := (@current_form_comass R h2 d d).
Local Notation hAN := (@current_form_comass_real_norm R h2 d d).
Local Notation Full := (fun _ : X => True).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X N x).
Local Notation DT := (@current_test_space R h2 d Full hFull d).
Local Notation tv := (@current_test_value R h2 d Full hFull d).

(** Source for [slice_iterated_top_form_coefficient]: original pairing
    with the unit coordinate word in 4.1.6, pp. 351–352, used to read
    a top-degree test in the averages of Federer 4.3.5, p. 442. *)
Definition slice_iterated_top_form_coefficient (a : A) : R := pairing top a.

Local Notation coef := slice_iterated_top_form_coefficient.

(** Source for [slice_iterated_top_form_expansion]: every top form is
    its coordinate multiple of the original volume form. Supporting
    calculation in Federer 4.3.5, p. 442, using 1.4.3, p. 19, and
    4.1.6, pp. 351–352. Includes the scalar case. *)
Lemma slice_iterated_top_form_expansion (a : A) : a = coef a *: Omega.
Proof.
rewrite {1}(@euclidean_real_form_coordinate_expansion R h2 d d a).
rewrite (bigD1 (Lambda_top d)) //=.
suffices -> : \sum_(i | i != Lambda_top d)
    pairing (e_lambda (@coordinate_basis R d) (val i)) a *:
      (@omega_lambda R h2 X d (@euclidean_coordinate_form R d) d i) = 0.
  by rewrite addr0.
apply: big1=> i.
by rewrite (Lambda_top_unique i) eqxx.
Qed.

(** Source for [slice_iterated_top_test_scalar]: a compact smooth
    top-degree test in Federer 4.3.5, p. 442, is its bounded
    scalar Baire coordinate times the volume form. *)
Lemma slice_iterated_top_test_scalar (psi : DT) :
  is_slice_bounded_baire_function (fun x => coef (tv psi x)) /\
  tv psi = slice_scalar_volume_form h2 (fun x => coef (tv psi x)).
Proof.
have hBound a : `|coef a| <= AN a.
  have h := real_functional_norm_bound (@current_mass_pairing_norm R h2 d d top) a.
  by rewrite pairing_rightE euclidean_top_current_vector_mass_one mul1r in h.
have hC : continuous (fun a : real_norm_metric_space hAN =>
    (coef a : real_line_metric R)).
  have -> : (fun a : real_norm_metric_space hAN =>
      (coef a : real_line_metric R)) =
    (fun a : real_norm_metric_space hAN =>
      (pairing_right top a : real_line_metric R)).
    by apply: funext=> a; rewrite pairing_rightE.
  apply: (@bounded_real_functional_continuous R A AN hAN (pairing_right top) 1 ler01).
  by move=> a; rewrite pairing_rightE mul1r; exact: hBound a.
have hPsiBaire := @slice_rectifiable_test_form_baire R h2 d psi.
split; last by apply: funext=> x; exact: slice_iterated_top_form_expansion.
split.
  exact: (@baire_continuous_postcomposition R [the topologicalType of M]
    [the metricType R of real_norm_metric_space hAN] [the metricType R of real_line_metric R]
    (fun a : real_norm_metric_space hAN => (coef a : real_line_metric R))
    hC (fun t : M => (tv psi t : real_norm_metric_space hAN)) hPsiBaire.1).
have [b [hb hPsi]] := hPsiBaire.2.
by exists b; split=> // x; exact: (le_trans (hBound _) (hPsi x)).
Qed.

End SliceIteratedTopTests.

(** Source for [slice_iterated_bounded_baire_block_product]: the product
    of the two scalar factors in the bounded Baire form
    p^* eta wedge q^* zeta on p. 442 of Federer 4.3.5. Supporting
    closure under pullback by block projections and multiplication. *)
Lemma slice_iterated_bounded_baire_block_product (R : realType) n v
    (a : R_n R n -> R) (b : R_n R v -> R) :
  is_slice_bounded_baire_function a ->
  is_slice_bounded_baire_function b ->
  is_slice_bounded_baire_function (fun w : R_n R (n + v) =>
    a (@euclidean_first_block R n v w) * b (@euclidean_last_block R n v w)).
Proof.
move=> [ha [c [hc hC]]] [hb [d [hd hD]]].
split.
  pose p := @euclidean_first_block_map R n v.
  pose q := @euclidean_last_block_map R n v.
  pose V := R_n R (n + v).
  pose NV := inner_norm (@euclidean_inner_productP R (n + v)).
  pose hNV := inner_norm_real_norm (@euclidean_inner_productP R (n + v)).
  pose hNL := inner_norm_real_norm (@euclidean_inner_productP R n).
  pose hNR := inner_norm_real_norm (@euclidean_inner_productP R v).
  pose hFull x (_ : True) := @norm_full_domain_interior R (R_n R (n + v))
    (inner_norm (@euclidean_inner_productP R (n + v))) x.
  have hp : continuous (fun x : real_norm_metric_space hNV => (p x : real_norm_metric_space hNL)).
    move=> x; exact: (@norm_class_zero_continuous_at R V (R_n R n) NV _ hNV hNL
      (fun _ => True) p x (norm_class_continuous (current_euclidean_linear_smooth p hFull 0%N)) Logic.I).
  have hq : continuous (fun x : real_norm_metric_space hNV => (q x : real_norm_metric_space hNR)).
    move=> x; exact: (@norm_class_zero_continuous_at R V (R_n R v) NV _ hNV hNR
      (fun _ => True) q x (norm_class_continuous (current_euclidean_linear_smooth q hFull 0%N)) Logic.I).
  apply: baire_real_mul.
    exact: slice_baire_precomposition hp ha.
  exact: slice_baire_precomposition hq hb.
exists (c * d); split; first exact: mulr_ge0 hc hd.
move=> x; rewrite normrM.
apply: le_trans (ler_wpM2r (normr_ge0 _) (hC _)) _.
exact: (ler_wpM2l hc (hD _)).
Qed.
