(** Federer (1969), 4.5.8, pp. 481-482: a countable family of test
    forms phi_i in D^n(R^n), n = d + 1, with f_(phi_i)(y) = 1 on
    the compact sets K_i of an exhaustion of R^n (4.1.1, p. 344):
    phi_i = gamma_i Omega with gamma_i in D^0(R^n), gamma_i = 1 near
    K_i, and <e_1 ^ ... ^ e_n, Omega> = 1 (1.4.3, p. 19).  Supplied
    proof detail: it lets the estimates for a fixed phi, valid where
    f_phi(y) <> 0, reach L^n almost all y (step P6'-d of
    PROGRESS.md). *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets cardinality reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormRegularity NormRegularityOperations InnerNorm
  InnerMetric HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct EuclideanCoordinateForms FiniteCoordinates
  AlternatingForms AlternatingZero AlternatingProduct ExteriorGrading
  ExteriorDeterminant LinearSubspaceRepresentationUP SmoothTestSubspaces
  DistributionVariationDomain
  CovectorProducts ZeroFormScalarProduct ScalarCoefficients MultivectorDualUP
  MultivectorDualSealed CurrentCoefficientNorms CurrentDomain CurrentSpaces
  SmoothFunctionSpaceUP SmoothFunctionSupport SmoothCompactSet
  SmoothCompactExhaustionUP SmoothCompactExhaustionExistence
  SmoothTestSpaces SmoothTestEvaluation SmoothCurrentFormProduct
  CurrentScalarCutoffs MapSliceBallForm NormalTopSlab NormalTopCoefficient
  NormalTopForms NormalTopVolumeCoefficient.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalTopDensityFamily.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation Z := (R_n R n).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNZ := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation EZ m := (@current_smooth_space R h2 n setT hV m).
Local Notation evZ m := (@current_smooth_value R h2 n setT hV m).
Local Notation hEZ m := (@current_smooth_space_laws R h2 n setT hV m).
Local Notation DTZ m := (@current_test_space R h2 n setT hV m).
Local Notation tvalZ m := (@current_test_value R h2 n setT hV m).
Local Notation NA := (@current_form_comass R h2 n n).
Local Notation hNA := (@current_form_comass_real_norm R h2 n n).
Local Notation coef := (@normal_top_coefficient R h2 n).
Local Notation ed := (@MultivectorDual.evaluation R Z n).
Local Notation Omega := (map_slice_volume_form h2 n).
Local Notation u := (@normal_top_unit_vector R n).

(** Source for [normal_top_volume_unit]: <e_1 ^ ... ^ e_n,
    DY_1 ^ ... ^ DY_n> = 1, Federer 1.4.3, p. 19 (dual bases of
    Lambda_m R^n and Lambda^m R^n), as used for f_phi in 4.5.8,
    p. 482.  Supporting lemma. *)
Lemma normal_top_volume_unit : ed u Omega = 1.
Proof.
rewrite MultivectorDual.laws /normal_top_unit_vector /map_slice_volume_form.
have := @pairing_e_omega R h2 Z n n (@euclidean_coordinate_form R n)
  (@coordinate_basis R n) (@euclidean_coordinate_form_dual R n)
  (Lambda_top n) (Lambda_top n).
by rewrite eqxx.
Qed.

(** Source for [normal_top_volume_smooth]: the constant form Omega
    belongs to E^n(R^n), Federer 4.1.1, p. 343 (constant maps are of
    class infinity, 3.1.11, p. 222).  Supporting lemma. *)
Lemma normal_top_volume_smooth : exists w : EZ n, forall y, evZ n w y = Omega.
Proof.
have hc : norm_class_all_orders hNZ hNA setT (fun _ : Z => Omega).
  by move=> k; exact: (@norm_class_constant R Z _ NZ NA hNZ hNA setT
    Omega k hV).
have [w hw] := smooth_function_evaluation_surjective (hEZ n) hc.
by exists w => y; rewrite hw.
Qed.

(** Source for [normal_top_density_family]: there are phi_i in
    D^n(R^n), i in N, such that every y in R^n has some i with
    f_(phi_i)(y) = 1, Federer 4.1.1, p. 344 (compact exhaustion and
    cutoffs), as used in 4.5.8, p. 482.  Supplied proof detail. *)
Lemma normal_top_density_family :
  exists phi : nat -> DTZ n, forall y, exists i, coef (phi i) y = 1.
Proof.
have [Kx hKx] := @smooth_compact_exhaustion_exists R Z NZ hNZ n
  (@coordinate_basis R n) (@coordinate_basisP R n) setT hV.
have [w hw] := normal_top_volume_smooth.
have hT i : exists th : DTZ n, forall y,
    smooth_compact_carrier (Kx i) y -> coef th y = 1.
  have [g [W [_ [hKW [_ hg]]]]] :=
    @current_compact_scalar_cutoff R h2 n setT hV (Kx i).
  pose F : EZ n := @smooth_current_form_product R h2 n 0 n setT hV
    (smooth_test_inclusion (hEZ 0) g) w.
  have hF y : evZ n F y = form_wedge h2 (@scalar_bilinear R) (tvalZ 0 g y)
      Omega.
    by rewrite (@smooth_current_form_product_values R h2 n 0 n setT hV) // hw.
  have [K' hK'] := smooth_test_support_bound (hEZ 0) g.
  have [th hth] : exists th : DTZ n, smooth_test_inclusion (hEZ n) th = F.
    apply: (subspace_representation_full (smooth_test_space_laws (hEZ n))).
    exists K'; apply/(smooth_function_compact_support_iff (hEZ n) K' F).
    move=> y hy; rewrite hF.
    have -> : tvalZ 0 g y = 0.
      apply/eqP; apply/negPn/negP => hne; apply: hy; apply: hK'.
      by split=> //; apply: subset_closure => /=; exact/eqP.
    rewrite -(zero_form_valueK (0 : A_m Z R^o 0)).
    rewrite original_zero_form_wedge_scalar.
    have h := (@zero_form_value_linear R Z R^o) 1 0 0.
    rewrite !scale1r addr0 in h.
    have -> : zero_form_value (0 : A_m Z R^o 0) = 0.
      move/eqP: h; rewrite -subr_eq0 opprD addrA subrr add0r oppr_eq0.
      by move/eqP.
    by rewrite scale0r.
  exists th => y hy.
  rewrite /normal_top_coefficient.
  transitivity (ed u (evZ n F y)); first by rewrite -hth.
  by rewrite hF (hg y (hKW y hy)) original_zero_form_wedge_scalar scale1r
    normal_top_volume_unit.
have [phi hphi] := choice hT.
exists phi => y.
pose Cy := @Build_smooth_compact_set R Z NZ hNZ setT [set y]
  (fun _ _ => I) (@compact_set1 (real_norm_metric_space hNZ) y).
have [i [W [_ [hyW hWK]]]] := smooth_compact_exhaustion_neighbourhood hKx Cy.
by exists i; apply: hphi; apply: hWK; apply: hyW.
Qed.

End NormalTopDensityFamily.
