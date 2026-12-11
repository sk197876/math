(** Federer (1969), 4.5.8, p. 482: for phi in D^n(R^n) the proof of
    "T(phi) = int <e_1,...,e_n, phi(x)> <S,p,x>(Y_{n+1}) dL^n x" uses a
    form chi in D^n(R^n) with <e_1,...,e_n, chi> = 1 near spt phi
    (n = d + 1), obtained from a cutoff function g in D^0(R^n), g = 1
    near a compact set (4.1.2 / current_compact_scalar_cutoff), as
    chi = g Omega.  Supplied proof detail. *)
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
  NormalTopForms NormalTopVolumeCoefficient NormalTopDensityFamily.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.


Section NormalTopDensityCover.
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
Local Notation coef := (@normal_top_coefficient R h2 n).
Local Notation ed := (@MultivectorDual.evaluation R Z n).
Local Notation Omega := (map_slice_volume_form h2 n).
Local Notation u := (@normal_top_unit_vector R n).

(** Source for [normal_top_density_unit_on]: for a compact K in R^n
    there is chi in D^n(R^n) with <e_1,...,e_n, chi(y)> = 1 for y in K:
    chi = g Omega with g in D^0(R^n), g = 1 near K (4.1.2, p. 345), in
    the proof of Federer 4.5.8, p. 482.  Supporting lemma. *)
Lemma normal_top_density_unit_on (K : smooth_compact_set hNZ setT) :
  exists th : DTZ n, forall y, smooth_compact_carrier K y -> coef th y = 1.
Proof.
have [w hw] := @normal_top_volume_smooth R h2 d.
have [g [W [_ [hKW [_ hg]]]]] :=
  @current_compact_scalar_cutoff R h2 n setT hV K.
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
Qed.

(** Source for [normal_top_density_cover]: for phi in D^n(R^n) there is
    chi in D^n(R^n) with f_chi = 1 wherever f_phi <> 0 (spt phi is
    compact, 4.1.1, p. 344), the auxiliary form of the proof of
    "T(phi) = int <e_1,...,e_n, phi(x)> <S,p,x>(Y_{n+1}) dL^n x",
    Federer 4.5.8, p. 482.  Supporting lemma. *)
Lemma normal_top_density_cover (phi : DTZ n) :
  exists chi : DTZ n, forall y, coef phi y != 0 -> coef chi y = 1.
Proof.
have [K hK] := smooth_test_support_bound (hEZ n) phi.
have [chi hchi] := normal_top_density_unit_on K.
exists chi => y hy; apply: hchi; apply: hK; split=> //.
apply: subset_closure => /= h0; move/eqP: hy; apply.
rewrite /normal_top_coefficient -[X in ed u X]/(smooth_test_value (hEZ n) phi y)
  h0.
by rewrite -hom_as_linearE linear0.
Qed.

End NormalTopDensityCover.
