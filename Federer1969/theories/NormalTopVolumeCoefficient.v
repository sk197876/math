(** Federer (1969), 4.5.8, p. 482: "T(phi) = [S restricted p^# phi]
    (Y_{n+1}) = int <e_1, ..., e_n, phi(x)> <S,p,x>(Y_{n+1}) dL^n x".
    The slice formula 4.3.2 (1), p. 438, is stated with Phi ^ Omega,
    Omega = DY_1 ^ ... ^ DY_n; this file proves phi(y) = f_phi(y) Omega
    with f_phi(y) = <e_1 ^ ... ^ e_n, phi(y)> (1.4.5, p. 19), so that
    4.3.2 (1) applies with Phi = f_phi to the form phi itself.
    Supplied proof detail; n = d + 1. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct AlternatingForms
  AlternatingDual AlternatingPairing CurrentCoefficientNorms CurrentDomain
  CurrentSpaces LinearBasis FiniteCoordinates ExteriorDeterminant
  CovectorProducts SimpleAdaptedBasis OneFormIdentification OneFormLinear
  FiniteDualDimension FiniteExteriorPowers
  EuclideanCoordinateForms MultivectorDualUP MultivectorDualSealed
  SmoothTestSpaces SmoothTestEvaluation DistributionVariationDomain
  MapSliceBallForm SlicePropertiesIntegral NormalTopSlab NormalTopSlabForm
  NormalTopCoefficient NormalTopPullbackField NormalTopPullbackForm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalTopVolumeCoefficient.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation Z := (R_n R n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation DT := (@current_test_space R h2 n setT hV n).
Local Notation tval := (@current_test_value R h2 n setT hV n).
Local Notation ed := (@MultivectorDual.evaluation R Z n).
Local Notation he := (@coordinate_basisP R n).
Local Notation Omega := (map_slice_volume_form h2 n).

(** Source for [normal_top_volume_expansion]: every a in A^n(R^n) is
    a = <e_1 ^ ... ^ e_n, a> DY_1 ^ ... ^ DY_n, Federer 1.4.5, p. 19,
    as used for <e_1, ..., e_n, phi(x)> in 4.5.8, p. 482.  Supporting
    lemma. *)
Lemma normal_top_volume_expansion (a : A_m Z R^o n) :
  a = ed (@normal_top_unit_vector R n) a *: Omega.
Proof.
have hf : (fun i => one_form (dual_basis he i)) =
    @euclidean_coordinate_form R n.
  apply: funext => i; apply: one_hom_injective; apply: hom_ext => y.
  rewrite !one_homE one_formE (@normal_top_dual_coordinate R d).
  by rewrite /euclidean_coordinate_form one_formE.
have ha := top_covector_expansion h2 he a.
rewrite [in LHS]ha.
rewrite MultivectorDual.laws /normal_top_unit_vector.
congr (_ *: _).
by rewrite /map_slice_volume_form hf.
Qed.

(** Source for [normal_top_volume_coefficient]: phi(y) = f_phi(y) ^
    Omega for phi in D^n(R^n), f_phi(y) = <e_1 ^ ... ^ e_n, phi(y)>,
    Federer 4.5.8, p. 482, in the notation Phi ^ Omega of 4.3.2,
    p. 438.  Supporting lemma. *)
Lemma normal_top_volume_coefficient (phi : DT) (y : Z) :
  slice_scalar_volume_form h2 (@normal_top_coefficient R h2 n phi) y =
  tval phi y.
Proof.
rewrite /slice_scalar_volume_form /normal_top_coefficient.
by rewrite -normal_top_volume_expansion.
Qed.

End NormalTopVolumeCoefficient.
