(** Federer (1969), 4.5.8, p. 482: "We also see from 4.3.2 (1) that,
    for phi in D^n(R^n), T(phi) = [S restricted p^# phi](Y_{n+1})".
    For a flat n-current W on R^{n+1} and phi in D^n(R^n), the current
    W restricted p^# (f_phi ^ Omega) of 4.3.1, p. 435, entering 4.3.2
    (1), p. 438, is the classical contraction of W by the smooth form
    p^# phi (4.3.1, p. 435, since p is of class infinity), because
    f_phi ^ Omega = phi (NormalTopVolumeCoefficient.v).  Supplied proof
    detail; n = d + 1. *)
From mathcomp Require Import all_boot all_order all_algebra boolp functions
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormRegularity InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  AlternatingForms CurrentCoefficientNorms CurrentDomain CurrentSpaces
  CurrentContraction CurrentDegreeTransport FlatCurrentsUP LipschitzUP
  SmoothTestSpaces SmoothTestEvaluation SmoothFormPullbackUP
  SmoothFormPullbackSealed MapSliceDefinition MapSliceCurrent
  MapSliceSmoothContraction MapSliceBallForm SlicePropertiesIntegral
  NormalTopSlab NormalTopSlabForm NormalTopCoefficient NormalTopSliceBasic
  NormalTopPullbackField NormalTopPullbackForm NormalTopVolumeCoefficient.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section NormalTopSliceFormula.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable d : nat.
Local Notation n := d.+1.
Local Notation Z := (R_n R n).
Local Notation NZ := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hU := (@normal_top_whole_interior R n).
Local Notation hV := (@normal_top_base_interior R n).
Local Notation Full := (fun _ : Z => True).
Local Notation hFull := (fun (y : Z) (_ : True) => norm_full_domain_interior
  NZ y).
Local Notation DT := (@current_test_space R h2 n setT hV n).
Local Notation DY := (@current_test_space R h2 n Full hFull n).
Local Notation C m := (@current_space R h2 (n + 1) setT hU m).
Local Notation p := (@normal_top_projection R n).
Local Notation hp := (@normal_top_projection_lipschitz R n).
Local Notation hpc := (@normal_top_projection_class R d).

(** Source for [normal_top_full_test]: a test form phi in D^n(R^n) is
    also a test form for the full domain R^n in the notation of 4.3.1,
    p. 435 (the two descriptions of the open set R^n differ only in
    the proof that it is open), as used in Federer 4.5.8, p. 482.
    Supporting lemma. *)
Lemma normal_top_full_test (phi : DT) : exists phi' : DY, forall y : Z,
  @current_test_value R h2 n Full hFull n phi' y =
  @current_test_value R h2 n setT hV n phi y.
Proof.
have e : hV = hFull by exact: Prop_irrelevance.
pose P h := exists phi' : @current_test_space R h2 n setT h n,
  forall y, @current_test_value R h2 n setT h n phi' y =
    @current_test_value R h2 n setT hV n phi y.
have hP : P hV by exists phi.
by rewrite e in hP.
Qed.

(** Source for [normal_top_slice_form_contraction]: for W in F_n(R^{n+1})
    and phi in D^n(R^n), W restricted p^# (f_phi ^ Omega) of 4.3.1,
    p. 435, with f_phi = <e_1 ^ ... ^ e_n, phi>, is the contraction of
    W by the smooth form p^# phi (4.3.1, p. 435, f of class infinity),
    as used for "T(phi) = [S restricted p^# phi](Y_{n+1})" in Federer
    4.5.8, p. 482.  Supporting lemma. *)
Lemma normal_top_slice_form_contraction (W : C (0 + n))
    (hW : @is_flat_current R h2 (n + 1) (0 + n) setT hU W) (phi : DT)
    (phi' : DY) :
  (forall y, @current_test_value R h2 n Full hFull n phi' y =
    @current_test_value R h2 n setT hV n phi y) ->
  @map_slice_form_contraction R h2 (n + 1) n 0 setT hU p hp W hW
    (slice_scalar_volume_form h2 (@normal_top_coefficient R h2 n phi)) =
  @current_contraction R h2 (n + 1) n 0 setT hU
    (@SmoothFormPullback.operator R h2 (n + 1) n n setT Full hU hFull p
      (fun (x : R_n R (n + 1)) (_ : setT x) => I) hpc
      (smooth_test_inclusion (@current_smooth_space_laws R h2 n Full hFull n)
        phi'))
    (@current_degree_transport R h2 (n + 1) setT hU (0 + n) (n + 0)
      (addnC 0 n) W).
Proof.
move=> hphi.
have -> : slice_scalar_volume_form h2 (@normal_top_coefficient R h2 n phi) =
    @current_test_value R h2 n Full hFull n phi'.
  by apply: funext => y; rewrite normal_top_volume_coefficient hphi.
exact: (@federer_4_3_1_smooth_contraction R h2 (n + 1) n 0 setT hU p hp hpc
  W hW phi').
Qed.

End NormalTopSliceFormula.
