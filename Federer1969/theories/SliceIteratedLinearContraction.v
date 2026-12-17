(** Federer (1969), 4.3.5, p. 442: the contraction identity for
    linear joint maps and compact smooth factor forms. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormOpenDomainLaws InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanBlockLinearMaps
  AlternatingDual AlternatingProduct ScalarCoefficients FormPullbackProduct DifferentialFormPullbackLaws
  CurrentSpaces CurrentDegreeTransport CurrentContraction CurrentPointEvaluation
  CurrentEuclideanLinearSmooth SmoothTestSpaces SmoothFormPullbackUP
  SmoothFormPullbackSealed FlatCurrentsUP MapSliceImage MapSliceCurrent
  MapSliceSmoothContraction MapSliceSmoothLimit SliceIteratedProductForm
  SliceIteratedSmoothAlgebra.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Local Open Scope ring_scope.

(** Source for [slice_iterated_linear_pullback_value]: the
    pointwise pullback in the smooth contraction identity of
    Federer 4.3.5, p. 442, for a linear map, by 4.1.6, p. 354,
    and 3.1.1(3), p. 210. Supporting lemma. *)
Local Lemma slice_iterated_linear_pullback_value (R : realType)
    (h2 : (1 + 1 : R) != 0) N d m
    (U : set (R_n R N))
    (hU : forall x, U x ->
      norm_domain_interior (inner_norm (@euclidean_inner_productP R N)) U x)
    (f : Hom (R_n R N) (R_n R d)) :
  let V := fun _ : R_n R d => True in
  let hV := fun (x : R_n R d) (_ : True) =>
    @norm_full_domain_interior R (R_n R d)
      (inner_norm (@euclidean_inner_productP R d)) x in
  let Ein := @current_smooth_space R h2 d V hV m in
  let eIn := @current_smooth_value R h2 d V hV m in
  let eOut := @current_smooth_value R h2 N U hU m in
  forall (phi : Ein) x, U x ->
  eOut (@SmoothFormPullback.operator R h2 N d m U V hU hV f
    (fun _ _ => Logic.I) (current_euclidean_linear_smooth f hU) phi) x =
  A_m_dual (hom_as_linear f) (eIn phi (f x)).
Proof.
move=> V hV Ein eIn eOut phi x hx.
apply: (@smooth_form_pullback_values R N d m U V Ein
  (@current_smooth_space R h2 N U hU m) eIn eOut f _
  (@SmoothFormPullback.laws R h2 N d m U V hU hV f (fun _ _ => Logic.I)
    (current_euclidean_linear_smooth f hU)) phi x f hx).
exact: (@current_euclidean_linear_differential R N d f U hU x hx).
Qed.

Section SliceIteratedLinearContraction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables N n v k : nat.
Local Notation X d := (R_n R d).
Local Notation Norm d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation Full d := (fun _ : X d => True).
Local Notation hFull d := (fun (x : X d) (_ : True) =>
  @norm_full_domain_interior R (X d) (Norm d) x).
Variable U : set (X N).
Hypothesis hU : forall x, U x -> norm_domain_interior (Norm N) U x.
Variable h : Hom (X N) (X (n + v)).
Local Notation p := (@euclidean_first_block_map R n v).
Local Notation q := (@euclidean_last_block_map R n v).
Local Notation f := (hom_comp p h).
Local Notation g := (hom_comp q h).
Local Notation smooth s := (current_euclidean_linear_smooth s hU).
Local Notation lip s := (map_slice_smooth_local_lipschitz (smooth s)).
Local Notation C d := (@current_space R h2 N U hU d).
Local Notation flat d := (@is_flat_current R h2 N d U hU).
Local Notation tr a b := (@current_degree_transport R h2 N U hU a b).
Local Notation D d := (@current_test_space R h2 d (Full d) (hFull d) d).
Local Notation tv d := (@current_test_value R h2 d (Full d) (hFull d) d).
Local Notation eT d := (@current_smooth_space_laws R h2 d (Full d) (hFull d) d).
Local Notation inc d := (smooth_test_inclusion (eT d)).
Local Notation pull d s := (@SmoothFormPullback.operator R h2 N d d U
  (Full d) hU (hFull d) s%function (fun _ _ => Logic.I) (smooth s%function)).
Local Notation Ctr d j s T hT := (@map_slice_form_contraction R h2
  N d j U hU s%function (lip s%function) T hT).

(** Source for [slice_iterated_degree]: the two projections slice in
    the order n followed by v, while the joint target has dimension
    n+v. Supporting identification of the input degrees for Federer
    4.3.5, p. 442. *)
Lemma slice_iterated_degree : (k + v + n = k + (n + v))%N.
Proof. by rewrite -addnA (addnC v n). Qed.

(** Source for [slice_iterated_linear_contraction]: the smooth
    contraction identity on p. 442 of Federer 4.3.5, for the case
    of a linear block map. The target product is a compact test
    form with the exact ordered pullback wedge values. *)
Lemma slice_iterated_linear_contraction (T : C (k + v + n))
    (hT : flat (k + v + n) T)
    (eta : D n) (zeta : D v) (omega : D (n + v))
    (hOmega : tv (n + v) omega =
      slice_iterated_block_form h2 (tv n eta) (tv v zeta))
    (hS : flat (k + v) (Ctr n (k + v) f T hT (tv n eta))) :
  Ctr v k g (Ctr n (k + v) f T hT (tv n eta)) hS (tv v zeta) =
  Ctr (n + v) k h
    (tr (k + v + n) (k + (n + v)) slice_iterated_degree T)
    (map_slice_flat_degree_transport slice_iterated_degree hT)
    (tv (n + v) omega).
Proof.
rewrite (@federer_4_3_1_smooth_contraction R h2 N v k U hU g (lip g) (smooth g) _ hS zeta)
  (@federer_4_3_1_smooth_contraction R h2 N n (k + v) U hU f (lip f) (smooth f) T hT eta)
  (@federer_4_3_1_smooth_contraction R h2 N (n + v) k U hU h (lip h) (smooth h) _ _ omega).
rewrite slice_iterated_transport_contraction !slice_iterated_transport_trans.
rewrite -(@slice_iterated_smooth_contraction R h2 N U hU n v k
  (pull n f (inc n eta)) (pull v g (inc v zeta)) (pull (n + v) h (inc (n + v) omega)));
  last first.
  move=> x hx.
  rewrite !slice_iterated_linear_pullback_value //.
  change (A_m_dual (hom_as_linear h) (tv (n + v) omega (h x)) =
    form_wedge h2 (@scalar_bilinear R)
      (A_m_dual (hom_as_linear f) (tv n eta (f x)))
      (A_m_dual (hom_as_linear g) (tv v zeta (g x)))).
  rewrite hOmega /slice_iterated_block_form !original_linear_pullback_composition !hom_compE.
  exact: form_pullback_product.
rewrite slice_iterated_transport_trans.
congr (@current_contraction R h2 N v k U hU (pull v g (inc v zeta))
  (@current_contraction R h2 N n (v + k) U hU (pull n f (inc n eta)) _)).
have hDegrees : etrans (addnC (k + v) n) (congr1 (addn n) (addnC k v)) =
    etrans (etrans slice_iterated_degree (addnC k (n + v))) (esym (addnA n v k)).
  exact: eq_irrelevance.
by rewrite hDegrees.
Qed.

End SliceIteratedLinearContraction.
