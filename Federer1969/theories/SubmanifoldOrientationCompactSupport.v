(** Federer (1969), 4.1.31, pp. 389–391:
    the actual oriented Hausdorff current
    of a submanifold in a compact
    set is supported in that compact.
    Every original test outside the compact
    has zero value on the manifold,
    hence zero original pairing integral. *)
From mathcomp Require Import boolp all_boot all_order all_algebra
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  AlternatingForms AlternatingPairing CurrentCoefficientNorms CurrentSpaces
  CurrentSupportGeometry CurrentTestSupportValueZero SmoothCompactSet
  SubmanifoldOrientationCurrentUP HausdorffMeasure OpenSubspaceMeasure
  SubspaceBorelRegularMeasure MeasureUP MeasureIntegralUP MeasureIntegralUniqueness
  SummableRealFunctionUP LatticeL1ApproximationLaws.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [submanifold_orientation_current_compact_support]:
    the support inclusion used for the
    compact boundary manifold in the
    Gauss–Green argument of 4.1.31,
    p. 391. The actual all-test
    integral action suffices; no representation,
    finite mass or ambient closedness
    is added to this supporting statement. *)
Theorem submanifold_orientation_current_compact_support
    (R : realType) (h2 : (1+1 : R) != 0) n m
    (U : set (R_n R n))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R n)) U x)
    (B : set (R_n R n))
    (zeta : set_type (B : set (real_norm_metric_space
      (inner_norm_real_norm (@euclidean_inner_productP R n)))) ->
      real_norm_metric_space (@current_vector_mass_real_norm R h2 n m))
    (P : @current_space R h2 n U hU m)
    (hP : @is_submanifold_orientation_current R h2 n m U hU B zeta P)
    (K : smooth_compact_set
      (inner_norm_real_norm (@euclidean_inner_productP R n)) U)
    (hBK : B `<=` smooth_compact_carrier K) :
  @current_support R h2 n U hU m P `<=` smooth_compact_carrier K.
Proof.
pose X := R_n R n.
pose XT := real_norm_metric_space (inner_norm_real_norm (@euclidean_inner_productP R n)).
pose BT := [the topologicalType of set_type (B : set XT)].
pose H := @hausdorff_measure R XT m.
pose tau := @open_subspace_measure R XT B H.
have hTau := @subspace_image_measure_laws R XT B H
  (@hausdorff_measure_is_measure R XT m).
apply: (@current_support_compact_criterion R h2 n m U hU K P).2=>phi hSupport.
pose f := fun b : BT=>pairing (zeta b)
  (@current_test_value R h2 n U hU m phi (set_val b)).
have hFunction : f=(fun _ : BT=>0).
  apply: funext=>b.
  have hOutside : ~(U `\` smooth_compact_carrier K) (set_val b).
    move=>h; exact: h.2 (@hBK (set_val b) (set_valP b)).
  have hZero := @current_test_value_outside_support_bound R h2 n m U hU phi
    (U `\` smooth_compact_carrier K) hSupport (set_val b) hOutside.
  by rewrite /f hZero (bil0r (@pairing_bilinear R X R^o m)).
have hIntegral := hP phi.
change (is_measure_integral tau (real_total_integrand f)
  (@current_value R h2 n U hU m P phi)%:E) in hIntegral.
rewrite hFunction in hIntegral.
exact: EFin_inj (measure_integral_unique hIntegral (@real_total_zero_integral R BT tau hTau)).
Qed.
