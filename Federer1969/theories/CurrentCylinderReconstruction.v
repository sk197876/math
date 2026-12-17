(** Federer (1969), 4.3.15, p. 455. A cylinder is recovered
    by averaging its height cutoff of scalar integral one. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom TensorUP Bilinear RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanOneCoordinate EuclideanCartesianMap EuclideanAdditiveGroup EuclideanLebesgueDimensions InnerMetric
  EuclideanReflectionTranslation AlternatingZero AlternatingPairing ZeroFormScalarProduct
  CurrentSpaces CurrentEvaluation CurrentCartesianDomain CurrentCartesianSliceSealed CurrentCartesianProductAction
  CurrentTestFormProduct CurrentContraction CurrentTranslations
  CurrentCylinderMaps CurrentOrientedCylinder CurrentCylinderProductFubini
  CurrentCylinderAverage CurrentCylinderCutoff CurrentCylinderMixedTest
  SmoothTestEvaluation MeasureIntegralUP MeasureIntegralUniqueness MeasureIntegralGraphEquivalence
  MeasurePushforward PartialFunctionPrecomposition InjectivePushforwardIntegral CovariantMeasureImage
  SummableRealFunctionUP SummableRealArithmetic.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

(** Source for [current_cylinder_time_integral_reflected]:
    the reflected time shift in the second assertion of
    Federer 4.3.15, p. 455, preserves L^1 by 2.7.16,
    pp. 134–135, and 2.4.18, p. 90. *)
Lemma current_cylinder_time_integral_reflected (R : realType)
    (c : R_n R 1 -> R) (a : R_n R 1) (b : R) :
  is_measure_integral (@euclidean_lebesgue_measure R 1)
    (real_total_integrand c) b%:E ->
  is_measure_integral (@euclidean_lebesgue_measure R 1)
    (real_total_integrand (fun z => c (a-z))) b%:E.
Proof.
move=> hC.
pose Y := inner_metric_space (@euclidean_inner_productP R 1).
pose Leb := @euclidean_lebesgue_measure R 1.
pose f := fun z : Y => a-z.
have h := (@injective_pushforward_integral_iff R Y Y Leb
  (euclidean_lebesgue_is_measure R 1) f (real_total_integrand c)
  (can_inj (@euclidean_reflection_translation_involutive R 1 a)) b%:E).2.
rewrite (@euclidean_reflection_translation_measure R 1 a) in h.
have hI := h hC.
apply: (measure_integral_graph_equivalent _ hI)=> z w.
exact: (@precompose_total_integrand_graph R Y Y f c z w).
Qed.

Section CurrentCylinderReconstruction.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n j : nat.
Local Notation X d := (R_n R d).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation U d := (fun _ : X d => True).
Local Notation hU d := (fun (x : X d) (_ : True) =>
  @norm_full_domain_interior R (X d) (N d) x).
Local Notation AB := (@euclidean_cartesian_set R 1 n (U 1) (U n)).
Local Notation hAB := (@current_cartesian_domain_open R 1 n (U 1) (U n)
  (hU 1) (hU n)).
Local Notation C := (@current_space R h2 n (U n) (hU n) j).
Local Notation DT d m := (@current_test_space R h2 d (U d) (hU d) m).
Local Notation hE d m := (@current_smooth_space_laws R h2 d (U d) (hU d) m).
Local Notation evX d m := (@current_smooth_value R h2 d (U d) (hU d) m).
Local Notation valD d m := (@current_test_value R h2 d (U d) (hU d) m).
Local Notation atX := (@current_value R h2 n (U n) (hU n) j).
Local Notation LebC := (@current_cylinder_time_measure R h2).
Local Notation Leb := (@euclidean_lebesgue_measure R 1).
Local Notation tcoord := (@euclidean_one_project R).
Variable u : X n.
Local Notation f := (@current_cylinder_height R n u).
Local Notation F := (@current_cylinder_height_map R n u).
Local Notation tau a := (@euclidean_translation R n (a*:u)).
Local Notation PushTau a := (@current_translation_pushforward R h2 n j (a*:u)).
Local Notation TestTau a := (@current_translation_test R h2 n j (a*:u)).
Local Notation Cylinder := (@is_oriented_current_cylinder R h2 n j u).
Variable psi : DT 1 0.
Local Notation alpha := (@current_cylinder_cutoff_form R h2 n u psi).
Local Notation Cut := (@current_cylinder_cutoff_current R h2 n j u psi).
Local Notation hCut T := (@current_cylinder_cutoff_bounded R h2 n j u psi T).
Local Notation c z := (zero_form_value (valD 1 0 psi z)).
Local Notation Param z theta := (@current_cylinder_parameter_test R h2 n j z theta).
Local Notation SumTest := (@CartesianSlice.value R h2 1 n 0 j
  (U 1) (U n) (hU 1) (hU n) LebC).

(** Source for [federer_4_3_15_reconstruction]: the second
    assertion of Federer 4.3.15, p. 455. Combine the two
    Cartesian test actions of 4.1.8, p. 360, with
    translation invariance and the unit integral of psi. *)
Theorem federer_4_3_15_reconstruction (T : C) (hT : Cylinder T) :
  is_measure_integral Leb (real_total_integrand (fun z => c z)) (1 : R)%:E ->
  T = @current_cylinder_average R h2 n j u hT.1 (Cut T) (hCut T).
Proof.
move=> hPsi.
apply: (@current_values_extensional R h2 n j (U n) (hU n))=> phi.
have [theta hTheta] := @current_cylinder_mixed_test R h2 n j u psi phi.
have hSum : SumTest theta = phi.
  apply: (smooth_test_values_extensional (hE n j))=> x _.
  change (valD n j (SumTest theta) x = valD n j phi x).
  apply: pairing_ext=> eta.
  have hTime := @current_cylinder_product_integrated_test R h2 n j theta x eta.
  have hRef := @current_cylinder_time_integral_reflected R
    (fun z => c z) (F x) 1 hPsi.
  have hScale := @real_total_integral_scale R (X 1) Leb
    (euclidean_lebesgue_is_measure R 1) (fun z => c (F x-z)) 1
    (pairing eta (valD n j phi x)) hRef.
  rewrite mulr1 in hScale.
  have hf z : pairing eta (valD n j (Param z theta) x) =
      pairing eta (valD n j phi x) * c (F x-z).
    by rewrite hTheta (bilZr (@pairing_bilinear R (X n) R^o j)) mulrC.
  rewrite (funext hf) in hTime.
  exact: EFin_inj (measure_integral_unique hTime hScale).
have hShift z x : F (tau (tcoord z) x) = z+F x.
  apply/ffunP=> i.
  have hZ : z i = tcoord z.
    by rewrite /euclidean_one_project (ord1 i).
  change ((@euclidean_one_embed R (f (tcoord z*:u+x))) i =
    (z+@euclidean_one_embed R (f x)) i).
  rewrite /euclidean_one_embed !ffunE hZ.
  exact: (@current_cylinder_height_addition R n u hT.1 (tcoord z) x).
have hAct z : atX (PushTau (tcoord z) (Cut T)) phi = atX T (Param z theta).
  rewrite current_translation_pushforward_action /current_cylinder_cutoff_current
    current_contraction_evaluation.
  have hPr : @current_test_form_product R h2 n 0 j (U n) (hU n) alpha
      (TestTau (tcoord z) phi) = TestTau (tcoord z) (Param z theta).
    apply: (smooth_test_values_extensional (hE n j))=> x _.
    change (valD n j (@current_test_form_product R h2 n 0 j (U n) (hU n) alpha
      (TestTau (tcoord z) phi)) x = valD n j (TestTau (tcoord z) (Param z theta)) x).
    rewrite (@current_test_form_product_values R h2 n 0 j (U n) (hU n)
      alpha (TestTau (tcoord z) phi) x Logic.I).
    rewrite -{1}(zero_form_valueK (evX n 0 alpha x)) original_zero_form_wedge_scalar
      (@current_cylinder_cutoff_form_value R h2 n u psi x)
      !current_translation_test_values hTheta hShift.
    by rewrite [z+F x]addrC addrK.
  by rewrite hPr -current_translation_pushforward_action hT.2.
have hProduct := @current_cylinder_product_time_integral R h2 n j T theta.
rewrite current_cartesian_product_action hSum in hProduct.
have hAvg := @current_cylinder_average_action R h2 n j u hT.1 (Cut T) (hCut T) phi.
rewrite (funext hAct) in hAvg.
exact: EFin_inj (measure_integral_unique hProduct hAvg).
Qed.
End CurrentCylinderReconstruction.
