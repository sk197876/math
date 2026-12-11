(** Federer (1969), 4.2.13, p. 410, modulo nu in 4.2.26, p. 431.
    A positive-level image of a rectifiable source supported in the
    compact tube has modular mass bounded by the tube image measure. *)
From mathcomp Require Import all_boot all_order all_algebra functions boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct InnerMetric CurrentSpaces CurrentSupportGeometry
  CurrentOpenRestriction CurrentFlatLipschitzPushforwardSealed
  RectifiableCurrentPushforward FlatCurrentsUP IntegralCurrentClassesUP
  RectifiableCurrentBasic AdmissibleDeformationUP AdmissibleDeformationImage
  AdmissibleDeformationImageMass HausdorffMeasure IsotropyGroupTopology
  FlatChainsModNuMass NormalTopCoefficient NuDeformationRectifiableImageCutoffs
  NuDeformationIntegralGeometricCarrier.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section NuGeometricNearImage.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n m nu : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space
  (inner_norm_real_norm (@euclidean_inner_productP R n))).
Local Notation ET := (inner_metric_space (@euclidean_inner_productP R n)).
Local Notation Full := (@setT X).
Local Notation hFull := (fun (x : X) (_ : True) =>
  @norm_full_domain_interior R X NX x).
Local Notation C := (@current_space R h2 n Full hFull m).
Local Notation spt := (@current_support R h2 n Full hFull m).
Local Notation rect := (@is_rectifiable_current R h2 n Full hFull m).
Local Notation Mnu := (@nu_mass R h2 n Full hFull nu m).
Local Notation H := (@hausdorff_measure R ET m).
Variable u : X -> R.
Hypothesis hu : is_admissible_weight u.
Variable f : X -> X.
Hypothesis hf : is_admissible_function u f.
Local Notation W := (admissible_domain u).
Local Notation hW := (@admissible_domain_interior R n u hu).
Local Notation image := (@admissible_image R h2 n n u hu f hf m).
Local Notation trace P := (@current_open_restriction R h2 n m W Full
  hW hFull (fun _ _ => Logic.I) P).

(** Source for [nu_deformation_integral_geometric_rectifiable_image]:
    the 4.1.24 Lipschitz rectifiable image property on the admissible
    domain, as in Federer 4.2.2, p. 397 and 4.2.26, p. 431. *)
Lemma nu_deformation_integral_geometric_rectifiable_image (P : C) :
  rect P -> spt P `<=` W -> rect (image P).
Proof.
move=> hP hS.
have [J hJ] := @nu_admissible_rectifiable_open_trace R h2 n m u hu P hP hS.
have hFlat : @is_flat_current R h2 n m W hW (trace P).
  exists J; exact: rectifiable_current_flat_supported hJ.
rewrite (admissible_image_value hf hFlat).
eexists; exact: (@rectifiable_current_lipschitz_pushforward R h2 n n m
  W Full hW hFull f (fun _ _ => Logic.I)
  (@admissible_function_local R n n u f hf) J _ hFlat hJ).
Qed.

(** Source for [nu_deformation_integral_geometric_near_image_mass]:
    the small tubular approximation to the zero image in Federer
    4.2.13, p. 410, using the representative bound in 4.2.26, p. 430. *)
Lemma nu_deformation_integral_geometric_near_image_mass (P : C)
    (D : set XT) :
  (0 < nu)%N -> rect P -> spt P `<=` D -> D `<=` W ->
  @closed XT (f @` D) -> (Mnu (image P) <= ((nu%:R / 2)%R)%:E * H (f @` D))%E.
Proof.
move=> hNu hP hPD hDW hC.
have hSW : spt P `<=` W := subset_trans hPD hDW.
have [J hJ] := @nu_admissible_rectifiable_open_trace R h2 n m u hu P hP hSW.
have hFlat : @is_flat_current R h2 n m W hW (trace P).
  exists J; exact: rectifiable_current_flat_supported hJ.
have hR := nu_deformation_integral_geometric_rectifiable_image hP hSW.
have hI : spt (image P) `<=` f @` D.
  move=> y /(admissible_image_support hFlat) [x [_ hx] <-].
  by exists x=> //; exact: hPD.
have hBound Q (hQ : rect Q) : spt Q `<=` f @` D ->
    (Mnu Q <= ((nu%:R / 2)%R)%:E * H (f @` D))%E.
  move: Q hQ; rewrite (Prop_irrelevance hFull (@normal_top_base_interior R n)).
  move=> Q hQ hQD.
  exact: (@nu_deformation_integral_geometric_support_mass R h2 n m nu
    Q (f @` D) hNu hQ hC hQD).
exact: hBound hR hI.
Qed.
End NuGeometricNearImage.
