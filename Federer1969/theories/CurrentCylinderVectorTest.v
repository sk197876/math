(** Federer (1969), 4.3.15, p. 455. The exterior products
    with the constant gradient of the height function use
    the right interior from 4.1.7, pp. 355–356. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals topology.
From Federer Require Import Hom TensorUP Bilinear RealNormUP NormMetric NormDifferentialUP
  NormRegularity NormOpenDomainLaws NormOpenPreimage InnerNorm HilbertFormCompactness
  GrassmannAbbreviations EuclideanInnerProduct EuclideanOneCoordinate EuclideanOneNormDifferential
  EuclideanAdditiveGroup MetricClosedBalls CoveringFamilyUP
  GradedComponents ExteriorAlgebra ExteriorGrading ExteriorPowers ExteriorHomogeneousProducts
  AlternatingForms AlternatingPairing AlternatingSum HomogeneousSum ComassWedgeSymmetry
  OneFormIdentification AlternatingProduct ScalarCoefficients CurrentInteriorPairing CurrentVectorFormInterior
  InteriorDecomposition LeftInterior LeftInteriorHom OneCovectorInterior CurrentPositiveInteriorPairing
  CurrentSpaces CurrentEvaluation CurrentDegreeTransport CurrentPositiveContraction
  CurrentConstantFields CurrentVectorSpaces CurrentVectorProduct CurrentTestVectorInterior
  CurrentVectorInteriorSupport CurrentTranslations CurrentSupportGeometry CurrentSupportAgreement
  CurrentWholeSupportClosed CurrentCylinderMaps SmoothTestEvaluation.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentCylinderVectorTest.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation X d := (R_n R d).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation M d := (real_norm_metric_space (hN d)).
Local Notation U d := (fun _ : X d => True).
Local Notation hU d := (fun (x : X d) (_ : True) =>
  @norm_full_domain_interior R (X d) (N d) x).
Local Notation C j := (@current_space R h2 n (U n) (hU n) j).
Local Notation DT j := (@current_test_space R h2 n (U n) (hU n) j).
Local Notation hE j := (@current_smooth_space_laws R h2 n (U n) (hU n) j).
Local Notation v j := (@current_test_value R h2 n (U n) (hU n) j).
Local Notation atX j := (@current_value R h2 n (U n) (hU n) j).
Local Notation spt j := (@current_support R h2 n (U n) (hU n) j).
Local Notation d := (1+k)%N.
Local Notation m := (k+1)%N.
Variable u : X n.
Local Notation uu := (exterior_first_inclusion (X n) u).
Local Notation uf := (@current_constant_vector R h2 n (U n) (hU n) 1 uu).
Local Notation F := (@current_cylinder_height_map R n u).
Local Notation f := (@current_cylinder_height R n u).

(** Source for [current_cylinder_covector]: df in Federer
    4.3.15, p. 455, has the constant coefficient u dot dx. *)
Definition current_cylinder_covector : A_m (X n) R^o 1 :=
  one_form (@current_cylinder_height_covector R n u).

(** Source for [current_cylinder_vector_test]: the original
    right interior by grad f in Federer 4.3.15, p. 455,
    is the smooth operation of 4.1.7, p. 355. *)
Definition current_cylinder_vector_test : Hom (DT d) (DT k) :=
  @current_test_vector_interior R h2 n 1 k (U n) (hU n) uf.

(** Source for [current_cylinder_vector_product]: Q wedge
    grad f in Federer 4.3.15, p. 455, using 4.1.7, pp. 355–356. *)
Definition current_cylinder_vector_product : Hom (C k) (C d) :=
  @current_vector_product R h2 n 1 k (U n) (hU n) uf.

Lemma current_cylinder_vector_test_value (phi : DT d) x :
  v k (current_cylinder_vector_test phi) x = current_vector_form_interior uu (v d phi x).
Proof.
by rewrite /current_cylinder_vector_test current_test_vector_interior_values //
  current_constant_vector_values.
Qed.

Lemma current_cylinder_vector_test_support (phi : DT d) :
  @current_test_support R h2 n k (U n) (hU n) (current_cylinder_vector_test phi) `<=`
  @current_test_support R h2 n d (U n) (hU n) phi.
Proof. exact: current_test_vector_interior_support. Qed.

(** The vector product in Federer 4.3.15, p. 455, is
    supported in the same section by the support theorem
    of 4.1.7, pp. 355–359. *)
Lemma current_cylinder_vector_product_support (Q : C k) :
  spt d (current_cylinder_vector_product Q) `<=` spt k Q.
Proof.
pose W := ~` spt k Q.
have hW := closed_openC (@current_whole_support_closed R h2 n k (hU n) Q).
have hSupp := @current_support_difference_agreement R h2 n d (U n) (hU n)
    (current_cylinder_vector_product Q) 0 W hW.
have hAgree phi : @current_test_support R h2 n d (U n) (hU n) phi `<=` W ->
    atX d (current_cylinder_vector_product Q) phi = atX d 0 phi.
  move=> hPhi; rewrite /current_cylinder_vector_product current_vector_product_evaluation
    linear0 hom_zeroE.
  apply: current_test_disjoint_support_zero=> x hx hV.
  have hOn := hPhi x (@current_cylinder_vector_test_support phi x hV).
  exact: hOn hx.
move=> x hx; apply: contrapT=> hOff.
have h := hSupp hAgree x.
rewrite subr0 in h.
exact: (h hx).2 hOff.
Qed.

(** Translations commute with the constant vector operation
    in Federer 4.3.15, p. 455, by the translated test action
    of 4.1.18, p. 374. *)
Lemma current_cylinder_vector_translated_action (Q : C k) t (phi : DT d) :
  atX d (@current_translation_pushforward R h2 n d (t*:u)
    (current_cylinder_vector_product Q)) phi =
  atX k (@current_translation_pushforward R h2 n k (t*:u) Q)
    (current_cylinder_vector_test phi).
Proof.
rewrite !current_translation_pushforward_action /current_cylinder_vector_product
  current_vector_product_evaluation.
congr (atX k Q _).
apply: (smooth_test_values_extensional (hE k))=> x _.
change (v k (current_cylinder_vector_test (@current_translation_test R h2 n d (t*:u) phi)) x =
  v k (@current_translation_test R h2 n k (t*:u) (current_cylinder_vector_test phi)) x).
by rewrite !current_cylinder_vector_test_value !current_translation_test_values
  current_cylinder_vector_test_value.
Qed.

(** A neighbourhood of the fibre that lies within the
    closed strip used in Federer 4.3.15, p. 455. *)
Lemma current_cylinder_height_open_strip b :
  @open (M n) [set x | `|f x| < b].
Proof.
pose B := @metric_open_ball R (M 1) 0 b.
have hPre := @norm_class_zero_open_preimage R (X n) (X 1)
  (N n) (N 1) (hN n) (hN 1) (U n) B F
  (norm_class_continuous ((@current_cylinder_height_smooth R n u) 0%N))
  (@metric_open_ball_open R (M 1) 0 b).
have e : [set x : M n | `|f x| < b] = (U n) `&` (F @^-1` B).
  apply: funext=> x; apply: propext.
  have hNorm : mdist (0 : M 1) (F x) = `|f x|.
    rewrite real_norm_metric_distanceE sub0r inner_normN.
    change (N 1 (@euclidean_one_embed R (f x)) = `|f x|).
    by rewrite euclidean_one_norm_coordinate /euclidean_one_embed ffunE.
  rewrite /B /metric_open_ball /preimage /setI /= hNorm.
  split; first by move=> hx; split.
  by move=> [_ hx].
by rewrite e.
Qed.

Local Lemma cylinder_pairing_include j (eta : exterior_power (X n) j)
    (phi : A_m (X n) R^o j) :
  pairing eta phi = form_include phi (component_val eta).
Proof. by rewrite /form_include homogeneous_includeE pairing_form_homogeneous. Qed.

(** The sign in the second product of Federer 4.3.15,
    p. 455, is the graded commutativity of 1.3.1, p. 14,
    paired using the right interior of 1.5.1, pp. 21–22. *)
Lemma current_cylinder_left_pairing (eta : exterior_power (X n) k)
    (phi : A_m (X n) R^o d) :
  pairing (exterior_product uu eta) phi =
    (-1)^+k * pairing eta (current_vector_form_interior uu phi).
Proof.
rewrite !cylinder_pairing_include exterior_productE current_vector_form_interior_include.
have h := @exterior_anticommutative R (X n) 1 k (component_val uu)
  (component_val eta) (component_homogeneous uu) (component_homogeneous eta).
by rewrite h mul1n linearZ.
Qed.

(** Federer 4.3.15, p. 455, by the reconstruction identity
    of 1.5.3, p. 23. If u belongs to the orientation plane,
    contracting by df and adjoining u recovers the original
    coefficient. The adjoint test uses the right interior. *)
Lemma current_cylinder_axial_test_pairing (eta : exterior_power (X n) m)
    (phi : A_m (X n) R^o d) :
  N n u = 1 -> exterior_product uu eta = 0 ->
  pairing eta (form_reindex (addnC 1 k) phi) =
    (-1)^+k * form_include (form_wedge h2 (scalar_bilinear R)
      current_cylinder_covector (current_vector_form_interior uu phi)) (component_val eta).
Proof.
move=> hu hTang.
pose alpha := current_cylinder_covector.
pose w := exterior_reindex (addn1 k) eta.
have hw : component_val w = component_val eta by rewrite /w exterior_reindexE.
have hAu : one_hom alpha u = 1.
  rewrite /alpha /current_cylinder_covector one_formK.
  change ((@euclidean_inner_product R n) u u = 1).
  by rewrite -(@inner_norm_sqr R (X n) (@euclidean_inner_product R n)
    (@euclidean_inner_productP R n) u) hu expr1n.
have hW : v_wedge u w = 0.
  apply: val_inj.
  change (component_val (v_wedge u w) = component_val (0 : exterior_power (X n) k.+2)).
  have hZero := congr1 (fun v => component_val v) hTang.
  rewrite exterior_productE linear0 first_inclusion_val in hZero.
  by rewrite v_wedgeE hw linear0 hZero.
have hD := @dual_interior_decomposition R h2 (X n) u alpha hAu k w.
have hZero : left_alpha h2 alpha (0 : exterior_power (X n) k.+2) = 0.
  apply: val_inj.
  change (component_val (left_alpha h2 alpha (0 : exterior_power (X n) k.+2)) =
    component_val (0 : exterior_power (X n) k.+1)).
  by rewrite left_alphaE !linear0 (bil0l (@left_interior_hom_bilinear R h2 (X n))).
have hAlpha : left_alpha h2 alpha w = positive_one_covector_interior h2 w alpha.
  apply: val_inj.
  change (component_val (left_alpha h2 alpha w) =
    component_val (positive_one_covector_interior h2 w alpha)).
  by rewrite left_alphaE positive_one_covector_interior_value.
rewrite hW hZero add0r hAlpha in hD.
pose z := positive_one_covector_interior h2 w alpha.
have hZ := @current_cylinder_left_pairing z phi.
rewrite (@current_positive_interior_pairing R h2 (X n) k w alpha
  (current_vector_form_interior uu phi)) hw in hZ.
rewrite cylinder_pairing_include form_reindex_include.
rewrite cylinder_pairing_include exterior_productE first_inclusion_val
  -v_wedgeE -hD hw in hZ.
exact hZ.
Qed.
End CurrentCylinderVectorTest.
