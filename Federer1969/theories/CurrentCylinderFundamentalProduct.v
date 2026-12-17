(** Federer (1969), 4.3.15, p. 455. The oriented whole time
    product equals the signed scalar time product of the
    section wedged with the constant axial vector. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom TensorUP Bilinear RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanOneCoordinate EuclideanBlockCoordinates EuclideanBlockLinearMaps EuclideanCartesianMap
  EuclideanAdditiveGroup FiniteCoordinates EuclideanLebesgueDimensions
  GradedComponents ExteriorAlgebra ExteriorGrading ExteriorPowers FiniteExteriorPowers ExteriorMaps ExteriorMapScaling
  ExteriorHomogeneousProducts ExteriorDegreeOneNorm CurrentZeroDegreeExteriorLaws
  AlternatingForms AlternatingDual AlternatingPairing
  CurrentSpaces CurrentEvaluation CurrentPointEvaluation CurrentDiracDensity CurrentCartesianDomain
  CurrentCartesianPointInclusion CurrentCartesianProductSealed CurrentCartesianProductAction
  CurrentCartesianSliceSealed CurrentCartesianSliceTestSealed CurrentCartesianSupportUpper
  CurrentCartesianSliceTestPairing CurrentCartesianVectorProduct
  CurrentConstantDensity EuclideanFundamentalCurrent CurrentMapDifferential
  CurrentTranslationHomotopy CurrentTranslationDifferentials CurrentHomotopyUP
  CurrentHomotopyExteriorDifferential CurrentHomotopySliceDifferential CurrentProperSupport
  CurrentPushforwardUP CurrentPushforwardSealed CurrentSupportAgreement CurrentTestNearSupportAgreement
  CurrentVectorProduct SmoothTestSpaces SmoothTestEvaluation SmoothFormPullbackUP SmoothFormPullbackSealed
  MeasureIntegralUP MeasureIntegralUniqueness SummableRealFunctionUP SummableRealArithmetic
  CurrentCylinderMaps CurrentCylinderProper CurrentCylinderProductFubini CurrentCylinderAverage
  CurrentCylinderVectorTest.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentCylinderFundamentalProduct.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables n k : nat.
Local Notation X j := (R_n R j).
Local Notation N j := (inner_norm (@euclidean_inner_productP R j)).
Local Notation hN j := (inner_norm_real_norm (@euclidean_inner_productP R j)).
Local Notation M j := (real_norm_metric_space (hN j)).
Local Notation U j := (fun _ : X j => True).
Local Notation hU j := (fun (x : X j) (_ : True) =>
  @norm_full_domain_interior R (X j) (N j) x).
Local Notation C j := (@current_space R h2 n (U n) (hU n) j).
Local Notation D j m := (@current_test_space R h2 j (U j) (hU j) m).
Local Notation atX d := (@current_value R h2 n (U n) (hU n) d).
Local Notation vX j d := (@current_test_value R h2 j (U j) (hU j) d).
Local Notation spt j := (@current_support R h2 n (U n) (hU n) j).
Local Notation W j d := (@current_smooth_space R h2 j (U j) (hU j) d).
Local Notation ev j d := (@current_smooth_value R h2 j (U j) (hU j) d).
Local Notation hE j d := (@current_smooth_space_laws R h2 j (U j) (hU j) d).
Local Notation Z := (X n.+1).
Local Notation AB := (@euclidean_cartesian_set R 1 n (U 1) (U n)).
Local Notation hAB := (@current_cartesian_domain_open R 1 n (U 1) (U n)
  (hU 1) (hU n)).
Local Notation P j := (@current_space R h2 n.+1 AB hAB j).
Local Notation DP j := (@current_test_space R h2 n.+1 AB hAB j).
Local Notation EP j := (@current_smooth_space R h2 n.+1 AB hAB j).
Local Notation evP j := (@current_smooth_value R h2 n.+1 AB hAB j).
Local Notation vP j := (@current_test_value R h2 n.+1 AB hAB j).
Local Notation sptP j := (@current_support R h2 n.+1 AB hAB j).
Local Notation join y x := (@euclidean_block_join R 1 n (y,x)).
Local Notation q := (@euclidean_last_block_map R 1 n).
Local Notation Q := (@euclidean_last_injection_map R 1 n).
Local Notation Id := (hom_of_linear (@linear_id R (X n))).
Local Notation E := (@euclidean_one_embed R).
Local Notation tcoord := (@euclidean_one_project R).
Local Notation d := (1+k)%N.
Local Notation L := (@euclidean_lebesgue_measure R 1).
Local Notation LebC := (@current_cylinder_time_measure R h2).
Local Notation TimeC := (@euclidean_fundamental_current R h2 1).
Local Notation unit0 := (@current_scalar_multivector_unit R 1).
Local Notation unit1 := (e_lambda (@coordinate_basis R 1) (ord_tuple 1)).
Local Notation product i j := (@CartesianCurrentProduct.value R h2 1 n i j
  (U 1) (U n) (hU 1) (hU n)).
Local Notation slice i j := (@CartesianSlice.value R h2 1 n i j
  (U 1) (U n) (hU 1) (hU n)).
Local Notation vector i j := (@current_cartesian_vector_product R 1 n i j).
Variable u : X n.
Hypothesis hu : N n u = 1.
Local Notation f := (@current_cylinder_height R n u).
Local Notation uu := (exterior_first_inclusion (X n) u).
Local Notation h := (@current_translation_homotopy R n u).
Local Notation tau := (@euclidean_translation R n u).
Local Notation hh := (@current_translation_homotopy_laws R n u).
Local Notation hi := (fun (z : Z) (_ : AB z) => Logic.I).
Local Notation hh1 := (conj hh.1 (hh.2 1%N)).
Local Notation Dh z := (@current_map_differential R n.+1 n AB h z).
Local Notation Pb := (@SmoothFormPullback.operator R h2 n.+1 n d AB (U n)
  hAB (hU n) h hi hh.2).
Local Notation V := (@current_cylinder_vector_product R h2 n k u).
Local Notation Iv := (@current_cylinder_vector_test R h2 n k u).
Local Notation Avg S hS := (@current_cylinder_average R h2 n d u hu S hS).
Local Notation Sec S := (spt k S `<=` [set x : X n | f x = 0]).
Local Notation Push A hp := (@CurrentPushforward.value R h2 n.+1 n d AB (U n)
  hAB (hU n) A h hi hh.2 hp).

Local Lemma cylinder_fibre_product_proper (S : C k) :
  Sec S -> @is_current_proper_on_support R h2 n.+1 n d
    AB hAB (U n) (product 1 k TimeC S) h hi.
Proof.
move=> hS.
apply: (@current_cylinder_addition_proper R h2 n u hu d 1 (product 1 k TimeC S))=> z hz.
have hx := (@current_cartesian_support_upper R h2 1 n 1 k (U 1) (U n)
  (hU 1) (hU n) TimeC S z hz).2.
by rewrite (hS (q z) hx) normr0 ler01.
Qed.

(** Source for [current_cylinder_fundamental_product]: the
    first product in the reconstruction of Federer 4.3.15,
    p. 455, with E^1 from 4.1.7, p. 357. *)
Definition current_cylinder_fundamental_product (S : C k) (hS : Sec S) :=
  Push (product 1 k TimeC S) (cylinder_fibre_product_proper hS).

(** Source for [current_cylinder_wedge_bounded]: the second
    product in Federer 4.3.15, p. 455, is supported at height
    zero by the support law for 4.1.7, pp. 355–359. *)
Lemma current_cylinder_wedge_bounded (S : C k) (hS : Sec S) :
  @current_cylinder_height_bounded R h2 n d u (V S).
Proof.
exists 0=> x hx.
by rewrite (hS x (@current_cylinder_vector_product_support R h2 n k u S x hx))
  normr0 lexx.
Qed.

Local Lemma cylinder_constant_time_coefficient i j
    (xi : exterior_power (X 1) i) (eta : exterior_power (X n) j)
    (theta : DP (i+j)%N) x :
  is_measure_integral L (real_total_integrand
    (fun z => pairing (vector i j xi eta) (vP (i+j)%N theta (join z x))))
    (pairing eta (vX n j (slice i j (@current_constant_density R h2 1 i xi) theta) x))%:E.
Proof.
pose chi := @CartesianSliceTest.value R h2 1 n (U 1) (U n) (hU 1) (hU n)
  i j x Logic.I eta theta.
have ht := @current_constant_density_action R h2 1 i xi chi.
rewrite (@CartesianSlice.laws R h2 1 n i j (U 1) (U n) (hU 1) (hU n)
  (@current_constant_density R h2 1 i xi) theta x Logic.I eta).
have he z := @current_cartesian_slice_test_pairing R h2 1 n i j
  (U 1) (U n) (hU 1) (hU n) x Logic.I eta theta z Logic.I xi.
by rewrite (funext he) in ht.
Qed.

Local Lemma cylinder_axial_differential_images z x
    (eta : exterior_power (X n) k) (v : exterior_power (X n) d) :
  exterior_power_map (hom_as_linear (Dh (join z x))) d (vector 1 k unit1 eta) =
    exterior_product uu eta /\
  exterior_power_map (hom_as_linear (Dh (join z x))) d (vector 0 d unit0 v) = v.
Proof.
have hPoint : join z x = join (E (tcoord z)) x by rewrite euclidean_one_projectK.
have hOne : unit1 = exterior_first_inclusion (X 1) (E 1-E 0).
  have hB : @coordinate_basis R 1 ord0 = E 1.
    by apply/ffunP=> i; rewrite /coordinate_basis /euclidean_one_embed !ffunE (ord1 i) eqxx.
  have h0 : E 0 = 0 by apply/ffunP=> i; rewrite /euclidean_one_embed !ffunE.
  have hTuple : ord_tuple 1 = [tuple (ord0 : 'I_1)].
    by apply: eq_from_tnth => i; rewrite (ord1 i) tnth_ord_tuple.
  rewrite hTuple h0 subr0 exterior_first_word; apply: val_inj.
  change (component_val (e_lambda (@coordinate_basis R 1) [tuple (ord0 : 'I_1)]) =
    component_val (e_lambda (@idfun (X 1)) [tuple E 1])).
  by rewrite !e_lambdaE /= hB.
have hId j (w : exterior_power (X n) j) : exterior_power_map (hom_as_linear Id) j w = w.
  by rewrite (@exterior_power_map_ext R (X n) (X n) (hom_as_linear Id)
    (@linear_id R (X n)) (fun v => erefl v) j w) exterior_power_map_identity.
rewrite hPoint; split.
- rewrite hOne (@current_homotopy_exterior_differential R n n k
    (fun _ => True) (U n) (U n) (fun x : X n => x) tau h hh1
    (tcoord z) x eta Logic.I Logic.I).
  by rewrite current_translation_velocity current_translation_slice_differential hId.
rewrite /current_cartesian_vector_product /current_scalar_multivector_unit
  exterior_power_map_zeroth_scalar exterior_product_zeroth_scalar_left scale1r
  exterior_power_map_composition.
have hD := @current_homotopy_slice_differential R n n
  (fun _ => True) (U n) (U n) (fun x : X n => x) tau h hh1 (tcoord z) x Logic.I Logic.I.
rewrite current_translation_slice_differential in hD.
rewrite -{2}(hId d v).
apply: (@exterior_power_map_ext R (X n) (X n))=> y.
change (Dh (join (E (tcoord z)) x) (Q y) = Id y).
by rewrite hD hom_compE.
Qed.

(** Source for [current_cylinder_fundamental_product_equation]:
    the two products in Federer 4.3.15, p. 455, agree after
    the sign. Use the original Cartesian test action of
    4.1.8, p. 360, and the exterior differential of 4.1.9,
    p. 363, for the whole time line. *)
Theorem current_cylinder_fundamental_product_equation (S : C k) (hS : Sec S) :
  current_cylinder_fundamental_product hS =
    (-1)^+k *: Avg (V S) (current_cylinder_wedge_bounded hS).
Proof.
apply: (@current_values_extensional R h2 n d (U n) (hU n))=> phi.
have [theta [O [hO [hCO [hOA hAgree]]]]] :=
  @current_cylinder_addition_strip_test R h2 n u hu d 1 phi.
have hTime : @is_current_pullback_test_replacement R h2 n.+1 n d AB (U n) hAB (hU n)
    (product 1 k TimeC S) h hi hh.2 phi theta.
  exists O; split=> //; split; last by split.
  move=> z hz; apply: hCO.
  have hx := (@current_cartesian_support_upper R h2 1 n 1 k
    (U 1) (U n) (hU 1) (hU n) TimeC S z hz).2.
  by change (is_true (`|f (q z)| <= 1)); rewrite (hS (q z) hx) normr0 ler01.
have hLebC : @is_current_pullback_test_replacement R h2 n.+1 n d AB (U n) hAB (hU n)
    (product 0 d LebC (V S)) h hi hh.2 phi theta.
  exists O; split=> //; split; last by split.
  move=> z hz; apply: hCO.
  have hx := (@current_cartesian_support_upper R h2 1 n 0 d
    (U 1) (U n) (hU 1) (hU n) LebC (V S) z hz).2.
  have hS' := @current_cylinder_vector_product_support R h2 n k u S _ hx.
  by change (is_true (`|f (q z)| <= 1)); rewrite (hS (q z) hS') normr0 ler01.
rewrite /current_cylinder_fundamental_product /current_cylinder_average current_value_scale.
rewrite (@CurrentPushforward.laws R h2 n.+1 n d AB (U n) hAB (hU n)
  (product 1 k TimeC S) h hi hh.2 (cylinder_fibre_product_proper hS) phi theta hTime).
rewrite (@CurrentPushforward.laws R h2 n.+1 n d AB (U n) hAB (hU n)
  (product 0 d LebC (V S)) h hi hh.2
  (@current_cylinder_average_proper R h2 n d u hu (V S)
    (current_cylinder_wedge_bounded hS)) phi theta hLebC).
rewrite !current_cartesian_product_action /V current_vector_product_evaluation.
pose beta := slice 1 k TimeC theta.
pose gamma := slice 0 d LebC theta.
pose c := (-1 : R)^+k.
change (atX k S beta = c * atX k S (Iv gamma)).
have hLin : atX k S (c*:Iv gamma) = c * atX k S (Iv gamma) by rewrite linearZ.
rewrite -hLin.
pose W0 := [set x : M n | `|f x| < 1].
apply: (@current_test_near_support_values_equal R h2 n k (U n) (hU n) S beta
  (c*:Iv gamma) W0 (@current_cylinder_height_open_strip R n u 1)).
- by move=> x hx; rewrite /W0 /= (hS x hx) normr0 ltr01.
move=> x hx.
apply: pairing_ext=> eta.
have hXi z : vP d theta (join z x) =
    A_m_dual (hom_as_linear (Dh (join z x))) (vX n d phi (h (join z x))).
  have hOx : O (join z x).
    apply: hCO.
    change (is_true (`|f (q (join z x))| <= 1)).
    by change (is_true (`|f (q (@current_cartesian_point_inclusion R 1 n z x))| <= 1));
      rewrite current_cartesian_point_inclusion_left_inverse; exact: ltW hx.
  rewrite (hAgree (join z x) hOx).
  exact: (@smooth_form_pullback_values R n.+1 n d AB (U n) (W n d) (EP d)
    (ev n d) (evP d) h Pb
    (@SmoothFormPullback.laws R h2 n.+1 n d AB (U n) hAB (hU n) h hi hh.2)
    (smooth_test_inclusion (hE n d) phi) (join z x) (Dh (join z x)) (hOA _ hOx)
    (@current_map_differential_actual R n.+1 n AB h hh.2 (join z x) (hOA _ hOx))).
pose J := exterior_product uu eta.
have hTimeInt := cylinder_constant_time_coefficient unit1 eta theta x.
have hLebInt := cylinder_constant_time_coefficient unit0 J theta x.
have hCompare z : pairing (vector 1 k unit1 eta) (vP d theta (join z x)) =
    pairing (vector 0 d unit0 J) (vP d theta (join z x)).
  by rewrite hXi !A_m_dual_pairing (cylinder_axial_differential_images z x eta J).1
    (cylinder_axial_differential_images z x eta J).2.
rewrite (funext hCompare) in hTimeInt.
have hSame : pairing eta (vX n k beta x) = pairing J (vX n d gamma x) :=
  EFin_inj (measure_integral_unique hTimeInt hLebInt).
rewrite hSame.
have hScale : vX n k (c*:Iv gamma) x = c*:vX n k (Iv gamma) x :=
  congr1 (fun F : X n -> A_m (X n) R^o k => F x)
    (linearZ_LR (hom_as_linear (smooth_test_values_hom (hE n k))) c (Iv gamma)).
rewrite hScale.
by rewrite (bilZr (@pairing_bilinear R (X n) R^o k)) current_cylinder_vector_test_value
  /J /c current_cylinder_left_pairing.
Qed.
End CurrentCylinderFundamentalProduct.
