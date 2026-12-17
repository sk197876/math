(** Federer (1969), 4.3.15, p. 455. In degree zero the
    change of time offset recovers the same average after
    projecting the cutoff current to the zero-height section. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormRegularity NormOpenPreimage CoveringFamilyUP MetricClosedBalls
  InnerNorm InnerNormedTopology HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  EuclideanOneCoordinate EuclideanOneNormDifferential
  EuclideanBlockCoordinates EuclideanBlockLinearMaps EuclideanCartesianMap EuclideanBallVolume
  EuclideanLebesgueDimensions AlternatingZero CurrentDiracDensity
  CurrentSpaces CurrentEvaluation CurrentCartesianDomain CurrentCartesianPointInclusion
  CurrentCartesianPointSlice CurrentCartesianSliceSealed CurrentCartesianProductSealed
  CurrentCartesianProductAction CurrentCartesianSupportUpper
  CurrentTranslationHomotopy CurrentHomotopyUP CurrentMapDifferential
  CurrentProperSupport CurrentPushforwardUP CurrentPushforwardSealed
  CurrentPushforwardSupport CurrentPushforwardDirac
  CurrentOrientedCylinder CurrentCylinderMaps CurrentCylinderProper CurrentCylinderProductFubini
  CurrentCylinderAverage CurrentCylinderCutoff CurrentCylinderReconstruction
  SmoothTestSpaces SmoothTestEvaluation SmoothFormPullbackUP SmoothFormPullbackSealed
  MeasureIntegralUP MeasureIntegralUniqueness SummableRealFunctionUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section CurrentCylinderZeroSection.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variable n : nat.
Local Notation X d := (R_n R d).
Local Notation N d := (inner_norm (@euclidean_inner_productP R d)).
Local Notation hN d := (inner_norm_real_norm (@euclidean_inner_productP R d)).
Local Notation M d := (real_norm_metric_space (hN d)).
Local Notation U d := (fun _ : X d => True).
Local Notation hU d := (fun (x : X d) (_ : True) =>
  @norm_full_domain_interior R (X d) (N d) x).
Local Notation C := (@current_space R h2 n (U n) (hU n) 0).
Local Notation DT d := (@current_test_space R h2 d (U d) (hU d) 0).
Local Notation ST d := (@current_smooth_space R h2 d (U d) (hU d) 0).
Local Notation hE d := (@current_smooth_space_laws R h2 d (U d) (hU d) 0).
Local Notation v d := (@current_test_value R h2 d (U d) (hU d) 0).
Local Notation ev d := (@current_smooth_value R h2 d (U d) (hU d) 0).
Local Notation atX := (@current_value R h2 n (U n) (hU n) 0).
Local Notation spt := (@current_support R h2 n (U n) (hU n) 0).
Local Notation Z := (X n.+1).
Local Notation AB := (@euclidean_cartesian_set R 1 n (U 1) (U n)).
Local Notation hAB := (@current_cartesian_domain_open R 1 n (U 1) (U n)
  (hU 1) (hU n)).
Local Notation CP := (@current_space R h2 n.+1 AB hAB 0).
Local Notation STP := (@current_smooth_space R h2 n.+1 AB hAB 0).
Local Notation hEP := (@current_smooth_space_laws R h2 n.+1 AB hAB 0).
Local Notation evP := (@current_smooth_value R h2 n.+1 AB hAB 0).
Local Notation sptP := (@current_support R h2 n.+1 AB hAB 0).
Local Notation LebC := (@current_cylinder_time_measure R h2).
Local Notation Leb := (@euclidean_lebesgue_measure R 1).
Local Notation tcoord := (@euclidean_one_project R).
Local Notation I := (@current_cartesian_point_inclusion R 1 n).
Local Notation q := (@euclidean_last_block_map R 1 n).
Local Notation Prod := (@CartesianCurrentProduct.value R h2 1 n 0 0
  (U 1) (U n) (hU 1) (hU n) LebC).
Local Notation SumTest := (@CartesianSlice.value R h2 1 n 0 0
  (U 1) (U n) (hU 1) (hU n) LebC).
Variable u : X n.
Hypothesis hu : N n u = 1.
Local Notation g := (@current_cylinder_projection R n u).
Local Notation f := (@current_cylinder_height R n u).
Local Notation F := (@current_cylinder_height_map R n u).
Local Notation add := (@current_cylinder_addition R n u).
Local Notation H := (@current_translation_homotopy R n u).
Local Notation fh := (fun (z : Z) (_ : AB z) => Logic.I).
Local Notation hH := (@current_translation_homotopy_laws R n u).2.
Local Notation fg := (fun (x : X n) (_ : U n x) => Logic.I).
Local Notation hg := (@current_cylinder_projection_smooth R n u).
Local Notation pullH := (@SmoothFormPullback.operator R h2 n.+1 n 0
  AB (U n) hAB (hU n) H fh hH).
Local Notation pullg := (@SmoothFormPullback.operator R h2 n n 0
  (U n) (U n) (hU n) (hU n) g fg hg).
Local Notation Bounded := (@current_cylinder_height_bounded R h2 n 0 u).
Local Notation Avg S hS := (@current_cylinder_average R h2 n 0 u hu S hS).

Local Lemma cylinder_zero_projection_proper (S : C) (hS : Bounded S) :
  @is_current_proper_on_support R h2 n n 0 (U n) (hU n) (U n) S g fg.
Proof.
have [b hb] := hS.
exact: (@current_cylinder_projection_proper R h2 n u hu 0 b S hb).
Qed.

(** Source for [current_cylinder_zero_projection]: the actual
    degree-zero pushforward g#S in Federer 4.3.15, p. 455. *)
Definition current_cylinder_zero_projection (S : C) (hS : Bounded S) :=
  @CurrentPushforward.value R h2 n n 0 (U n) (U n) (hU n) (hU n)
    S g fg hg (cylinder_zero_projection_proper hS).

(** Section support for the second degree-zero expression in
    Federer 4.3.15, p. 455, by 4.1.7, p. 359. *)
Lemma current_cylinder_zero_projection_height (S : C) (hS : Bounded S) :
  forall x, spt (current_cylinder_zero_projection hS) x -> f x = 0.
Proof.
move=> x hx.
have [y hy <-] := @current_pushforward_support_image R h2 n n 0
  (U n) (U n) (hU n) (hU n) S g fg hg (cylinder_zero_projection_proper hS) x hx.
exact: (@current_cylinder_projection_fibre R n u hu 0 y).1.
Qed.

Lemma current_cylinder_zero_projection_bounded (S : C) (hS : Bounded S) :
  Bounded (current_cylinder_zero_projection hS).
Proof.
exists 0=> x hx.
by rewrite (current_cylinder_zero_projection_height hx) normr0 lexx.
Qed.

(** Evaluating the original Cartesian integral in the time variable
    gives the scalar integrated test in Federer 4.3.15, p. 455.
    Here the point slice is the pullback of 4.1.8, p. 362,
    whose degree-zero value is composition by 4.1.6, p. 354. *)
Local Lemma cylinder_zero_integrated_test (phi : DT n) b :
  exists beta : DT n,
    (forall x, `|f x| <= b ->
      is_measure_integral Leb (real_total_integrand
        (fun z => zero_form_value (v n phi (add (tcoord z) x))))
        (zero_form_value (v n beta x))%:E) /\
    forall (S : C) (hS : Bounded S),
      (forall x, spt S x -> `|f x| <= b) -> atX (Avg S hS) phi = atX S beta.
Proof.
have [theta [W [hW [hCW [hWA hAgree]]]]] :=
  @current_cylinder_addition_strip_test R h2 n u hu 0 b phi.
exists (SumTest theta); split.
- move=> x hx.
  have hI := @current_cylinder_product_integrated_test R h2 n 0 theta x
    (@current_scalar_multivector_unit R n).
  have hPoint z : zero_form_value (v n
      (@current_cylinder_parameter_test R h2 n 0 z theta) x) =
      zero_form_value (v n phi (add (tcoord z) x)).
    rewrite /current_cylinder_parameter_test
      (@current_cartesian_point_slice R h2 1 n 0 (U 1) (U n)
        (hU 1) (hU n) z Logic.I theta x Logic.I).
    pose jz := (fun x hx => @current_cartesian_point_inclusion_image R 1 n
      (U 1) (U n) z Logic.I x hx).
    pose js := @current_cartesian_point_inclusion_smooth R 1 n (U n) (hU n) z.
    have hPullI := @smooth_form_pullback_values R n n.+1 0 (U n) AB
      STP (ST n) evP (ev n) (I z)
      (@SmoothFormPullback.operator R h2 n n.+1 0 (U n) AB (hU n) hAB (I z) jz js)
      (@SmoothFormPullback.laws R h2 n n.+1 0 (U n) AB (hU n) hAB (I z) jz js)
      (smooth_test_inclusion hEP theta) x (@euclidean_last_injection_map R 1 n) Logic.I
      (@current_cartesian_point_inclusion_differential R 1 n (U n) (hU n) z x Logic.I).
    rewrite hPullI current_pullback_zero_coefficient.
    have hxW : W (I z x).
      apply: hCW.
      by change (is_true (`|f (q (I z x))| <= b)); rewrite current_cartesian_point_inclusion_left_inverse.
    change (zero_form_value (@current_test_value R h2 n.+1 AB hAB 0 theta (I z x)) =
      zero_form_value (v n phi (add (tcoord z) x))).
    rewrite (hAgree (I z x) hxW).
    have hPullH := @smooth_form_pullback_values R n.+1 n 0 AB (U n)
      (ST n) STP (ev n) evP H pullH
      (@SmoothFormPullback.laws R h2 n.+1 n 0 AB (U n) hAB (hU n) H fh hH)
      (smooth_test_inclusion (hE n) phi) (I z x)
      (@current_map_differential R n.+1 n AB H (I z x)) (hWA _ hxW)
      (@current_map_differential_actual R n.+1 n AB H hH (I z x) (hWA _ hxW)).
    rewrite hPullH current_pullback_zero_coefficient.
    change (zero_form_value (v n phi (H (I z x))) =
      zero_form_value (v n phi (add (tcoord z) x))).
    congr (zero_form_value (v n phi _)).
    rewrite (@current_cylinder_addition_coordinates R n u) /current_cartesian_point_inclusion.
    change (add (tcoord ((@euclidean_block_split R 1 n (euclidean_block_join (z,x))).1))
      ((@euclidean_block_split R 1 n (euclidean_block_join (z,x))).2) =
      add (tcoord z) x).
    by rewrite euclidean_block_joinK.
  have he z := @current_scalar_multivector_unit_pairing R n
    (v n (@current_cylinder_parameter_test R h2 n 0 z theta) x).
  rewrite (funext he) current_scalar_multivector_unit_pairing in hI.
  by rewrite (funext hPoint) in hI.
move=> S hS hB.
have hTest : @is_current_pullback_test_replacement R h2 n.+1 n 0
    AB (U n) hAB (hU n) (Prod S) H fh hH phi theta.
  exists W; split=> //; split; last by split.
  move=> z hz; apply: hCW; apply: hB.
  exact: (@current_cartesian_support_upper R h2 1 n 0 0
    (U 1) (U n) (hU 1) (hU n) LebC S z hz).2.
rewrite /current_cylinder_average (@CurrentPushforward.laws R h2 n.+1 n 0
  AB (U n) hAB (hU n) (Prod S) H fh hH
  (@current_cylinder_average_proper R h2 n 0 u hu S hS) phi theta hTest).
exact: (@current_cartesian_product_action R h2 1 n 0 0
  (U 1) (U n) (hU 1) (hU n) LebC S theta).
Qed.

(** The projection changes the time parameter by f(x), which
    preserves the signed scalar integral by 2.4.18, p. 90,
    and 2.7.16, pp. 134–135. This yields the equality of the
    two degree-zero averages in Federer 4.3.15, p. 455. *)
Theorem current_cylinder_zero_average_projection (S : C) (hS : Bounded S) :
  Avg S hS = Avg (current_cylinder_zero_projection hS)
    (current_cylinder_zero_projection_bounded hS).
Proof.
apply: (@current_values_extensional R h2 n 0 (U n) (hU n))=> phi.
have [b hB] := hS.
pose Q := current_cylinder_zero_projection hS.
pose hQ := current_cylinder_zero_projection_bounded hS.
have [beta [hBeta hA]] := cylinder_zero_integrated_test phi (b+1).
have [gamma [hGamma hG]] := cylinder_zero_integrated_test phi 0.
pose B := @metric_open_ball R (M 1) (0 : X 1) (b+1).
pose W : set (M n) := (U n) `&` (F @^-1` B).
have hW : open W := @norm_class_zero_open_preimage R (X n) (X 1)
  (N n) (N 1) (hN n) (hN 1) (U n) B F
  (norm_class_continuous ((@current_cylinder_height_smooth R n u) 0%N))
  (@metric_open_ball_open R (M 1) (0 : X 1) (b+1)).
have hHeight x : B (F x) <-> `|f x| < b+1.
  have hDist : mdist (0 : M 1) (F x) = `|f x|.
    rewrite real_norm_metric_distanceE sub0r inner_normN.
    change (N 1 (@euclidean_one_embed R (f x)) = `|f x|).
    by rewrite euclidean_one_norm_coordinate /euclidean_one_embed ffunE.
  by rewrite /B /metric_open_ball /= hDist.
have hb1 x (hx : spt S x) : `|f x| < b+1.
  apply: (le_lt_trans (hB x hx)).
  by rewrite ltrDl ltr01.
have hS' x (hx : spt S x) : `|f x| <= b+1 := ltW (hb1 x hx).
have hQ' x (hx : spt Q x) : `|f x| <= 0.
  by rewrite (@current_cylinder_zero_projection_height S hS x hx) normr0 lexx.
rewrite (hA S hS hS') (hG Q hQ hQ').
symmetry; apply: (@CurrentPushforward.laws R h2 n n 0 (U n) (U n) (hU n) (hU n)
  S g fg hg (cylinder_zero_projection_proper hS) gamma beta).
exists W; split=> //; split.
  by move=> x hx; split=> //; exact: (hHeight x).2 (hb1 x hx).
split; first by [].
move=> x hx; apply: (can_inj (@zero_form_valueK R (X n) R^o)).
pose k z := zero_form_value (v n phi (add (tcoord z) (g x))).
have hFx : f (g x) = 0 := (@current_cylinder_projection_fibre R n u hu 0 x).1.
have hF0 : `|f (g x)| <= 0 by rewrite hFx normr0.
have hB0 := hBeta x (ltW ((hHeight x).1 hx.2)).
have hG0 := hGamma (g x) hF0.
have hShift := @current_cylinder_time_integral_shift R (F x) k _ hG0.
have hEq z : k (F x+z) = zero_form_value (v n phi (add (tcoord z) x)).
  have he : tcoord (F x+z) = f x+tcoord z.
    by rewrite /euclidean_one_project /current_cylinder_height_map /euclidean_one_embed !ffunE.
  have hAdd (s t : R) (y : X n) : add (s+t) y = add t (add s y).
    by rewrite /current_cylinder_addition scalerDl [s*:u+t*:u]addrC addrA.
  by rewrite /k he hAdd (@current_cylinder_projection_recompose R n u x).
rewrite (funext hEq) in hShift.
have hCoeff := EFin_inj (measure_integral_unique hB0 hShift).
have hPull := @smooth_form_pullback_values R n n 0 (U n) (U n)
  (ST n) (ST n) (ev n) (ev n) g pullg
  (@SmoothFormPullback.laws R h2 n n 0 (U n) (U n) (hU n) (hU n) g fg hg)
  (smooth_test_inclusion (hE n) gamma) x
  (@current_map_differential R n n (U n) g x) Logic.I
  (@current_map_differential_actual R n n (U n) g hg x Logic.I).
rewrite hPull current_pullback_zero_coefficient.
exact hCoeff.
Qed.
End CurrentCylinderZeroSection.

(** Source for [federer_4_3_15_zero_section]: the projected
    degree-zero formula of Federer 4.3.15, p. 455. *)
Theorem federer_4_3_15_zero_section (R : realType) (h2 : (1 + 1 : R) != 0)
    (n : nat) (u : R_n R n)
    (psi : @current_test_space R h2 1 (fun _ => True)
      (fun x (_ : True) => @norm_full_domain_interior R (R_n R 1)
        (inner_norm (@euclidean_inner_productP R 1)) x) 0)
    (T : @current_space R h2 n (fun _ => True)
      (fun x (_ : True) => @norm_full_domain_interior R (R_n R n)
        (inner_norm (@euclidean_inner_productP R n)) x) 0)
    (hT : @is_oriented_current_cylinder R h2 n 0 u T)
    (hPsi : is_measure_integral (@euclidean_lebesgue_measure R 1)
      (real_total_integrand (fun z => zero_form_value (@current_test_value R h2 1
        (fun _ => True) (fun x (_ : True) => @norm_full_domain_interior R (R_n R 1)
          (inner_norm (@euclidean_inner_productP R 1)) x) 0 psi z))) (1 : R)%:E) :
  let S := @current_cylinder_cutoff_current R h2 n 0 u psi T in
  let hS := @current_cylinder_cutoff_bounded R h2 n 0 u psi T in
  let Q := @current_cylinder_zero_projection R h2 n u hT.1 S hS in
  T = @current_cylinder_average R h2 n 0 u hT.1 Q
    (@current_cylinder_zero_projection_bounded R h2 n u hT.1 S hS).
Proof.
pose S := @current_cylinder_cutoff_current R h2 n 0 u psi T.
pose hS := @current_cylinder_cutoff_bounded R h2 n 0 u psi T.
change (T = @current_cylinder_average R h2 n 0 u hT.1
  (@current_cylinder_zero_projection R h2 n u hT.1 S hS)
  (@current_cylinder_zero_projection_bounded R h2 n u hT.1 S hS)).
exact: (etrans (@federer_4_3_15_reconstruction R h2 n 0 u psi T hT hPsi)
  (@current_cylinder_zero_average_projection R h2 n u hT.1 S hS)).
Qed.
