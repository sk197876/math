(** Federer (1969), 4.3.13, p. 451: integrate the target density
    against a bounded Baire weight and a normalised n-form. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets functions reals constructive_ereal topology.
From Federer Require Import RealNormUP NormMetric InnerNorm InnerMetric InnerOwnNormTopology
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct FiniteCoordinates
  ExteriorGrading AlternatingForms AlternatingPairing PairingLinear Bilinear Comass Mass MassPairingBound
  CurrentCoefficientNorms CurrentCoefficientCompleteness CurrentMeasurableProductCoefficients
  NormBoundedBilinearUP ScalarNormExtendedEmbedding TotalScalarLpUP TotalScalarMeasurability TotalScalarArithmetic
  EuclideanSubmanifoldUP SubmanifoldOrientationUP SubmanifoldBorel
  HausdorffMeasure HausdorffClosedCoverAgreement BorelRegularMeasureUP TopologicalBorel
  BorelFunctionUP BorelFunctionBasic BaireFunctions BaireBorel RealMetricBackground
  MeasureUP MeasureAlmostUP MeasureAlmostBasic MeasureAlmostEquality MeasureIntegralUP
  MeasureIntegralAlmostEquality MeasureSubsetIntegral PartialFunctionUP PartialFunctionBasic
  PartialZeroExtension MeasurableFunctionUP MeasurableBoundedBilinearProduct
  SummableRealFunctionUP SummableRealNormed SummableRealArithmetic ScalarCountableEmbedding MapSliceMassBound
  VectorDaniellPairingMeasurability SliceManifoldBorel SliceManifoldVolumeForm.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.

Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section SliceManifoldPairing.
Variable R : realType.
Hypothesis h2 : (1 + 1 : R) != 0.
Variables D j : nat.
Local Notation n := j.+1.
Local Notation Z := (R_n R D).
Local Notation ip := (@euclidean_inner_product R D).
Local Notation hip := (@euclidean_inner_productP R D).
Local Notation ZT := (real_norm_metric_space (inner_norm_real_norm hip)).
Local Notation ZI := (inner_metric_space hip).
Local Notation H := (@hausdorff_measure R ZI n).
Local Notation hH := (@hausdorff_measure_is_measure R ZI n).
Local Notation V := (exterior_power Z n).
Local Notation A := (A_m Z R^o n).
Local Notation M := (@current_vector_mass R h2 D n).
Local Notation F := (@current_form_comass R h2 D n).
Local Notation hM := (@current_vector_mass_real_norm R h2 D n).
Local Notation hF := (@current_form_comass_real_norm R h2 D n).
Local Notation VM := (real_norm_metric_space hM).
Local Notation AM := (real_norm_metric_space hF).
Local Notation RM := (real_line_metric R).
Local Notation e := (@coordinate_basis R D).
Local Notation he := (@coordinate_basisP R D).
Variable B : set Z.
Local Notation BT := [the topologicalType of set_type (B : set ZT)].
Variable P : BT -> VM.
Hypothesis hB : @is_euclidean_submanifold R D n 1 B.
Hypothesis hP : @is_submanifold_orienting_field R h2 D n B P.
Variable theta : BT -> RM.
Local Notation wt := (@slice_manifold_extend ZT RM B theta 0).
Variable Omega : Z -> A.
Hypothesis hOmega : forall b : BT, pairing (P b) (Omega (set_val b)) = 1.

(** Source for [slice_manifold_hausdorff_borel]: Borel regularity of
    the ambient Hausdorff measure, Federer 2.10.2, p. 170, and the
    Borel measurability criterion in 2.2.3, pp. 61–62. *)
Local Lemma slice_manifold_hausdorff_borel (E : set ZT) : borel_set E -> measure_measurable H E.
Proof.
move=> hE.
apply: (borel_regular_borel_measurable hH (@hausdorff_measure_borel_regular R ZI n)).
exact: (inner_own_norm_borel_iff hip E).2 hE.
Qed.

(** Source for [slice_manifold_pairing_bound]: the dual norm
    inequality for the original coefficients in Federer 1.8.1,
    p. 38, and 4.1.7, p. 357. *)
Local Lemma slice_manifold_pairing_bound (v : V) (a : A) : `|pairing v a| <= M v * F a.
Proof.
exact: (@mass_comass_pairing_bound R h2 Z ip hip n (ltn0Sn j) F
  (@comassP R h2 Z ip hip D e he n (ltn0Sn j)) v (M v)
  (@massP R h2 Z ip hip D e he n (ltn0Sn j) v) a).
Qed.

(** Source for [slice_manifold_pairing_integral]: the two original
    integrals of Federer 4.3.13, p. 451. The duality bound makes the
    reference pairing summable by 2.4.4 and 2.4.6, pp. 82–83.
    Equal values on the unit field allow the a.e. substitution of
    any normalised form by 2.4.9, p. 85. *)
Theorem slice_manifold_pairing_integral (w : Z -> V) (q : Z -> R) (sign : R) :
  is_baire_function theta -> (exists c : R, 0 <= c /\ forall b, `|theta b| <= c) ->
  is_measure_measurable_function H (partial_function_total (fun z : ZT => (w z : VM))) ->
  is_measure_summable H (real_total_integrand (fun z => M (w z))) ->
  sign * sign = 1 -> measure_almost_everywhere H [set z |
    forall b : BT, set_val b = z -> w z = (sign * q z) *: P b] ->
  exists c : R,
    is_measure_subset_integral H B (real_total_integrand (fun z => wt z * q z)) c%:E /\
    is_measure_integral H (real_total_integrand (fun z => pairing (w z) (wt z *: Omega z))) (sign*c)%:E.
Proof.
move=> hTheta [C [hC0 hC]] hWMeas [m hMInt] hSign hDensity.
have hBBorel := (inner_own_norm_borel_iff hip B).1 (@euclidean_submanifold_borel R D n 1 B hB).
have hWtBorel := @slice_manifold_extend_borel ZT RM B theta 0 hBBorel (baire_function_borel hTheta).
have hWt : is_measure_measurable_function H (total_scalar_function wt).
  apply: (real_total_scalar_measurable hH).
  exact: (@map_slice_borel_total_measurable R ZT RM H hH slice_manifold_hausdorff_borel wt hWtBorel).
have [F0 [hF0 hFNorm hFBound]] := @slice_manifold_volume_field_on_target R h2 D n B P hP.
pose Fref := @slice_manifold_extend ZT AM B F0 0.
have hRefBorel := @slice_manifold_extend_borel ZT AM B F0 0 hBBorel (continuous_borel_function hF0).
have hRef := @map_slice_borel_total_measurable R ZT AM H hH slice_manifold_hausdorff_borel Fref hRefBorel.
have hPairBound : norm_bounded_bilinear M F (fun a : R^o => `|a|) (@pairing R Z R^o n).
  split; first exact: pairing_bilinear.
  exists 1; split; first exact: ler01.
  by move=> v a; rewrite mul1r; exact: slice_manifold_pairing_bound v a.
pose p z := pairing (w z) (Fref z).
have hPair := @measurable_bounded_bilinear_product R ZT V A R^o M F (fun a : R^o => `|a|)
  hM hF (@scalar_absolute_value_norm R) H hH (@pairing R Z R^o n) hPairBound w Fref
  (@current_vector_coefficient_separable R h2 D n) (@current_form_separable R h2 D n) hWMeas hRef.
pose v z := wt z * p z.
have hVMeas : is_measure_measurable_function H (real_total_integrand v).
  apply: (scalar_real_integrand_measurable hH).
  exact: (@measurable_total_scalar_product R ZT H hH wt p hWt hPair).
have hCBound z : `|wt z| <= C.
  case: (pselect (B z))=> hz.
  - pose b : BT := exist _ z (mem_set hz).
    have hVal : wt z = theta b := @slice_manifold_extend_inside ZT RM B theta 0 b.
    by rewrite hVal.
  - by rewrite (@slice_manifold_extend_outside ZT RM B theta 0 z hz) normr0.
have hFref z : F (Fref z) <= 1.
  case: (pselect (B z))=> hz.
  - pose b : BT := exist _ z (mem_set hz).
    have hVal : Fref z = F0 b := @slice_manifold_extend_inside ZT AM B F0 0 b.
    by rewrite hVal.
  - have hVal : Fref z = 0 := @slice_manifold_extend_outside ZT AM B F0 0 z hz.
    by rewrite hVal (real_seminorm_zero hF.1) ler01.
have hVBound z : `|v z| <= C * M (w z).
  rewrite /v normrM.
  apply: le_trans (ler_wpM2r (normr_ge0 (p z)) (hCBound z)) _.
  apply: (ler_wpM2l hC0).
  have h := slice_manifold_pairing_bound (w z) (Fref z).
  have hBound := ler_wpM2l (real_seminorm_nonnegative hM.1 (w z)) (hFref z).
  by rewrite mulr1 in hBound; exact: le_trans h hBound.
have hCM := @real_total_integral_scale R ZT H hH (fun z => M (w z)) m C hMInt.
have [a [hA _]] := @real_total_dominated_integral R ZT H hH v (fun z => C * M (w z)) (C * m)
  hVMeas hCM hVBound.
have hVScale := @real_total_integral_scale R ZT H hH v a sign hA.
exists (sign*a); split.
- rewrite /is_measure_subset_integral.
  apply: (measure_integral_almost_equal hH hVScale).
  apply: (measure_almost_everywhere_mono hH _ hDensity)=> z hz.
  exists (sign * v z)%:E; split; first exact/real_total_integrand_graph.
  apply/partial_function_zero_extension_graph.
  case: (pselect (B z))=> hBz.
  + left; split=> //; apply/real_total_integrand_graph; congr (EFin _).
    pose b : BT := exist _ z (mem_set hBz).
    have hVal : Fref z = F0 b := @slice_manifold_extend_inside ZT AM B F0 0 b.
    change (wt z * q z = sign * (wt z * pairing (w z) (Fref z)))%R.
    have hRefPair : pairing (w z) (Fref z) = sign * q z.
      rewrite (hz b erefl) hVal (bilZl (@pairing_bilinear R Z R^o n)) hFNorm.
      change ((sign * q z) * 1 = sign * q z); exact: mulr1.
    by rewrite hRefPair (mulrCA sign (wt z) (sign * q z)) (mulrA sign sign (q z)) hSign mul1r.
  + right; split=> //.
    by rewrite /v (@slice_manifold_extend_outside ZT RM B theta 0 z hBz) mul0r mulr0.
- rewrite (mulrA sign sign a) hSign mul1r.
  apply: (measure_integral_almost_equal hH hA).
  apply: (measure_almost_everywhere_mono hH _ hDensity)=> z hz.
  exists (v z)%:E; split; first exact/real_total_integrand_graph.
  apply/real_total_integrand_graph; congr (EFin _); rewrite /v.
  case: (pselect (B z))=> hBz.
  + pose b : BT := exist _ z (mem_set hBz).
    have hVal : Fref z = F0 b := @slice_manifold_extend_inside ZT AM B F0 0 b.
    change (pairing (w z) (wt z *: Omega (set_val b)) = wt z * pairing (w z) (Fref z)).
    by rewrite (bilZr (@pairing_bilinear R Z R^o n)) (hz b erefl) hVal
      !(bilZl (@pairing_bilinear R Z R^o n)) hOmega hFNorm.
  + by rewrite (@slice_manifold_extend_outside ZT RM B theta 0 z hBz) scale0r
      (bil0r (@pairing_bilinear R Z R^o n)) mul0r.
Qed.
End SliceManifoldPairing.
