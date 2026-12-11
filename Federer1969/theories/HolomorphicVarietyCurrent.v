(** Federer (1969), 4.2.29, pp. 434–435. The canonical
    Hausdorff integral of the positively oriented regular
    components is a positive holomorphic chain. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  classical_sets reals constructive_ereal topology.
From Federer Require Import Hom ScalarRestriction ComplexScalarSealed
  FiniteCoordinates GrassmannAbbreviations EuclideanInnerProduct
  RealNormUP NormMetric InnerNorm InnerMetric HilbertFormCompactness
  NormDifferentialUP HermitianRealImaginary StandardHermitian
  HolomorphicCoordinateNorm ComplexNormUP StandardHermitianCoordinates
  ComplexEuclideanCoordinates
  HolomorphicVarietyGermUP HolomorphicSetDimension HolomorphicSetLocalDepth
  BoundedNaturalSupremumUP HolomorphicRegularLocusUP
  HolomorphicRegularLocusSealed
  Federer3412GlobalZeroRegular CurrentCoefficientNorms CurrentSpaces
  CurrentSupportGeometry CurrentOpenAmbientVariationSealed
  CurrentIntegrationCriterion
  IntegralCurrentClassesUP
  HausdorffMeasure InnerOwnNormTopology MeasureAlmostUP MeasureAlmostBasic
  MeasureRestriction MeasureHullNullTransfer SubmanifoldOrientationUP
  SubmanifoldOrientationCurrentUP HolomorphicChainUP
  HolomorphicChainSupportDepth
  HolomorphicVarietyCurrentMeasure HolomorphicVarietyCurrentGeometry
  HolomorphicVarietyCurrentCarrier HolomorphicVarietyCurrentBoundary.

Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Local Open Scope classical_set_scope.
Local Open Scope ring_scope.

Section HolomorphicVarietyCurrent.
Variable R : realType.
Variable n : nat.
Hypothesis h2 : (1 + 1 : R) != 0.
Local Notation CX := (coordinate_space (ComplexScalars.C R) n).
Local Notation X := (R_n R (n+n)).
Local Notation cb := (hermitian_real_inner_product
  (@standard_hermitian_productP R n)).
Local Notation hNC := (complex_norm_real (@holomorphic_coordinate_norm_laws R
  n)).
Local Notation CT := (real_norm_metric_space hNC).
Local Notation hB := (@euclidean_inner_productP R (n+n)).
Local Notation NX := (inner_norm hB).
Local Notation hNX := (inner_norm_real_norm hB).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation XI := (inner_metric_space hB).
Local Notation pair := (@complex_real_coordinate_hom R n).
Local Notation unpair := (@complex_from_real_coordinate_hom R n).
Variables W U A S : set CX.
Hypothesis hA : @open CT A.
Hypothesis hU : @open CT U.
Hypothesis hSA : S `<=` A.
Hypothesis hAW : A `<=` W.
Hypothesis hUA : U `<=` A.
Hypothesis hS : @is_holomorphic_set_in R CX (inner_norm cb) hNC A S.
Hypothesis hClU : W `&` @closure CT U `<=` A.
Local Notation WR := (unpair @^-1` W).
Local Notation UR := (unpair @^-1` U).
Local Notation SR := (unpair @^-1` S).
Hypothesis hW : forall x, WR x -> norm_domain_interior NX WR x.
Local Notation L m := (@HolomorphicRegularLocus.value R n m A S).
Local Notation M m := ((unpair @^-1` (L m)) `&` UR).
Local Notation B m J := (\bigcup_(a in J) @connected_component XT (M m) a).
Local Notation C m := (@current_space R h2 (n+n) WR hW (m+m)%N).
Local Notation spt m := (@current_support R h2 (n+n) WR hW (m+m)%N).
Local Notation Rep m := (@is_integration_representable_current
  R h2 (n+n) (m+m)%N WR hW).
Local Notation action m B zeta Q := (@is_submanifold_orientation_current
  R h2 (n+n) (m+m)%N WR hW B zeta Q).
Local Notation oriented m B zeta :=
  (@is_submanifold_orienting_field R h2 (n+n) (m+m)%N B zeta).
Local Notation gamma m Q hQ := (@CurrentOpenAmbientVariation.value
  R h2 (n+n) (m+m)%N WR hW Q hQ).
Local Notation HM m := (@hausdorff_measure R XT (m+m)%N).
Local Notation Hol m := (@is_holomorphic_chain R n h2 W hW U m).
Local Notation Pos m := (@is_holomorphic_chain_positive R n h2 W hW U m).

(** Source for [regular_current_is_boundary_free]: the boundary law for the
  oriented regular carrier, supporting
    Federer 4.2.29, pp. 434–435. *)
Local Lemma regular_current_is_boundary_free m J :
  @holomorphic_set_dimension R n S = m ->
  forall zeta (Q : C m), oriented m (B m J) zeta -> action m (B m J) zeta Q ->
    @is_locally_rectifiable_current R h2 (n+n) WR hW (m+m)%N Q ->
    spt m Q `<=` @closure XT (B m J) ->
    @holomorphic_chain_boundary_free R n h2 W hW U (m+m)%N Q.
Proof.
case: m=> [|j] hDim zeta Q hField hAct hRect hSup; first exact I.
exact: (@holomorphic_variety_components_boundary R n j h2 W U A S hA hU
  hSA hAW hUA hS hDim hClU hW J zeta Q hField hAct hRect hSup).
Qed.

(** Source for [federer_4_2_29_variety_current]: the original
    example in Federer 4.2.29, pp. 434–435, subsequently
    used for the description by positive holomorphic blocks. *)
Theorem federer_4_2_29_variety_current m J :
  @holomorphic_set_dimension R n S = m ->
  exists zeta (Q : C m) (hQ : Rep m Q),
    oriented m (B m J) zeta /\ action m (B m J) zeta Q /\
    Hol m Q /\ Pos m Q /\
    spt m Q `<=` @closure XT (B m J) /\ spt m Q `<=` SR /\
    gamma m Q hQ = measure_restrict (HM m) (B m J).
Proof.
move=> hDim.
have [zeta [Q [hQ [hField [_ [hAct [hRect [hPos [hSup hMu]]]]]]]]] :=
  @holomorphic_variety_components_current R n m h2 W U A S hA hU hSA hAW
    hUA hS hDim hClU hW J.
have hBd := @regular_current_is_boundary_free m J hDim zeta Q hField
  hAct hRect hSup.
have hCl := @holomorphic_regular_components_closure R n m W U A S hU hS hClU J.
have hSptS : spt m Q `<=` SR.
  move=> x hx; exact: hCl x (conj hx.1 (@hSup x hx)).
exists zeta, Q, hQ; split=> //; split=> //; split; last by do 3 (split=> //).
split; first exact hU.
split; first exact: subset_trans hUA hAW.
split; first exact hRect.
split; first exact hBd.
move=> a ha haQ.
have hCan : cancel pair unpair := @complex_real_coordinatesK R n.
have haSR := hSptS (pair a) haQ.
have haS : S a.
  move: haSR; change (S (unpair (pair a)) -> S a).
  by rewrite hCan.
have hSub : @holomorphic_chain_complex_support R n h2 W hW (m+m)%N Q `<=` S.
  move=> b hb; have h := hSptS (pair b) hb.
  move: h; change (S (unpair (pair b)) -> S b).
  by rewrite hCan.
apply: leq_trans (@holomorphic_chain_local_depth_mono R n _ _ a hSub) _.
rewrite -hDim.
exact: (@bounded_natural_supremum_upper CX S
  (@holomorphic_set_local_depth R n S) (@holomorphic_set_dimension R n S)
  (@holomorphic_set_dimension_laws R n S) a haS).
Qed.

(** Source for [federer_4_2_29_all_regular_variation]: when the
    entire regular part in U is integrated, the exact variation
    equals H^2m restricted to U intersect S, Federer 4.2.29, p. 435. *)
Theorem federer_4_2_29_all_regular_variation m :
  @holomorphic_set_dimension R n S = m ->
  exists zeta (Q : C m) (hQ : Rep m Q),
    oriented m (M m) zeta /\ action m (M m) zeta Q /\
    Hol m Q /\ Pos m Q /\
    gamma m Q hQ = measure_restrict (HM m) (UR `&` SR).
Proof.
move=> hDim.
have eB : B m (M m) = M m.
  apply/seteqP; split.
  - move=> x [a _ hx]; exact: (@connected_component_sub XT (M m) a x hx).
  by move=> x hx; exists x=> //; exact: (@connected_component_refl XT (M m) x
  hx).
have [zeta [Q [hQ [hZeta [hAct [hHol [hPos [_ [_ hMu]]]]]]]]] :=
  @federer_4_2_29_variety_current m (M m) hDim.
have hHM := @hausdorff_measure_is_measure R XT (m+m)%N.
have hAeq : measure_almost_everywhere (HM m)
    [set x : XT | M m x <-> (UR `&` SR) x].
  case: m hDim {zeta Q hQ hZeta hAct hHol hPos hMu eB hHM}=> [|j] hDim.
  - have hReg := @federer_3_4_12_global_zero_regular R n A S hA hSA hS hDim.
    rewrite hReg; apply: (@measure_almost_everywhere_mono R XT (HM 0%N)
      (@hausdorff_measure_is_measure R XT 0%N) setT _ _
      (measure_almost_everywhere_true (@hausdorff_measure_is_measure R XT
  0%N))).
    by move=> x _; split; case=> ? ?; split.
  have hDegree : (j + j < j.+1 + j.+1)%N by rewrite addSn addnS.
  have hNullI := @holomorphic_variety_paired_singular_null R n A S hA hSA hS
    j (j.+1+j.+1)%N hDim hDegree.
  rewrite /measure_almost_everywhere inner_own_norm_hausdorff.
  apply: (@measure_null_subset R XI _ (@hausdorff_measure_is_measure
    R XI (j.+1+j.+1)%N) _ _ _ hNullI).
  move=> x hX.
  have hTo : M j.+1 x -> (UR `&` SR) x.
    move=> [hxL hxU]; exact: conj hxU
      ((@HolomorphicRegularLocus.laws R n j.+1 A S (unpair x)).1 hxL).1.
  have hxUS : (UR `&` SR) x.
    apply: contrapT=> hNot; apply: hX.
    exact: conj hTo (fun h => False_ind _ (hNot h)).
  have hNotL : ~ L j.+1 (unpair x).
    move=> hxL; apply: hX.
    exact: conj hTo (fun _ => conj hxL hxUS.1).
  exact: conj hxUS.2 hNotL.
have hRestrict : measure_restrict (HM m) (M m) =
    measure_restrict (HM m) (UR `&` SR).
  apply: funext=> E; rewrite /measure_restrict ![(_ `&` E)]setIC.
  exact: (@measure_agreeing_sets_intersection_value R XT (HM m)
    (M m) (UR `&` SR) E hHM hAeq).
rewrite eB in hMu.
have hExists : exists z, oriented m (B m (M m)) z /\ action m (B m (M m)) z Q.
  by exists zeta.
rewrite eB in hExists.
have [z [hZ hZAct]] := hExists.
exists z, Q, hQ; split=> //; split=> //; split=> //; split=> //.
by rewrite hMu hRestrict.
Qed.
End HolomorphicVarietyCurrent.
