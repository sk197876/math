(** Federer (1969), 4.1.31, p. 391:
    compare the original local signed
    face calculation with the nonnegative
    coefficient supplied by submanifold
    constancy. The exact original face,
    Hausdorff measure, test domain and
    ordered exterior vector are retained. *)
From mathcomp Require Import all_boot all_order all_algebra
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import Hom RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm HilbertFormCompactness GrassmannAbbreviations
  EuclideanInnerProduct ExteriorGrading CurrentCoefficientNorms CurrentSpaces
  CurrentBoundary CurrentOpenRestriction EuclideanCharacteristicCurrent
  EuclideanDistributionMeasureContext CurrentOpenDensityActionUP
  EuclideanSubmanifoldUP SubmanifoldOrientationUP SubmanifoldOrientationCurrentUP
  SubmanifoldOrientationCurrentSealed SubmanifoldOrientationIntegralLaws
  SubmanifoldOrientationActionScale SubmanifoldRestrictedDensityAction
  SubmanifoldSignedCoefficientUniqueness HausdorffMeasure MeasureUP MeasureBasic
  GaussGreenHalfBoxUP GaussGreenHalfBoxGeometry GaussGreenMiddleFaceGeometry
  GaussGreenMiddleFaceOrientation GaussGreenMiddleFaceTopology
  GaussGreenMiddleFaceMeasure GaussGreenLocalBoundaryNormHausdorff.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section LocalOrientationCoefficient.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable j : nat.
Local Notation X := (R_n R j.+1).
Local Notation NX := (inner_norm (@euclidean_inner_productP R j.+1)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R j.+1)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation VT := (real_norm_metric_space
  (@current_vector_mass_real_norm R h2 j.+1 j)).
Local Notation Full := (fun _:X=>True).
Local Notation hFull := (fun (x:X) (_:True)=>norm_full_domain_interior NX x).
Local Notation W := (@gauss_green_unit_cube R j.+1).
Local Notation hW := (@gauss_green_unit_cube_interior R j.+1).
Local Notation Face := (@gauss_green_middle_face R j).
Local Notation FT := [the topologicalType of set_type (Face:set XT)].
Local Notation v := (@gauss_green_middle_face_vector R j).
Local Notation vfield := (fun _:FT=>(v:VT)).
Local Notation H := (@hausdorff_measure R XT j).
Local Notation CW := (@current_space R h2 j.+1 W hW j).
Local Notation restriction := (@current_open_restriction R h2 j.+1 j
  W Full hW hFull (fun _ _=>Logic.I)).

(** Source for [gauss_green_middle_face_local_finite]:
    local Hausdorff finiteness of the
    exact face used in 4.1.31,
    p. 391, follows from its
    proved total measure 2^j. Compactness
    of a caller's auxiliary set is
    not needed for this bound. *)
Lemma gauss_green_middle_face_local_finite (K:set XT):
  (H (Face `&` K)< +oo)%E.
Proof.
apply:(le_lt_trans _ (andP (@gauss_green_middle_face_hausdorff_positive_finite R j)).2).
exact (@measure_mono R XT H (@hausdorff_measure_is_measure R XT j)
  (Face `&` K) Face (fun _ hx=>hx.1)).
Qed.

Variables A B : set X.
Hypothesis hOpen : @open XT A.
Hypothesis hBoundary : B=(@closure XT A `\` A).
Hypothesis hPlane : B `&` W=Face.
Local Notation hA := (@euclidean_distribution_measure_open R j.+1 A hOpen).
Local Notation E := (@euclidean_characteristic_current R h2 j.+1 A hA).
Local Notation T := (@current_boundary R h2 j.+1 j Full hFull E).
Hypothesis hSupport : @current_support R h2 j.+1 Full hFull j T 0.

(** Source for [gauss_green_local_oriented_face_current]:
    the local boundary calculation in
    4.1.31, p. 391, is a
    signed unit multiple of the
    original oriented face current. The
    preceding actual density action and
    injective integral transport retain every
    original test and integral value.
    The transverse degree-zero case is
    included in this supporting identity. *)
Theorem gauss_green_local_oriented_face_current:
  exists c:R, exists Q:CW,
    (c= 1 \/ c= -1) /\
    @is_submanifold_orientation_current R h2 j.+1 j W hW Face vfield Q /\
    restriction T=c*:Q.
Proof.
have hFaceW:Face `<=` W by move=>x hx;exact:hx.1.
have hFace:=@gauss_green_middle_face_submanifold R h2 j.
have hOrientation:=@gauss_green_middle_face_constant_orientation R h2 j.
have hFinite:forall K:set XT,compact K->K `<=` W->(H (Face `&` K)< +oo)%E.
  move=>K _ _;exact:gauss_green_middle_face_local_finite.
pose Q:=@SubmanifoldOrientationCurrent.value R h2 j.+1 j W hW
  Face vfield hFaceW hFace hFinite hOrientation.
have hQ:=@SubmanifoldOrientationCurrent.laws R h2 j.+1 j W hW
  Face vfield hFaceW hFace hFinite hOrientation.
have [c [hC hDensity]]:=@gauss_green_local_boundary_unit_sign_norm R h2 j
  A B hOpen hBoundary hPlane hSupport.
have hOn:forall a:FT,(fun _ : X=>c*:v) (set_val a)=c*:vfield a by [].
have hAction:=(@submanifold_restricted_density_action_iff R h2 j.+1 j W hW
  Face (fun a:FT=>c*:vfield a) (fun _:X=>c*:v) (restriction T) hOn).2 hDensity.
have hScaled:=@submanifold_orientation_current_action_scale R h2 j.+1 j
  W hW Face vfield Q c hQ.
exists c;exists Q;split;first exact:hC.
split;first exact:hQ.
exact:(@submanifold_orientation_current_unique R h2 j.+1 j W hW
  Face (fun a:FT=>c*:vfield a) (restriction T) (c*:Q) hAction hScaled).
Qed.

(** Source for [gauss_green_local_orientation_coefficient_one]:
    the coefficient comparison in the
    original Gauss-Green proof, 4.1.31,
    p. 391. A nonnegative constant
    multiplying any actual unit orientation
    of this face has value one
    when its current equals either
    signed local boundary. The compared
    orientation current is arbitrary; no
    mass or representation premise is
    required from the caller. *)
Theorem gauss_green_local_orientation_coefficient_one
    (hPositive:(0<j)%N) (eta:FT->VT) (P:CW)
    (hEta:@is_submanifold_orienting_field R h2 j.+1 j Face eta)
    (hP:@is_submanifold_orientation_current R h2 j.+1 j W hW Face eta P)
    (r s:R):
  0<=r -> (s= 1 \/ s= -1) -> r*:P=s*:restriction T -> r= 1.
Proof.
move=>hR hS hEqual.
have [c [Q [hC [hQ hLocal]]]]:=gauss_green_local_oriented_face_current.
have hSigned:s*c= 1 \/ s*c= -1.
  case:hS=>hS;case:hC=>hC;rewrite hS hC ?mul1r ?mulN1r ?opprK;
    first [by left|by right].
have hComparison:r*:P=(s*c)*:Q by rewrite -scalerA -hLocal.
have hFinite:forall K:set XT,compact K->K `<=` W->(H (Face `&` K)< +oo)%E.
  move=>K _ _;exact:gauss_green_middle_face_local_finite.
exact:(@submanifold_unit_signed_coefficient_unique R h2 j.+1 j hPositive
  W hW Face eta vfield (fun _ hx=>hx.1)
  (@gauss_green_middle_face_submanifold R h2 j) hFinite hEta
  (@gauss_green_middle_face_constant_orientation R h2 j)
  P Q hP hQ r (s*c) hR hSigned hComparison
  (ex_intro _ 0 (@gauss_green_middle_face_contains_origin R j))).
Qed.
End LocalOrientationCoefficient.
