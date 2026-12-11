(** Federer (1969), 4.1.31, pp. 389, 391:
    identify the actual E^n and its
    original measurable restrictions with their
    standard oriented Hausdorff currents. Use
    the already proved H^n=Lebesgue identity
    and the existing relative integral transport,
    without a new change-of-variables argument. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import ModuleQuotient Hom RealNormUP NormMetric
  NormDifferentialUP NormOpenDomainLaws InnerNorm InnerMetric
  HilbertFormCompactness GrassmannAbbreviations EuclideanInnerProduct
  ExteriorGrading FiniteCoordinates FiniteExteriorPowers CurrentCoefficientNorms CurrentSpaces
  CurrentDensityAction CurrentCharacteristicDensity CharacteristicFunctionUP
  CharacteristicFunctionSealed EuclideanFundamentalCurrent
  EuclideanCharacteristicCurrent EuclideanCharacteristicRestriction
  EuclideanLebesgueDimensions EuclideanDistributionMeasureContext
  EuclideanHausdorffLebesgue EuclideanSubmanifoldUP
  SubmanifoldOrientationCurrentUP SubmanifoldOrientationCurrentLocallyFlat
  CurrentRectifiableSourceUP CurrentRectifiableSourceOrientationAction
  EuclideanTopOrientationGeometry FlatCurrentsUP HausdorffMeasure MeasureUP.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import GRing.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

Section TopOrientationCurrent.
Variable R : realType.
Hypothesis h2 : (1+1:R)!=0.
Variable n : nat.
Local Notation X := (R_n R n).
Local Notation NX := (inner_norm (@euclidean_inner_productP R n)).
Local Notation hNX := (inner_norm_real_norm (@euclidean_inner_productP R n)).
Local Notation XT := (real_norm_metric_space hNX).
Local Notation Full := (fun _ : X=>True).
Local Notation hFull := (fun (x : X) (_ : True)=>norm_full_domain_interior NX x).
Local Notation top := (e_lambda (@coordinate_basis R n) (ord_tuple n)).
Local Notation VT := (real_norm_metric_space (@current_vector_mass_real_norm R h2 n n)).
Local Notation Leb := (@euclidean_lebesgue_measure R n).
Local Notation H := (@hausdorff_measure R (inner_metric_space (@euclidean_inner_productP R n)) n).

(** Source for [euclidean_characteristic_top_hausdorff_action]:
    E^n restricted to A in 4.1.31,
    p. 391, has its literal standard
    H^n density, by 4.1.8, p. 362,
    and 2.10.35, p. 197. *)
Theorem euclidean_characteristic_top_hausdorff_action (A : set X)
    (hA : measure_measurable Leb A) :
  @is_current_rectifiable_source R h2 n n Full hFull
    (fun x=>@CharacteristicFunction.value R X A x*:top)
    (@euclidean_characteristic_current R h2 n A hA).
Proof.
have hAction := @current_characteristic_density_action R h2 n n Leb
  (euclidean_lebesgue_is_measure R n) (@euclidean_distribution_measure_borel R n)
  (@euclidean_distribution_measure_compact_finite R n) A hA top.
have hMeasure : H=Leb.
  apply: funext=> B; exact: (@euclidean_hausdorff_spherical_lebesgue R n B).1.
rewrite /is_current_rectifiable_source hMeasure.
exact hAction.
Qed.

(** Source for [euclidean_open_characteristic_orientation_action]:
    the standard oriented Hausdorff current
    on an open A is exactly
    E^n restricted to A, as used
    in the Gauss--Green argument of
    4.1.31, p. 391. *)
Theorem euclidean_open_characteristic_orientation_action
    (hPositive : (0<n)%N) (A : set X) (hOpen : @open XT A) :
  @is_submanifold_orientation_current R h2 n n Full hFull A
    (fun _ : set_type (A : set XT)=>(top : VT))
    (@euclidean_characteristic_current R h2 n A
      (@euclidean_distribution_measure_open R n A hOpen)).
Proof.
pose hA := @euclidean_distribution_measure_open R n A hOpen.
pose g := fun x=>@CharacteristicFunction.value R X A x*:top.
have hOn (a : set_type (A : set XT)) : g (set_val a)=top.
  by rewrite /g (characteristic_on_set (@CharacteristicFunction.laws R X A)
    (set_valP a)) scale1r.
have hOff x : ~A x->g x=0.
  move=> hx; by rewrite /g (characteristic_off_set
    (@CharacteristicFunction.laws R X A) hx) scale0r.
exact: (@current_rectifiable_source_orientation_action R h2 n n Full hFull A
  (fun _ : set_type (A : set XT)=>(top : VT)) g
  (@euclidean_characteristic_current R h2 n A hA)
  (@euclidean_open_top_submanifold R h2 n hPositive A hOpen)
  hOn hOff (@euclidean_characteristic_top_hausdorff_action A hA)).
Qed.

(** Source for [euclidean_fundamental_top_orientation_action]:
    the original E^n of 4.1.7,
    p. 357, is the standard whole-space
    oriented H^n current of 4.1.31,
    p. 391. *)
Theorem euclidean_fundamental_top_orientation_action
    (hPositive : (0<n)%N) :
  @is_submanifold_orientation_current R h2 n n Full hFull Full
    (fun _ : set_type (Full : set XT)=>(top : VT))
    (@euclidean_fundamental_current R h2 n).
Proof.
have h := @euclidean_open_characteristic_orientation_action hPositive Full openT.
rewrite (@euclidean_characteristic_current_whole R h2 n
  (@euclidean_distribution_measure_open R n Full openT)) in h.
exact h.
Qed.

(** Source for [euclidean_open_characteristic_locally_flat]:
    local flatness needed by the original
    C1 image in 4.1.31, p. 391,
    follows from the preceding orientation-current
    theorem and local H^n finiteness.
    The open set need not be bounded. *)
Theorem euclidean_open_characteristic_locally_flat
    (hPositive : (0<n)%N) (A : set X) (hOpen : @open XT A) :
  @is_locally_flat_current R h2 n n Full hFull
    (@euclidean_characteristic_current R h2 n A
      (@euclidean_distribution_measure_open R n A hOpen)).
Proof.
exact: (@submanifold_orientation_current_locally_flat R h2 n n Full hFull A
  (fun _ : set_type (A : set XT)=>(top : VT))
  (@euclidean_characteristic_current R h2 n A
    (@euclidean_distribution_measure_open R n A hOpen))
  (fun _ _=>Logic.I) (@euclidean_open_top_submanifold R h2 n hPositive A hOpen)
  (fun K hK _=>@euclidean_top_local_hausdorff_finite R n A K hK)
  (@euclidean_open_standard_orienting_field R h2 n A hOpen)
  (@euclidean_open_characteristic_orientation_action hPositive A hOpen)).
Qed.
End TopOrientationCurrent.
