(** Federer (1969), 4.1.28, p. 386:
    bounded measurable integer levels are rectifiable
    in each prescribed compact neighbourhood. Approximate
    the actual level set, not its closure, by
    the earlier integral rectangle currents. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import EuclideanClosedSupportTubeNorm FiniteNormEquivalence
  Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws NormBoundedLinearTopology InnerNorm InnerMetric HilbertFormCompactness
  InnerNormTopologyAdapters GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct
  FiniteExteriorPowers SmoothCompactSet EuclideanLebesgueDimensions
  EuclideanTopCurrentMass MeasureUP CurrentSpaces CurrentOpenRestriction
  CurrentOpenRestrictionMass CurrentMassSealed EuclideanCharacteristicCurrent
  OpenEuclideanCharacteristicCurrent EuclideanOpenCoordinateBoxUP
  EuclideanOpenBoxMeasurability FiniteDisjointOpenBoxFamilyUP
  FiniteDisjointOpenBoxVolume ClosedCoordinateBoxConvex ClosedCoordinateBoxGeometry
  MeasurableCellBoxApproximation CharacteristicCurrentFiniteUnion
  CharacteristicCurrentDifferenceMass PolyhedralCurrentAlgebra
  CoordinateBoxIntegralCurrent RectifiableCurrentApproximationUP
  RectifiableCurrentWitnesses RectifiableCurrentMassClosed.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [bounded_characteristic_rectifiable_neighbourhood]: the
    integer-level approximation in 4.1.28, p. 386,
    with every original compact neighbourhood available.
    The level set is merely measurable; its
    compact carrier need not equal its support. *)
Theorem bounded_characteristic_rectifiable_neighbourhood
    (R : realType) (h2 : (1+1:R)!=0) m
    (U : set (R_n R m))
    (hU : forall x, U x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R m)) U x)
    (C K : smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R m)) U)
    (hCK : forall x, smooth_compact_carrier C x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R m)) (smooth_compact_carrier K) x)
    (A : set (R_n R m))
    (hA : measure_measurable (@euclidean_lebesgue_measure R m) A)
    (hAC : A `<=` smooth_compact_carrier C) :
  @is_rectifiable_current_supported_in R h2 m m U hU K
    (@open_euclidean_characteristic_current R h2 m U hU A hA).
Proof.
apply: rectifiable_current_mass_closed=> epsilon hEpsilon.
pose X := R_n R m.
pose NX := inner_norm (@euclidean_inner_productP R m).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R m).
pose NT := real_norm_metric_space hNX.
pose IT := inner_metric_space (@euclidean_inner_productP R m).
pose Full := fun _ : X => True.
pose hFull := fun (x : X) (_ : True) => norm_full_domain_interior NX x.
pose W : set X := @interior NT (smooth_compact_carrier K).
have hOpenNorm : @open NT W := open_interior _.
have hOpenInner : @open IT W :=
  (@inner_norm_openP R X (@euclidean_inner_product R m) (@euclidean_inner_productP R m) W).2 hOpenNorm.
have hCW : smooth_compact_carrier C `<=` W.
  move=> x hx; exact: (@norm_domain_interior_neighbourhood R X NX hNX _ x).1 (@hCK x hx).
have hCKSet : smooth_compact_carrier C `<=` smooth_compact_carrier K.
  exact: subset_trans hCW (@interior_subset NT (smooth_compact_carrier K)).
have hCInner : @compact IT (smooth_compact_carrier C) :=
  (@inner_norm_compact_topology_iff R X (@euclidean_inner_product R m)
    (@euclidean_inner_productP R m) (smooth_compact_carrier C)).2 (smooth_compact_is_compact C).
have [I [a [b [G [hFamily [hClosures [hError _]]]]]]] :=
  @measurable_cell_box_approximation R m A (smooth_compact_carrier C) W epsilon
    hA hCInner hAC hOpenInner hCW hEpsilon.
pose Box i := @closed_coordinate_box R m (a i) (b i).
have hBoxW i : Box i `<=` W.
  move=> x hx; apply: (hClosures i).
  have hNormClosure : @closure NT (G i) x.
    by rewrite (@proper_coordinate_box_closure R m (a i) (b i) (G i)
      (finite_disjoint_open_box_law hFamily i)).
  move=> V hV; apply: hNormClosure.
  exact: (@inner_real_norm_same_nbhs R X (@euclidean_inner_product R m)
    (@euclidean_inner_productP R m) x V).1 hV.
have hBoxK i : Box i `<=` smooth_compact_carrier K :=
  subset_trans (hBoxW i) (@interior_subset NT (smooth_compact_carrier K)).
have hBoxU i : Box i `<=` U := subset_trans (hBoxK i) (smooth_compact_in_domain K).
pose H := \bigcup_i G i.
pose mu := @euclidean_lebesgue_measure R m.
have hHM : measure_measurable mu H :=
  @finite_disjoint_open_box_union_measurable R m I a b G hFamily.
pose hGM i := @open_coordinate_box_measurable R m (a i) (b i) (G i)
  (finite_disjoint_open_box_law hFamily i).
pose P := @open_euclidean_characteristic_current R h2 m U hU H hHM.
have hCellPoly i : @integral_polyhedral_current_class R h2 m m U hU K
    (@open_euclidean_characteristic_current R h2 m U hU (G i) (hGM i)).
  have hBox := @open_coordinate_box_integral_current R h2 m (a i) (b i)
    (G i) U (finite_disjoint_open_box_law hFamily i) hU (hBoxU i).
  apply: (@integral_polyhedral_current_monotone R h2 m m U hU _ K _ _ hBox).
  exact: hBoxK i.
pose Restrict := @current_open_restriction R h2 m m U Full hU hFull (fun _ _ => Logic.I).
have hUnion := @characteristic_current_disjoint_finite_union R h2 m m I G hGM hHM
  (finite_disjoint_open_box_disjoint_law hFamily)
  (e_lambda (@coordinate_basis R m) (ord_tuple m)).
cbn zeta in hUnion.
change (@euclidean_characteristic_current R h2 m H hHM=
  \sum_i @euclidean_characteristic_current R h2 m (G i) (hGM i)) in hUnion.
have hSum : P=\sum_i @open_euclidean_characteristic_current R h2 m U hU (G i) (hGM i).
  change (Restrict (@euclidean_characteristic_current R h2 m H hHM)=
    \sum_i Restrict (@euclidean_characteristic_current R h2 m (G i) (hGM i))).
  by rewrite hUnion linear_sum.
have hPoly : @integral_polyhedral_current_class R h2 m m U hU K P.
  rewrite hSum; elim/big_rec: _=> [|i S _ hS].
  - exact: integral_polyhedral_current_zero.
  - exact: integral_polyhedral_current_add (hCellPoly i) hS.
have hAK : A `<=` smooth_compact_carrier K := subset_trans hAC hCKSet.
have hHK : H `<=` smooth_compact_carrier K.
  move=> x [i _ hx]; apply: (hBoxK i); move=> j.
  have /andP [hLow hHigh] := ((finite_disjoint_open_box_law hFamily i).2 x).1 hx j.
  apply/andP; split; exact: ltW.
pose KFull := @Build_smooth_compact_set R X NX hNX Full (smooth_compact_carrier K)
  (fun _ _ => Logic.I) (smooth_compact_is_compact K).
have hMass := @characteristic_current_difference_mass R h2 m m A H hA hHM
  (e_lambda (@coordinate_basis R m) (ord_tuple m)) KFull hAK hHK.
rewrite (@euclidean_top_current_vector_mass_one R h2 m) mul1e in hMass.
change (@CurrentMass.value R h2 m m Full hFull
  (@euclidean_characteristic_current R h2 m A hA-
    @euclidean_characteristic_current R h2 m H hHM)=(mu (A `\` H)+mu (H `\` A))%E) in hMass.
have hRestricted := @current_open_restriction_mass_bound R h2 m m U Full hU hFull
  (fun _ _ => Logic.I) (@euclidean_characteristic_current R h2 m A hA-
    @euclidean_characteristic_current R h2 m H hHM).
have hDifference : Restrict (@euclidean_characteristic_current R h2 m A hA-
    @euclidean_characteristic_current R h2 m H hHM)=
    @open_euclidean_characteristic_current R h2 m U hU A hA-P.
  exact: (linB (hom_linear Restrict) _ _).
rewrite hDifference hMass in hRestricted.
exists P; split; first exact: integral_polyhedral_current_rectifiable_supported hPoly.
exact: le_lt_trans hRestricted hError.
Qed.
