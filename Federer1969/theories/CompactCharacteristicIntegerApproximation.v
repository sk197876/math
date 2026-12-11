(** Federer (1969), 4.1.28, p. 385:
    approximate a compact measurable parameter set by
    finitely many disjoint proper rectangles with their
    entire closures in the prescribed open source.
    The exact simplex decomposition of 4.1.11 gives
    integral polyhedral currents, with the original mass
    error equal to the symmetric-difference volume.
    No integer property of arbitrary real cutoffs is used. *)
From mathcomp Require Import all_boot all_order all_algebra boolp
  functions classical_sets reals constructive_ereal topology.
From Federer Require Import NormBoundedLinearTopology
  Hom Bilinear RealNormUP NormMetric NormDifferentialUP
  NormOpenDomainLaws InnerNorm InnerMetric HilbertFormCompactness FiniteNormEquivalence
  InnerNormTopologyAdapters EuclideanClosedSupportTubeNorm
  GrassmannAbbreviations FiniteCoordinates EuclideanInnerProduct FiniteExteriorPowers
  SmoothCompactSet EuclideanLebesgueDimensions EuclideanTopCurrentMass
  MeasureUP CurrentSpaces CurrentOpenRestriction CurrentOpenRestrictionMass
  CurrentMassSealed
  EuclideanCharacteristicCurrent OpenEuclideanCharacteristicCurrent
  EuclideanOpenCoordinateBoxUP EuclideanOpenBoxMeasurability
  FiniteDisjointOpenBoxFamilyUP FiniteDisjointOpenBoxVolume
  ClosedCoordinateBoxConvex ClosedCoordinateBoxGeometry
  EuclideanCompactLebesgueData MeasurableCellBoxApproximation
  CharacteristicCurrentFiniteUnion CharacteristicCurrentDifferenceMass
  PolyhedralCurrentAlgebra CoordinateBoxIntegralCurrent.
Set Implicit Arguments.
Unset Strict Implicit.
Unset Printing Implicit Defensive.
Import Order.TTheory GRing.Theory Num.Theory.
Local Open Scope ring_scope.
Local Open Scope classical_set_scope.

(** Source for [compact_characteristic_integer_approximation]:
    the literal integer rectangular approximation used in
    (3) implies (2) of 4.1.28, p. 385.
    Its compact source index stays in every prescribed
    open W; the parameter set, empty case and
    zero-dimensional rectangle are all retained. *)
Theorem compact_characteristic_integer_approximation
    (R : realType) (h2 : (1+1:R)!=0) m
    (W : set (R_n R m))
    (hW : forall x, W x -> norm_domain_interior
      (inner_norm (@euclidean_inner_productP R m)) W x)
    (A : smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R m)) W)
    (hA : measure_measurable (@euclidean_lebesgue_measure R m) (smooth_compact_carrier A))
    (epsilon : R) :
  0<epsilon ->
  exists (L : smooth_compact_set (inner_norm_real_norm (@euclidean_inner_productP R m)) W)
    (P : @current_space R h2 m W hW m),
    smooth_compact_carrier A `<=` smooth_compact_carrier L /\
    @integral_polyhedral_current_class R h2 m m W hW L P /\
    (@CurrentMass.value R h2 m m W hW
      (@open_euclidean_characteristic_current R h2 m W hW
        (smooth_compact_carrier A) hA-P)<epsilon%:E)%E.
Proof.
move=> hEpsilon.
pose X := R_n R m.
pose NX := inner_norm (@euclidean_inner_productP R m).
pose hNX := inner_norm_real_norm (@euclidean_inner_productP R m).
pose NT := real_norm_metric_space hNX.
pose IT := inner_metric_space (@euclidean_inner_productP R m).
pose Full := fun _ : X => True.
pose hFull := fun (x : X) (_ : True) => norm_full_domain_interior NX x.
pose mu := @euclidean_lebesgue_measure R m.
have hOpenNorm : @open NT W.
  rewrite openE=> x hx.
  exact: (@norm_domain_interior_neighbourhood R X NX hNX W x).1 (@hW x hx).
have hOpenInner : @open IT W :=
  (@inner_norm_openP R X (@euclidean_inner_product R m) (@euclidean_inner_productP R m) W).2 hOpenNorm.
have hAInner : @compact IT (smooth_compact_carrier A) :=
  (@inner_norm_compact_topology_iff R X (@euclidean_inner_product R m)
    (@euclidean_inner_productP R m) (smooth_compact_carrier A)).2 (smooth_compact_is_compact A).
have [I [a [b [G [hFamily [hClosures [hError _]]]]]]] :=
  @measurable_cell_box_approximation R m (smooth_compact_carrier A)
    (smooth_compact_carrier A) W epsilon hA hAInner (fun _ hx => hx)
    hOpenInner (smooth_compact_in_domain A) hEpsilon.
pose Box i := @closed_coordinate_box R m (a i) (b i).
have hBoxW i : Box i `<=` W.
  move=> x hx; apply: (hClosures i).
  have hNormClosure : @closure NT (G i) x.
    by rewrite (@proper_coordinate_box_closure R m (a i) (b i) (G i)
      (finite_disjoint_open_box_law hFamily i)).
  move=> V hV; apply: hNormClosure.
  exact: (@inner_real_norm_same_nbhs R X (@euclidean_inner_product R m)
    (@euclidean_inner_productP R m) x V).1 hV.
pose Carrier := smooth_compact_carrier A `|` \bigcup_i Box i.
have hCarrierW : Carrier `<=` W.
  move=> x [hx|[i _ hx]]; first exact: smooth_compact_in_domain A x hx.
  exact: hBoxW i x hx.
have hCompact : @compact NT Carrier.
  apply: compactU; first exact: smooth_compact_is_compact A.
  change (@compact NT (\bigcup_(i in @setT I) Box i)).
  rewrite -(@set_true I) bigcup_pred; apply: bigsetU_compact=> i _.
  exact: (@closed_coordinate_box_norm_compact R m (a i) (b i)).
pose L := @Build_smooth_compact_set R X NX hNX W Carrier hCarrierW hCompact.
pose LFull := @Build_smooth_compact_set R X NX hNX Full Carrier
  (fun _ _ => Logic.I) hCompact.
pose H := \bigcup_i G i.
have hHM : measure_measurable mu H :=
  @finite_disjoint_open_box_union_measurable R m I a b G hFamily.
pose hGM i := @open_coordinate_box_measurable R m (a i) (b i) (G i)
  (finite_disjoint_open_box_law hFamily i).
pose Cell B hB := @euclidean_characteristic_current R h2 m B hB.
pose Restrict := @current_open_restriction R h2 m m W Full hW hFull
  (fun _ _ => Logic.I).
pose P := @open_euclidean_characteristic_current R h2 m W hW H hHM.
have hCellPoly i : @integral_polyhedral_current_class R h2 m m W hW L
    (@open_euclidean_characteristic_current R h2 m W hW (G i) (hGM i)).
  have hBox := @open_coordinate_box_integral_current R h2 m (a i) (b i)
    (G i) W (finite_disjoint_open_box_law hFamily i) hW (hBoxW i).
  apply: (@integral_polyhedral_current_monotone R h2 m m W hW _ L _ _ hBox).
  move=> x hx; right; by exists i.
have hUnion := @characteristic_current_disjoint_finite_union R h2 m m I G hGM hHM
  (finite_disjoint_open_box_disjoint_law hFamily)
  (e_lambda (@coordinate_basis R m) (ord_tuple m)).
cbn zeta in hUnion.
change (Cell H hHM=\sum_i Cell (G i) (hGM i)) in hUnion.
have hSum : P=\sum_i @open_euclidean_characteristic_current R h2 m W hW (G i) (hGM i).
  change (Restrict (Cell H hHM)=\sum_i Restrict (Cell (G i) (hGM i))).
  by rewrite hUnion linear_sum.
have hPoly : @integral_polyhedral_current_class R h2 m m W hW L P.
  rewrite hSum; elim/big_rec: _=> [|i S _ hS].
  - exact: integral_polyhedral_current_zero.
  - exact: integral_polyhedral_current_add (hCellPoly i) hS.
have hAL : smooth_compact_carrier A `<=` Carrier by move=> x hx; left.
have hHL : H `<=` Carrier.
  move=> x [i _ hx]; right; exists i; first exact: Logic.I.
  move=> j; have /andP [hLow hHigh] :=
    ((finite_disjoint_open_box_law hFamily i).2 x).1 hx j.
  apply/andP; split; exact: ltW.
have hMass := @characteristic_current_difference_mass R h2 m m
  (smooth_compact_carrier A) H hA hHM
  (e_lambda (@coordinate_basis R m) (ord_tuple m)) LFull hAL hHL.
rewrite (@euclidean_top_current_vector_mass_one R h2 m) mul1e in hMass.
change (@CurrentMass.value R h2 m m Full hFull
  (Cell (smooth_compact_carrier A) hA-Cell H hHM)=(mu ((smooth_compact_carrier A) `\` H)+mu (H `\` (smooth_compact_carrier A)))%E) in hMass.
have hRestricted := @current_open_restriction_mass_bound R h2 m m W Full hW hFull
  (fun _ _ => Logic.I) (Cell (smooth_compact_carrier A) hA-Cell H hHM).
have hDifference : Restrict (Cell (smooth_compact_carrier A) hA-Cell H hHM)=
    @open_euclidean_characteristic_current R h2 m W hW (smooth_compact_carrier A) hA-P.
  exact: (linB (hom_linear Restrict) _ _).
rewrite hDifference hMass in hRestricted.
exists L,P; split; first exact: hAL.
split; first exact: hPoly.
exact: le_lt_trans hRestricted hError.
Qed.
